"""The Quod compiler written in Quod, on the command line.

    python selfhost/host/selfquod.py check FILE [--json] [--timeout S] [--z3 PATH] [--require-contracts]
    python selfhost/host/selfquod.py build FILE [-o DIR] [--timeout S] [--z3 PATH]
        [--target python|csharp|rust] [--namespace NAME] [--csharp-version V] [--check-requires all] [--int big]

The parser, the module loader, the type checker, the verifier and the Python, C# and Rust generators are the
Quod modules of selfhost/, built to Python in selfhost/host/py by

    quod build selfhost/quod.quod --target python --timeout 60 --budget 30000 -o selfhost/host/py

This file is the host: it reads the files, runs z3 on the commands the verifier (smt.quod) writes,
gives it z3's answers (counterexamples, verdicts), and prints the reports. It holds no rule of the
language. The reports are those of `quod check`: on the 41 files of the comparison, the same
diagnostics, counterexamples and counts.
"""
import sys, os, json, subprocess, shutil

HERE = os.path.dirname(os.path.abspath(__file__))
STDLIB = os.path.join(HERE, '..', '..', 'stdlib')
PY = os.environ.get('QUOD_SELFHOST_PY', os.path.join(HERE, 'py'))
if not os.path.exists(os.path.join(PY, 'smt.py')):
    sys.stderr.write('error: the Python of the selfhost modules is missing from ' + PY + '; build it with\n'
                     '    quod build selfhost/quod.quod --target python --timeout 60 --budget 30000 -o selfhost/host/py\n')
    sys.exit(2)
sys.path.insert(0, PY)
import parser as quod_parser, typecheck, modules, tree, smt, concrete, codegen, style, capabilities, csharp, rust

VERSION = '1.2.0'
CAPABILITIES = ('console', 'files', 'clock', 'rand', 'net', 'process', 'hash')
Z3 = None
LOG = None

def kind(v): return type(v).__name__
def fields(v):
    out = []; k = 0
    while hasattr(v, "f%d" % k):
        out.append(getattr(v, "f%d" % k)); k += 1
    return out

def read(path):
    return open(path, encoding='utf-8', newline='').read().replace('\r\n', '\n')

def gather(path, root_prog):
    """The modules the program imports, from its directory or the standard library."""
    d = os.path.dirname(path)
    here = set(os.listdir(d or '.'))
    lib = set(os.listdir(STDLIB))
    mods, texts = {}, {}
    queue = [i.name for i in root_prog.imports]
    seen = set()
    while queue:
        n = queue.pop(0)
        if n in seen: continue
        seen.add(n)
        local = (n + '.quod') in here
        library = (n + '.quod') in lib
        if not local and not library: continue
        p = os.path.join(d, n + '.quod') if local else 'stdlib/' + n + '.quod'
        text = read(os.path.join(d, n + '.quod') if local else os.path.join(STDLIB, n + '.quod'))
        texts[n] = (p, text)
        r = quod_parser.parse(text)
        if kind(r) == 'Done':
            prog = fields(r)[0]
            mods[n] = modules.Source(p, local, library, True, prog, '', 0)
            queue.extend(i.name for i in prog.imports)
        else:
            f = fields(r)
            mods[n] = modules.Source(p, local, library, False, tree.Program([], [], []), f[0], f[1])
    return mods, texts

def linecol(src, k):
    return src.count('\n', 0, k) + 1, k - (src.rfind('\n', 0, k) + 1) + 1

class Session:
    """z3 as Smt.fs drives it: the frames of the context, to retry a check on a fresh solver."""
    def __init__(self, timeout):
        self.p = subprocess.Popen([Z3, '-in', '-smt2'], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  text=True, encoding='utf-8', bufsize=1 << 16)
        self.timeout = timeout
        self.frames = [[]]
        self.dirty = False
        self.timed_out = False
        self.sent = 0

    def raw(self, c):
        if LOG: LOG.write(c + chr(10))
        self.p.stdin.write(c + '\n')
        self.sent += 1

    def limits(self, ms):
        return ['(set-option :rlimit %d)' % (ms * 4000), '(set-option :timeout %d)' % min(2**31 - 1, ms * 16)]

    def init(self):
        for c in ['(set-option :print-success false)', '(set-option :produce-models true)', '(set-option :smt.mbqi false)'] \
                 + self.limits(self.timeout) + ['(set-logic ALL)']:
            self.send(c)

    def restore(self):
        if self.dirty:
            self.raw('(reset)')
            for k, frame in enumerate(self.frames):
                if k > 0: self.raw('(push 1)')
                for c in frame: self.raw(c)
            self.dirty = False

    def send(self, c):
        self.restore()
        self.frames[-1].append(c)
        self.raw(c)

    def push(self):
        self.restore(); self.frames.append([]); self.raw('(push 1)')

    def pop(self):
        self.restore()
        if len(self.frames) > 1:
            self.frames.pop(); self.raw('(pop 1)')

    def answer(self):
        """One S-expression or atom from z3's output."""
        self.p.stdin.flush()
        text, depth = '', 0
        while True:
            line = self.p.stdout.readline()
            if line == '': raise Exception('z3 stopped')
            text += line
            depth += line.count('(') - line.count(')')
            if depth <= 0 and text.strip(): return text.strip()

    def result(self):
        a = self.answer()
        if LOG: LOG.write('; answer: ' + a + chr(10)); LOG.flush()
        if a in ('sat', 'unsat'): r = a
        elif a == 'unknown':
            self.raw('(get-info :reason-unknown)')
            why = self.answer()
            if LOG: LOG.write('; why: ' + why + chr(10)); LOG.flush()
            r = 'unknown ' + ('timeout' if ('timeout' in why or 'canceled' in why or 'resource limit' in why) else why)
        else: raise Exception('unexpected answer from z3: ' + a)
        self.timed_out = r == 'unknown timeout'
        return r

    def check(self):
        self.restore(); self.raw('(check-sat)')
        return self.result()

    def check_both(self):
        first = self.check()
        if not first.startswith('unknown') or first == 'unknown timeout': return first
        self.raw('(reset)')
        for frame in self.frames:
            for c in frame: self.raw(c)
        for c in self.limits(self.timeout): self.raw(c)
        self.raw('(check-sat)')
        self.dirty = True
        return self.result()

    def get_value(self, terms):
        self.raw('(get-value (' + ' '.join(terms) + '))')
        return self.answer()

    def close(self):
        try:
            self.raw('(exit)'); self.p.stdin.flush(); self.p.wait(5)
        except Exception: self.p.kill()

def counterexample(z3, data, q):
    if z3.timed_out: return []
    known = {}
    for _ in range(100):
        r = smt.counterexample(data, q.params, known)
        if r.done: return list(r.pairs)
        k = smt.learned(known, r.asks, z3.get_value(list(r.asks)))
        if kind(k).endswith('None'): return []
        known = fields(k)[0]
    return []

class Run:
    """The commands of smt.quod sent as they come, the checks answered."""
    def __init__(self, data, fns, timeout):
        self.z3 = Session(timeout); self.z3.init()
        self.data, self.fns, self.timeout = data, fns, timeout
        self.li, self.qi, self.proved, self.diags, self.f = 0, 0, 0, [], None
        self.arith = None

    def isolated(self, q, only_complete):
        """Vcgen.Isolated: the obligation on a second z3, without the axioms."""
        iso = q.iso
        if len(iso.lines) == 0 or (only_complete and not iso.complete): return None
        if self.arith is None:
            self.arith = Session(self.timeout); self.arith.init()
        a = self.arith
        a.push()
        for l in iso.lines: a.send(l)
        ans = a.check()
        out = None
        if ans == 'unsat': out = ('unsat', [], [])
        elif ans.startswith('unknown') and iso.complete: out = (ans, [], [])
        elif ans == 'sat' and iso.complete:
            cex = list(smt.iso_cex(iso.params, a.get_value(list(smt.sym_terms(iso.params, 0))) if len(iso.params) > 0 else '()'))
            state = list(smt.local_values(iso.state, a.get_value(list(smt.local_terms(iso.state, 0))))) if len(iso.state) > 0 else []
            out = ('sat', cex, state)
        a.pop()
        return out

    def drain(self, v):
        z3 = self.z3
        while self.li < len(v.lines):
            line = v.lines[self.li]; self.li += 1
            if line == '(push 1)': z3.push()
            elif line == '(pop 1)': z3.pop()
            elif line == '(check-sat)' and v.queries[self.qi].kind == 'loose':
                q = v.queries[self.qi]; self.qi += 1
                a = z3.check()
                d = smt.loose_verdict(self.data, self.f, a == 'unsat')
                if not kind(d).endswith('None'): self.diags.append(fields(d)[0])
            elif line == '; run':
                q = v.queries[self.qi]; self.qi += 1
                self.verdict(q, '', [], '', [])
            elif line == '(check-sat)':
                q = v.queries[self.qi]; self.qi += 1
                iso = self.isolated(q, True) if q.kind == 'goal' else None
                state = None
                if iso is not None: a, cex, state = iso
                else:
                    a = z3.check() if q.kind == 'requires' or False else z3.check_both()
                    if q.kind == 'goal' and a.startswith('unknown') and a != 'unknown timeout':
                        second = self.isolated(q, False)
                        if second is not None: a, cex, state = second
                    if state is None:
                        cex = counterexample(z3, self.data, q) if q.kind == 'goal' and a != 'unsat' else []
                if q.kind == 'goal' and a == 'unsat': self.proved += 1
                rep = concrete.replay(self.data, self.fns, self.f, q.label, q.start, q.stop, [p.name for p in cex], [p.value for p in cex])                     if a == 'sat' and q.kind == 'goal' and self.f is not None else ''
                if state is None:
                    state = list(smt.local_values(q.state, z3.get_value(list(smt.local_terms(q.state, 0))))) if rep == 'no' and len(q.state) > 0 else []
                self.verdict(q, a, cex, rep, state)
            else: z3.send(line)

    def verdict(self, q, a, cex, rep, state):
        d = smt.verdict(q, a, cex, rep, state, self.timeout)
        if not kind(d).endswith('None'): self.diags.append(fields(d)[0])

    def runs(self, cx, ps, f, consts, text):
        """Run f (concrete.quod), finding inputs with the solver when few satisfy its requires."""
        self.f = f
        st = concrete.first_runs(self.data, self.fns, consts, f)
        n = ps.v.n
        if st.runs < 20:
            step = concrete.search_start(concrete.ctx_of(self.data, self.fns, consts, f), st, n, self.timeout)
            while True:
                for l in step.lines:
                    if l == '(push 1)': self.z3.push()
                    elif l == '(pop 1)': self.z3.pop()
                    else: self.z3.send(l)
                if step.done: break
                a = self.z3.check() if step.check else 'unsat'
                vals = self.z3.get_value(list(step.asks)) if a != 'unsat' and len(step.asks) > 0 else ''
                step = concrete.search_answer(step.search, a, vals)
            n = step.search.n
            st = concrete.run_all(self.data, self.fns, consts, f, st, list(step.search.found), 0)
        no_cex = concrete.no_counterexample(st, concrete.untaken(f, st, text))
        return smt.with_runs(ps, list(st.hits), no_cex, n)

    def model(self, ps):
        """The values of ps in the model, as shown; None unless all read."""
        known = {}
        for _ in range(100):
            rd = smt.counterexample(self.data, ps, known)
            if rd.done:
                pairs = list(rd.pairs)
                return [x.value for x in pairs] if len(pairs) == len(ps) else None
            k = smt.learned(known, rd.asks, self.z3.get_value(list(rd.asks)))
            if kind(k).endswith('None'): return None
            known = fields(k)[0]
        return None

    def confirmed(self, f, ps, accepted_only):
        shown = self.model(ps)
        if shown is None: return []
        return list(concrete.confirm(self.data, self.fns, f, shown, accepted_only))

    def witness_pairs(self, f, texts):
        names = [p.name for p in f.params] + ['result_a', 'result_b']
        return [smt.Pair(n, t) for n, t in zip(names, texts)]

    def completeness(self, cx, v, f):
        """Vcgen.Completeness: does the contract determine the result? Returns v and whether it does."""
        z3, t = self.z3, self.timeout
        self.f = f
        c = smt.completeness(cx, v, f, t)
        self.drain(c.v)
        a = z3.check()
        w = []
        if a != 'unsat':
            w = self.confirmed(f, list(c.ps), False)
            if not w:
                for l in smt.mbqi(True, t): z3.send(l)
                if z3.check() != 'unsat': w = self.confirmed(f, list(c.ps), False)
                for l in smt.mbqi(False, t): z3.send(l)
                if not w: w = list(concrete.comp_search(self.data, self.fns, f, False))
        d = smt.comp_verdict(f, a, self.witness_pairs(f, w), t)
        if not kind(d).endswith('None'): self.diags.append(fields(d)[0])
        z3.pop()
        if not kind(f.relax).endswith('None'):
            w2 = list(concrete.comp_search(self.data, self.fns, f, True))
            if not w2:
                z3.push(); z3.send('(assert (not ' + c.same + '))')
                for l in smt.mbqi(True, t): z3.send(l)
                if z3.check() != 'unsat': w2 = self.confirmed(f, list(c.ps), True)
                for l in smt.mbqi(False, t): z3.send(l)
                z3.pop()
            d = smt.loose_witness(f, self.witness_pairs(f, w2))
            if not kind(d).endswith('None'): self.diags.append(fields(d)[0])
        z3.pop()
        self.li = len(c.v.lines); self.qi = len(c.v.queries)
        return c.v, a == 'unsat'

    def pinned(self, cx, v, f):
        """Vcgen.PinnedInputs (--require-contracts)."""
        z3 = self.z3
        p = smt.pinned(cx, v, f, self.timeout)
        self.drain(p.v)
        if len(p.rest) == 0: return p.v
        if z3.check() != 'unsat':
            for pin in p.pins:
                z3.push(); z3.send('(assert ' + pin.differ + ')'); a = z3.check(); z3.pop()
                if pin.is_seq and a == 'unsat':
                    z3.push(); z3.send('(assert ' + pin.small + ')'); small = z3.check(); z3.pop()
                    degenerate = small != 'unsat'
                else: degenerate = a == 'unsat'
                if degenerate: self.diags.append(smt.pin_diag(f, pin))
            for arg in p.args:
                for l in arg.lines:
                    if l == '(push 1)': z3.push()
                    else: z3.send(l)
                a = z3.check(); z3.pop()
                if a == 'unsat': self.diags.append(smt.arg_diag(f, arg))
        for l in p.rest:
            if l == '(pop 1)': z3.pop()
            else: z3.send(l)
        return p.v

def run_program(data, fns_list, timeout, text_of, require_contracts):
    fns = {f.name: f for f in fns_list}
    consts = concrete.program_constants(fns_list)
    r = Run(data, fns, timeout)
    try:
        b = smt.begin(data, fns_list)
        cx, v = b.cx, b.v
        r.drain(v)
        for f in fns_list:
            if smt.terminating(f):
                ps = smt.head(cx, v, f); r.drain(ps.v)
                v = smt.termination_from(cx, r.runs(cx, ps, f, consts, text_of(f)), f); r.drain(v)
        r.f = None
        v = smt.recursive_defs(cx, v, fns_list, 0); r.drain(v)
        for f in fns_list:
            ps = smt.head(cx, v, f); r.drain(ps.v)
            v = smt.function_from(cx, r.runs(cx, ps, f, consts, text_of(f)), f, timeout); r.drain(v)
        r.determined, r.with_contract = 0, 0
        for f in fns_list:
            if len(f.post) > 0 and not f.is_lemma:
                v, det = r.completeness(cx, v, f)
                if not f.name.split('.')[0] in ('console', 'files', 'clock', 'rand', 'net', 'process', 'strings', 'option') or '.' not in f.name:
                    r.with_contract += 1; r.determined += int(det)
        if require_contracts:
            for f in fns_list:
                if not f.is_lemma: v = r.pinned(cx, v, f)
    finally:
        r.z3.close()
        if r.arith is not None: r.arith.close()
    return r.proved, r.diags, r.determined, r.with_contract

def find_z3(given):
    for z in (given, os.environ.get('QUOD_Z3'), shutil.which('z3')):
        if z and os.path.exists(z): return z
    return None

def load(path):
    """Parse, load the imports, type-check: the typed program and the texts, or the errors."""
    src = read(path)
    r = quod_parser.parse(src)
    if kind(r) != 'Done':
        f = fields(r)
        l, c = linecol(src, f[1])
        return None, None, [{'file': path, 'line': l, 'col': c, 'kind': 'parse', 'severity': 'error', 'message': f[0]}]
    root = fields(r)[0]
    mods, texts = gather(path, root)
    ld = modules.load(path, os.path.splitext(os.path.basename(path))[0], root, mods)
    texts[None] = (path, src)
    def at(file_or_mod, start, msg, k, fn):
        file, text = next(((f, t) for f, t in texts.values() if f == file_or_mod), None) or texts.get(file_or_mod) or texts[None]
        l, c = linecol(text, start)
        d = {'file': file, 'line': l, 'col': c, 'kind': k, 'severity': 'error', 'message': msg}
        if fn: d['fn'] = fn
        return d
    if not ld.ok:
        return None, None, [at(e.file, e.start, e.message, 'syntax' if e.syntax else 'module', e.fn_name) for e in ld.errors]
    c = typecheck.check_program(ld.program)
    if len(c.errs) > 0:
        return None, None, [at(e.owner.split('.')[0] if '.' in e.owner else None, e.start, e.message, 'type', e.fn_name) for e in c.errs]
    texts[None] = (path, src)
    return c.program, texts, []

COMPLETENESS = ('the contract determines a unique result', "the 'loose' relation restricts the results")

def severity(d):
    """As Vcgen.fs: a proof that fails or is not decided is an error; a completeness not decided, a warning."""
    if d.status == 'witness': return 'info'
    if d.status == 'loose-accepts-all': return 'warning'
    if d.label in COMPLETENESS and d.status in ('inconclusive', 'not-attempted'): return 'warning'
    return 'error'

def standard(name):
    return '.' in name and os.path.exists(os.path.join(STDLIB, name.split('.')[0] + '.quod'))

def place(texts, fn_name, start, stop):
    mod = fn_name.split('.')[0] if '.' in fn_name else None
    file, text = texts[mod] if mod in texts else texts[None]
    l1, c1 = linecol(text, start); l2, c2 = linecol(text, stop)
    return {'file': file, 'fn': fn_name, 'line': l1, 'col': c1, 'endLine': l2, 'endCol': c2}

def note(texts, n):
    """A note of style.quod (the style of a contract, a refusal, what to review) as a diagnostic."""
    j = place(texts, n.fn_name, n.start, n.stop)
    j.update({'kind': n.kind, 'status': n.status, 'severity': n.severity})
    if n.property: j['property'] = n.property
    j['message'] = n.message
    return j

def verify(path, timeout, require_contracts):
    prog, texts, errs = load(path)
    if prog is None: return None, errs
    fns = list(prog.fns)
    refused = [note(texts, n) for n in list(style.before_proofs(fns)) + list(capabilities.check(list(prog.types), fns))]
    if refused: return None, refused
    data = {d.name: d for d in prog.types}
    def text_of(f):
        mod = f.name.split('.')[0] if '.' in f.name else None
        return texts[mod][1] if mod in texts else texts[None][1]
    proved, diags, determined, with_contract = run_program(data, fns, timeout, text_of, require_contracts)
    ds = []
    for d in diags:
        kd = 'contract' if d.status in ('pinned-input', 'returns-argument') else 'loose' if d.status == 'witness' \
            else 'completeness' if d.label in COMPLETENESS else 'proof'
        j = place(texts, d.fn_name, d.start, d.stop)
        j.update({'kind': kd, 'status': d.status, 'severity': severity(d), 'property': d.label})
        if len(d.cex) > 0: j['witness' if kd == 'completeness' else 'counterexample'] = {p.name: p.value for p in d.cex}
        if d.evidence: j['evidence'] = d.evidence
        if d.reason: j['reason'] = d.reason
        j['message'] = d.message
        ds.append(j)
    # under --require-contracts, a missing contract is an error (style.raised)
    ds += [note(texts, style.raised(n) if require_contracts else n) for n in style.diagnostics(data, fns)]
    if require_contracts: ds += [note(texts, n) for n in style.required(fns)]
    ds += [note(texts, n) for n in style.review(data, fns)]
    lemmas = len([f for f in fns if f.is_lemma])
    return {'proved': proved, 'determined': determined, 'withContract': with_contract, 'lemmas': lemmas, 'program': prog}, ds

def text_of_diag(j):
    s = '%s(%d,%d): %s: ' % (j['file'], j['line'], j['col'], j['severity'])
    if j.get('fn'): s += 'in ' + j['fn'] + ': '
    s += j['message']
    pairs = j.get('counterexample') or j.get('witness')
    if pairs:
        s += ('\n    witness: ' if 'witness' in j else '\n    counterexample: ') + ', '.join(n + ' = ' + v for n, v in pairs.items())
    if j.get('reason') and j['reason'] not in ('timeout', 'budget'): s += '\n    solver: ' + j['reason']
    return s

REVIEW = 'used by the contracts of '
STYLES = [('properties', ' by properties'), ('model', ' by a model'), ('restated', ' restating the body'),
          ('none', ' missing (no ensures)'), ('lemma-as-function', ' lemma written as a function'),
          ('pinned-input', ' input fixed by its requires'), ('returns-argument', ' already guaranteed by its requires')]

def summary(r, ds):
    """Pipeline.summary: the counts, then the styles of the contracts and what to review."""
    errors = [d for d in ds if d['severity'] == 'error']
    failed = len([d for d in errors if d['kind'] == 'proof' and d['status'] != 'inconclusive'])
    unproved = len([d for d in errors if d['kind'] == 'proof' and d['status'] == 'inconclusive'])
    under = len([d for d in errors if d['kind'] == 'completeness' and d['status'] != 'loose-accepts-all'])
    loose_all = len([d for d in errors if d['status'] == 'loose-accepts-all'])
    counts = [(len([d for d in ds if d['kind'] == 'contract' and d['status'] == st and not standard(d.get('fn', ''))]), text) for st, text in STYLES]
    styles = ', '.join(str(n) + text for n, text in counts if n > 0)
    def freedom(fn):
        w = next((d for d in ds if d['kind'] == 'loose' and d['status'] == 'witness' and d.get('fn') == fn), None)
        if w is None: return fn
        pairs = w['counterexample']
        inputs = [(k, v) for k, v in pairs.items() if k not in ('result_a', 'result_b')]
        return fn + ' (' + ', '.join(k + ' = ' + v for k, v in inputs) + (': ' if inputs else '') + pairs['result_a'] + ' or ' + pairs['result_b'] + ')'
    loose = [freedom(d['fn']) for d in ds if d['kind'] == 'loose' and d['status'] == 'declared']
    models = []
    for d in ds:
        if d['kind'] != 'review': continue
        listed = d['property'][len(REVIEW):]
        users = [u for u in listed.split(', ') if not standard(u)]
        if standard(d['fn']) and not users: continue
        models.append(d['fn'] + ' (' + (', '.join(users) if standard(d['fn']) else listed) + ')')
    return ('%d proof obligation(s) proved' % r['proved'] + (', %d failed' % failed if failed else '')
            + (', %d not proved (inconclusive: no counterexample either)' % unproved if unproved else '')
            + '; %d of %d contract(s) determine their result' % (r['determined'], r['withContract'])
            + (', %d underspecified' % under if under else '')
            + (", %d with a 'loose' that accepts every result" % loose_all if loose_all else '')
            + ('; contracts: ' + styles if styles else '')
            + ('; %d lemma(s)' % r['lemmas'] if r['lemmas'] else '')
            + ('; loose: ' + ', '.join(loose) if loose else '')
            + ('; to review with the contracts: ' + ', '.join(models) if models else ''))

def shown(ds):
    """Not the warnings and notes about the standard library, which nobody writing a program can act on."""
    return [d for d in ds if d['severity'] == 'error' or not d['file'].startswith('stdlib/')]

def main(argv):
    if len(argv) < 2 or argv[0] not in ('check', 'build'):
        sys.stderr.write(__doc__); return 2
    command, path = argv[0], argv[1]
    opts = argv[2:]
    def opt(name, default=None):
        return opts[opts.index(name) + 1] if name in opts and opts.index(name) + 1 < len(opts) else default
    target = opt('--target', 'python')
    if target not in ('python', 'csharp', 'rust'):
        sys.stderr.write("error: unknown target '" + target + "' (python, csharp or rust)\n"); return 2
    cs_options = None
    if target == 'csharp':
        lang = csharp.latest_lang_version()
        if opt('--csharp-version') is not None:
            parsed = csharp.parse_lang_version(opt('--csharp-version'))
            if kind(parsed).endswith('_Err'):
                sys.stderr.write('error: ' + fields(parsed)[0] + '\n'); return 2
            lang = fields(parsed)[0]
        cs_options = csharp.Options(opt('--namespace', 'Quod.Generated'), opt('--check-requires') == 'all', lang, opt('--int') == 'big')
    timeout = int(opt('--timeout', '10')) * 1000
    global Z3, LOG
    Z3 = find_z3(opt('--z3'))
    if Z3 is None:
        sys.stderr.write('error: z3 not found; set QUOD_Z3, put it on the PATH, or pass --z3 PATH\n'); return 2
    if opt('--smt-log'): LOG = open(opt('--smt-log'), 'w', encoding='utf-8')
    if not os.path.exists(path):
        sys.stderr.write('error: no file ' + path + '\n'); return 2
    r, ds = verify(path, timeout, '--require-contracts' in opts)
    if '--json' in opts:
        out = {'file': path, 'verified': r is not None and not any(d['severity'] == 'error' for d in ds), 'diagnostics': shown(ds)}
        if r is not None:
            out['proved'] = r['proved']; out['determined'] = r['determined']; out['withContract'] = r['withContract']
        print(json.dumps(out, indent=1, ensure_ascii=False))
    else:
        for d in shown(ds):
            if d['severity'] != 'info': sys.stderr.write(text_of_diag(d) + '\n')  # notes: in the summary
    if r is None:
        if '--json' not in opts: sys.stderr.write('rejected: the program does not load or type-check\n')
        return 1
    ok = not any(d['severity'] == 'error' for d in ds)
    if command == 'check':
        if '--json' not in opts:
            if ok: print('verified: ' + summary(r, ds))
            else: sys.stderr.write('rejected: ' + summary(r, ds) + '\n')
        return 0 if ok else 1
    if not ok:
        sys.stderr.write('not built: ' + summary(r, ds) + '. Fix the proofs, or build with quod build --runtime-checks\n')
        return 1
    prog = r['program']
    imported = list(codegen.imported_modules(prog))
    caps = [m for m in imported if m in CAPABILITIES]
    if caps:
        sys.stderr.write('not built: the runtime of ' + ', '.join(caps) + ' is not written in Quod; build it with quod build\n')
        return 1
    out_dir = opt('-o', os.path.dirname(os.path.abspath(path)))
    os.makedirs(out_dir, exist_ok=True)
    name = os.path.splitext(os.path.basename(path))[0]
    if target == 'csharp':
        why = csharp.collision(path, prog)
        if why != '':
            sys.stderr.write(why + '\n'); return 1
        codes = []
        for m, source in [('', path)] + [(m, m + '.quod') for m in imported]:
            built = csharp.module_csharp(prog, path, m, source, cs_options, VERSION)
            if kind(built).endswith('_Err'):
                sys.stderr.write(fields(built)[0] + '\n'); return 1
            codes.append((csharp.output_file(source), fields(built)[0]))
        for file, code in codes:
            open(os.path.join(out_dir, file), 'w', encoding='utf-8', newline='\n').write(code)
        print('built ' + os.path.join(out_dir, codes[0][0]) + ' (' + summary(r, ds) + ')')
        return 0
    if target == 'rust':
        why = rust.collision(path, prog)
        if why != '':
            sys.stderr.write(why + '\n'); return 1
        codes = []
        for m, source in [('', path)] + [(m, m + '.quod') for m in imported]:
            built = rust.module_rust(prog, path, m, source, opt('--int') == 'big', VERSION)
            if kind(built).endswith('_Err'):
                sys.stderr.write(fields(built)[0] + '\n'); return 1
            codes.append((rust.output_file(source), fields(built)[0]))
        for file, code in codes:
            open(os.path.join(out_dir, file), 'w', encoding='utf-8', newline='\n').write(code)
        print('built ' + os.path.join(out_dir, codes[0][0]) + ' (' + summary(r, ds) + ')')
        return 0
    for m, source in [('', os.path.basename(path))] + [(m, m + '.quod') for m in imported]:
        code = codegen.module_code(prog, m, source, VERSION, 'proved')
        open(os.path.join(out_dir, (m or name) + '.py'), 'w', encoding='utf-8', newline='\n').write(code)
    print('built ' + os.path.join(out_dir, name + '.py') + ' (' + summary(r, ds) + ')')
    return 0

if __name__ == '__main__':
    import threading
    sys.setrecursionlimit(1000000)
    threading.stack_size(256 * 1024 * 1024 - 4096)
    code = [2]
    def go(): code[0] = main(sys.argv[1:])
    t = threading.Thread(target=go); t.start(); t.join()
    sys.exit(code[0])
