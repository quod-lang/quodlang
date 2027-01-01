"""Runs Quod programs and looks at every contract on the way, apart from the compiler and from its evaluator.

Integers are Python's. What the outside world gives (a draw, a reading, a write that may fail) is drawn at random within what
the real host may do, and not taken from the model of the standard library. A broken promise raises Violation.
"""
import os
import sys

import lang

STDLIB = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))), "stdlib")
CAPS = {"clock": "Clock", "rand": "Rand", "files": "Files", "console": "Console"}
LIMITS = {"i32": (-2 ** 31, 2 ** 31 - 1), "i64": (-2 ** 63, 2 ** 63 - 1)}
ARITH = ("+", "-", "*", "/", "%")


class Violation(Exception):
    """What the program promised, or what Quod proves of every run, and that this run breaks."""
    def __init__(self, kind, where, what=""):
        super().__init__(kind + " in " + where + (": " + what if what else ""))
        self.kind, self.where = kind, where


class TooLong(Exception):
    """Too many steps: nothing is concluded."""


class Unknown(Exception):
    """Something this interpreter does not know."""


class Return(Exception):
    def __init__(self, v):
        self.v = v


class Data:
    """A struct (tag = its name) or a case of an enum."""
    __slots__ = ("type", "tag", "vals", "h")

    def __init__(self, type_, tag, vals):
        self.type, self.tag, self.vals, self.h = type_, tag, vals, None

    def __eq__(self, o):
        return isinstance(o, Data) and self.tag == o.tag and self.type == o.type and self.vals == o.vals

    def __hash__(self):
        if self.h is None:
            self.h = hash((self.tag, self.vals))
        return self.h

    def __lt__(self, o):
        return self.vals < o.vals

    def __repr__(self):
        m = self.type.split(".")[0] + "." if "." in self.type else ""
        return m + self.tag + ("(" + ", ".join(map(show, self.vals)) + ")" if self.vals else "")


class Map:
    __slots__ = ("d", "h")

    def __init__(self, d):
        self.d, self.h = d, None

    def __eq__(self, o):
        return isinstance(o, Map) and self.d == o.d

    def __hash__(self):
        if self.h is None:
            self.h = hash(frozenset(self.d.items()))
        return self.h


class Cap:
    """A capability: what a contract can read of it."""
    __slots__ = ("kind", "state")

    def __init__(self, kind, state):
        self.kind, self.state = kind, state

    def __eq__(self, o):
        return isinstance(o, Cap) and self.kind == o.kind and self.state == o.state

    def __hash__(self):
        return hash((self.kind, self.state))


def show(v):
    """A value as Quod writes it."""
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, int):
        return str(v)
    if isinstance(v, str):
        return lang.escape(v, "'")
    if isinstance(v, Seq):
        return "[" + ", ".join(map(show, v)) + "]"
    if isinstance(v, tuple):
        return "(" + ", ".join(map(show, v)) + ")"
    if isinstance(v, frozenset):
        return "set_of([" + ", ".join(map(show, sorted(v, key=repr))) + "])"
    if isinstance(v, Map):
        return "map_of([" + ", ".join("(" + show(k) + ", " + show(x) + ")" for k, x in v.d.items()) + "])"
    if isinstance(v, Cap):
        return v.kind + "(" + (show(v.state) if not isinstance(v.state, tuple) else ", ".join(map(show, v.state))) + ")"
    return repr(v)


class Seq(tuple):
    """A sequence; a plain tuple is a tuple."""
    __slots__ = ()


OPTION_NONE = Data("option.Option", "None", ())


def some(v):
    return Data("option.Option", "Some", (v,))


def size(v):
    """The measure of a value: the size of a tree, or a number."""
    if isinstance(v, Data):
        return 1 + sum(size(x) for x in v.vals if not isinstance(x, (int, str)))
    if isinstance(v, Seq):
        return sum(size(x) for x in v if isinstance(x, (Data, tuple)))
    return 0


def text(s):
    return Seq(s)


class Module:
    def __init__(self, name, prog):
        self.name, self.prog = name, prog
        self.fns = {f.name: f for f in prog.fns()}
        self.structs = {x[0]: x for k, x in prog.items if k == "struct"}
        self.enums = {x[0]: x for k, x in prog.items if k == "enum"}
        self.cases = {c: (x, fs) for k, x in prog.items if k == "enum" for c, fs in x[2]}
        self.interfaces = {x[0]: x for k, x in prog.items if k == "interface"}
        self.impls = [x for k, x in prog.items if k == "implement"]


_lib = {}


def library(name):
    if name not in _lib:
        with open(os.path.join(STDLIB, name + ".quod"), encoding="utf-8") as f:
            _lib[name] = lang.parse(f.read())
    return _lib[name]


class Frame:
    __slots__ = ("mod", "env", "fn", "where", "result", "code", "given")

    def __init__(self, mod, env, fn, where, code):
        self.mod, self.env, self.fn, self.where, self.result, self.code, self.given = mod, env, fn, where, None, code, None


class Interp:
    def __init__(self, prog, rng, fuel=60000, replay=False, modules=None):
        self.rng, self.fuel0, self.fuel, self.replay = rng, fuel, fuel, replay
        self.root = Module("", prog)
        self.mods = {"": self.root}
        todo = list(prog.imports)
        while todo:
            n = todo.pop()
            if n not in self.mods:
                p = (modules or {}).get(n) or library(n)
                self.mods[n] = Module(n, p)
                todo += p.imports
        self.methods = {}       # (type, name) -> (module, Fn, the Fn of the interface, its module)
        self.laws = []
        for m in self.mods.values():
            for iname, tname, fns in m.impls:
                im, iface = self.find(m, iname, "interfaces")
                tkey = self.typename(m, tname)
                own = {f.name: f for f in fns}
                for decl in iface[1]:
                    f = own.get(decl.name)
                    if f is None:
                        if decl.kind != "law":
                            raise Unknown("a method that is missing")
                        f = lang.Fn("law", decl.name)
                        f.params, f.body = decl.params, []
                    self.methods[(tkey, decl.name)] = (m, f, decl, im)
                    self.laws.append((tkey, decl.name))
        self.stack, self.reading_now = [], set()
        self.coverage = set()
        self.arith = {}          # id of a node of code -> the bounded type of its result
        if any(t in lang.show(prog) for t in ("i32", "i64")):
            import types_
            types_.annotate(self)

    def find(self, m, name, table):
        if "." in name:
            a, b = name.split(".", 1)
            mm = self.mods.get(a)
            if mm is None:
                raise Unknown(name)
            return mm, getattr(mm, table)[b]
        return m, getattr(m, table)[name]

    def typename(self, m, n):
        return n if "." in n or not m.name else m.name + "." + n

    # --- calls --------------------------------------------------------------------------------------
    def step(self):
        self.fuel -= 1
        if self.fuel < 0:
            raise TooLong()

    def clauses(self, f, decl, im, m):
        out = [(k[0], k, m) for k in f.clauses]
        if decl is not None and decl is not f:
            out += [(k[0], k, im) for k in decl.clauses]
        return out

    def invoke(self, m, f, args, checked, decl=None, im=None, label=None):
        """A call. `checked`: the run of code or of a proof, which looks at the contracts; else a contract being read."""
        self.step()
        if m.name in CAPS and (r := self.host(m.name, f.name, args)) is not None:
            return r[0]
        where = label or (m.name + "." if m.name else "") + f.name
        names = [p[0] for p in f.params]
        if len(names) != len(args):
            raise Unknown("the number of arguments of " + where)
        params = (decl or f).params
        fr = Frame(m, dict(zip(names, args)), f, where, checked)
        fr.given = dict(fr.env)
        if f.body is None:
            raise Unknown("no body")
        if not checked:
            # a definition read on the values that it is being read on never ends
            key = (m.name, f.name, label, tuple(args))
            if key in self.reading_now:
                raise Violation("termination", where, "called on the same values")
            self.reading_now.add(key)
            try:
                return self.body(f, fr)
            finally:
                self.reading_now.discard(key)
        cl = self.clauses(f, decl, im, m)
        for a, (n, t) in zip(args, params):
            self.fits(a, t, "the parameter " + n + " of", where, im or m)
        for k, c, cm in cl:
            if k == "requires" and not self.ev(c[1], self.contract(fr, cm, decl)):
                raise Violation("requires", where, lang.bare(c[1]))
        dec = [c for k, c, cm in cl if k == "decreases"]
        now = None
        if dec:
            v = self.ev(dec[0][1], self.contract(fr, m, None))
            now = v if type(v) is tuple else (v,)
        key = (m.name, f.name, label)
        for (k2, before) in reversed(self.stack):
            if k2 == key:
                if now is not None and before is not None and not self.smaller(now, before):
                    raise Violation("termination", where, show(now) + " after " + show(before))
                break
        self.stack.append((key, now))
        try:
            r = self.body(f, fr)
        finally:
            self.stack.pop()
        ret = (decl or f).ret
        if ret is not None:
            self.fits(r, ret, "the result of", where, im or m)
        for k, c, cm in cl:
            if k in ("ensures", "property"):
                g = self.contract(fr, cm, decl)
                g.result = r
                if not self.ev(c[1], g):
                    raise Violation(k, where, lang.bare(c[1]) + " with " + ", ".join(n + " = " + show(a) for n, a in zip(names, args)) + (
                        ", result = " + show(r) if ret is not None else ""))
        return r

    def contract(self, fr, m, decl):
        """The frame in which a clause is read: the parameters as they were given."""
        own = dict(fr.given)
        if decl is not None:
            own.update(zip([p[0] for p in decl.params], fr.given.values()))
        return Frame(m, own, fr.fn, fr.where, False)

    def smaller(self, a, b):
        for x, y in zip(a, b):
            if isinstance(x, Data) or isinstance(y, Data):
                x, y = size(x), size(y)
            if x < y:
                return y >= 0 if isinstance(y, int) else True
            if x > y:
                return False
        return len(a) > len(b)

    def body(self, f, fr):
        try:
            return self.block(f.body, fr)
        except Return as r:
            return r.v

    def fits(self, v, t, what, where, m, depth=0):
        if t == "nat" and v < 0:
            raise Violation("nat", where, what + " is " + str(v))
        if t in LIMITS and not LIMITS[t][0] <= v <= LIMITS[t][1]:
            raise Violation("bounds", where, what + " is " + str(v))
        if isinstance(t, tuple) and depth < 6:
            if t[0] in ("seq", "set") and t[1] in ("nat", "i32", "i64"):
                for x in v:
                    self.fits(x, t[1], what, where, m, depth + 1)
            elif t[0] == "tup" and type(v) is tuple:
                for x, u in zip(v, t[1:]):
                    self.fits(x, u, what, where, m, depth + 1)

    # --- the host -----------------------------------------------------------------------------------
    def host(self, kind, op, a):
        """What a capability answers, in a list of one; None for a function that is ordinary Quod."""
        r, replay = self.rng, self.replay
        if kind == "rand" and op == "below":
            if a[1] <= 0:
                raise Violation("requires", "rand.below")
            return [(a[0], 0 if replay else r.choice([0, a[1] - 1, r.randrange(a[1]), r.randrange(a[1])]))]
        if kind == "clock":
            last = a[0].state
            if op == "last":
                return [last]
            if op == "ticks":
                n = last + (1 if replay else r.choice([0, 0, 1, 1, 2, 7, 1000]))
                return [(Cap("clock", n), n)]
            if op == "unix":
                return [(a[0], 0 if replay else r.choice([0, 1, 100, 200, r.randrange(10 ** 9)]))]
        if kind == "console":
            out, inp = a[0].state
            if op == "written":
                return [out]
            if op == "pending":
                return [inp]
            if op == "say":
                return [Cap("console", (Seq(out + (a[1],)), inp))]
            if op == "say_error":
                return [a[0]]
            if op == "ready":
                return [(a[0], True if replay or not inp else r.random() < 0.5)]
            if op == "read_line":
                return [(a[0], OPTION_NONE) if not inp else (Cap("console", (out, Seq(inp[1:]))), some(inp[0]))]
        if kind == "files":
            d = a[0].state
            fail = not replay and r.random() < 0.4
            if op == "contents":
                return [d]
            if op in ("read_file", "try_read"):
                there = a[1] in d.d and not (op == "try_read" and fail)
                return [(a[0], some(d.d[a[1]]) if there else OPTION_NONE)]
            if op in ("write_file", "try_write"):
                n = Cap("files", Map({**d.d, a[1]: a[2]}))
                return [n] if op == "write_file" else [(a[0], False) if fail else (n, True)]
            if op in ("delete_file", "try_delete"):
                n = Cap("files", Map({k: v for k, v in d.d.items() if k != a[1]}))
                return [n] if op == "delete_file" else [(a[0], False) if fail else (n, True)]
            if op == "list_files":
                start = a[1] + tuple("/") if a[1] else ()
                names = [Seq(p[len(start):]) for p in sorted(d.d) if p[:len(start)] == start and len(p) > len(start)]
                return [(a[0], Seq(n for n in names if "/" not in n))]
        return None

    # --- statements ---------------------------------------------------------------------------------
    def block(self, ss, fr):
        v = None
        for s in ss:
            v = self.stmt(s, fr)
        return v

    def stmt(self, s, fr):
        self.step()
        k = s[0]
        if k == "let":
            v = self.ev(s[4], fr)
            if s[3] is not None:
                self.fits(v, s[3], "the variable " + s[2], fr.where, fr.mod)
            fr.env = {**fr.env, s[2]: v} if s[2] in fr.env else fr.env
            fr.env[s[2]] = v
        elif k == "assign":
            fr.env[s[1]] = self.ev(s[2], fr)
        elif k == "assert":
            if not self.ev(s[1], self.reading(fr)):
                raise Violation("assert", fr.where, lang.bare(s[1]) + self.values(fr))
            self.coverage.add(id(s))
        elif k == "return":
            raise Return(self.ev(s[1], fr))
        elif k == "final":
            return self.ev(s[1], fr)
        elif k == "do":
            self.ev(s[1], fr)
        elif k == "ifs":
            if self.ev(s[1], fr):
                return self.block(s[2], fr)
            if s[3] is not None:
                return self.block(s[3], fr)
        elif k == "while":
            before = None
            while True:
                self.step()
                g = self.reading(fr)
                for i in s[2]:
                    if not self.ev(i, g):
                        raise Violation("invariant", fr.where, lang.bare(i) + self.values(fr))
                if not self.ev(s[1], fr):
                    break
                if s[3] is not None:
                    now = self.ev(s[3], self.reading(fr))
                    now = now if type(now) is tuple else (now,)
                    if before is not None and not self.smaller(now, before):
                        raise Violation("termination", fr.where, "loop: " + show(now) + " after " + show(before))
                    before = now
                self.block(s[4], fr)
        elif k == "matchs":
            v = self.ev(s[1], fr)
            for c, bs, b in s[2]:
                if c == "_" or c == v.tag:
                    fr.env.update({n: x for n, x in zip(bs, v.vals) if n != "_"})
                    return self.block(b, fr)
            raise Unknown("no case for " + show(v))
        else:
            raise Unknown(k)

    def values(self, fr):
        return " with " + ", ".join(n + " = " + show(v) for n, v in fr.env.items())

    def reading(self, fr):
        g = Frame(fr.mod, fr.env, fr.fn, fr.where, False)
        return g

    # --- expressions --------------------------------------------------------------------------------
    def ev(self, e, fr):
        self.step()
        k = e[0]
        if k in ("int", "bool", "char"):
            return e[1]
        if k == "str":
            return Seq(e[1])
        if k == "var":
            if e[1] in fr.env:
                return fr.env[e[1]]
            return self.construct(e[1], [], fr)
        if k == "bin":
            return self.bin(e, fr)
        if k == "call":
            return self.call(e[1], e[2], fr)
        if k == "if":
            return self.ev(e[2] if self.ev(e[1], fr) else e[3], fr)
        if k == "result":
            return fr.result
        if k == "not":
            return not self.ev(e[1], fr)
        if k == "neg":
            v = -self.ev(e[1], fr)
            if fr.code and id(e) in self.arith:
                self.fits(v, self.arith[id(e)], "an operation", fr.where, fr.mod)
            return v
        if k == "idx":
            s, i = self.ev(e[1], fr), self.ev(e[2], fr)
            if isinstance(s, Map):
                if i not in s.d:
                    raise Violation("key", fr.where, lang.ex(e))
                return s.d[i]
            if not 0 <= i < len(s):
                raise Violation("index", fr.where, lang.ex(e) + " at " + str(i) + " of " + str(len(s)))
            return s[i]
        if k == "slice":
            s = self.ev(e[1], fr)
            a = self.ev(e[2], fr) if e[2] else 0
            b = self.ev(e[3], fr) if e[3] else len(s)
            if not 0 <= a <= b <= len(s):
                raise Violation("slice", fr.where, lang.ex(e))
            return Seq(s[a:b])
        if k == "list":
            return Seq(self.ev(x, fr) for x in e[1])
        if k == "tup":
            return tuple(self.ev(x, fr) for x in e[1])
        if k == "field":
            v = self.ev(e[1], fr)
            if isinstance(e[2], int):
                return v[e[2]]
            m, s = self.find(fr.mod, v.type, "structs") if "." in v.type else (self.root, self.root.structs[v.type])
            return v.vals[[f[0] for f in s[2]].index(e[2])]
        if k == "with":
            v = self.ev(e[1], fr)
            m, s = self.find(fr.mod, v.type, "structs") if "." in v.type else (self.root, self.root.structs[v.type])
            vals, names = list(v.vals), [f[0] for f in s[2]]
            for n, x in zip(e[2], e[3]):
                vals[names.index(n)] = self.ev(x, fr)
                self.fits(vals[names.index(n)], s[2][names.index(n)][1], "the field " + n, fr.where, m)
            return Data(v.type, v.tag, tuple(vals))
        if k == "match":
            v = self.ev(e[1], fr)
            for c, bs, b in e[2]:
                if c == "_" or c == v.tag:
                    g = Frame(fr.mod, {**fr.env, **{n: x for n, x in zip(bs, v.vals) if n != "_"}}, fr.fn, fr.where, fr.code)
                    g.result = fr.result
                    return self.ev(b, g)
            raise Unknown("no case for " + show(v))
        if k == "quant":
            lo, hi = self.ev(e[3], fr), self.ev(e[4], fr)
            return self.quant(e[1], e[2], range(lo, hi), e[5], fr)
        if k == "quantin":
            return self.quant(e[1], e[2], self.ev(e[3], fr), e[4], fr)
        if k == "method":
            v = self.ev(e[1], fr)
            if not isinstance(v, Data):
                raise Unknown("a method of " + show(v))
            key = (v.type, e[2])
            if key not in self.methods:
                raise Unknown("no method " + e[2])
            m, f, decl, im = self.methods[key]
            return self.invoke(m, f, [v] + [self.ev(a, fr) for a in e[3]], fr.code, decl, im, v.type + "." + e[2])
        raise Unknown(k)

    def quant(self, q, v, xs, body, fr):
        g = Frame(fr.mod, dict(fr.env), fr.fn, fr.where, False)
        g.result = fr.result
        for x in xs:
            g.env[v] = x
            if self.ev(body, g) != (q == "forall"):
                return q != "forall"
        return q == "forall"

    def bin(self, e, fr):
        op = e[1]
        a = self.ev(e[2], fr)
        if op == "&&":
            return a and self.ev(e[3], fr)
        if op == "||":
            return a or self.ev(e[3], fr)
        if op == "==>":
            return not a or self.ev(e[3], fr)
        b = self.ev(e[3], fr)
        if op in ("==", "<==>"):
            return a == b
        if op == "!=":
            return a != b
        if op == "<":
            return a < b
        if op == "<=":
            return a <= b
        if op == ">":
            return a > b
        if op == ">=":
            return a >= b
        if op == "in":
            return a in (b.d if isinstance(b, Map) else b)
        if op == "+" and isinstance(a, tuple):
            self.fuel -= (len(a) + len(b)) // 8
            return Seq(a + b)
        if op == "+":
            r = a + b
        elif op == "-":
            r = a - b
        elif op == "*":
            r = a * b
            if r.bit_length() > 4000:
                raise TooLong()
        else:
            if b == 0:
                raise Violation("division", fr.where, lang.ex(e))
            m = a % abs(b)
            r = m if op == "%" else (a - m) // b
        if fr.code and id(e) in self.arith:
            self.fits(r, self.arith[id(e)], lang.ex(e), fr.where, fr.mod)
        return r

    def construct(self, name, args, fr):
        """A struct, or a case of an enum."""
        m, n = fr.mod, name
        if "." in name:
            a, n = name.split(".", 1)
            m = self.mods.get(a) or fr.mod
        if n in m.structs:
            tn, tag, ts = self.typename(m, n), n, [t for _, t in m.structs[n][2]]
        elif n in m.cases:
            x, fs = m.cases[n]
            tn, tag, ts = self.typename(m, x[0]), n, [t for _, t in fs]
        else:
            raise Unknown("the name " + name)
        for a, t in zip(args, ts):
            self.fits(a, t, "a field of " + tag, fr.where, m)
        return Data(tn, tag, tuple(args))

    def call(self, name, argx, fr):
        args = [self.ev(a, fr) for a in argx]
        m, n = fr.mod, name
        if "." in name:
            a, n = name.split(".", 1)
            m = self.mods[a]
        if n in m.fns:
            return self.invoke(m, m.fns[n], args, fr.code or m.fns[n].kind == "lemma")
        if n in BUILTIN:
            return BUILTIN[n](self, fr, *args)
        return self.construct(name, args, fr)


def need(ok, kind, fr):
    if not ok:
        raise Violation(kind, fr.where)


def b_put(it, fr, m, k, v):
    it.fuel -= len(m.d) // 8
    return Map({**m.d, k: v})


def b_remove(it, fr, m, k):
    if isinstance(m, Map):
        return Map({a: b for a, b in m.d.items() if a != k})
    return m - {k}


def b_char_of(it, fr, n):
    need(0 <= n <= 0x10FFFF and not 0xD800 <= n <= 0xDFFF, "char", fr)
    return chr(n)


def b_to(t):
    def f(it, fr, x):
        it.fits(x, t, "to_" + t, fr.where, fr.mod)
        return x
    return f


BUILTIN = {
    "len": lambda it, fr, s: len(s.d) if isinstance(s, Map) else len(s),
    "put": b_put, "remove": b_remove, "add": lambda it, fr, s, x: s | {x},
    "keys": lambda it, fr, m: frozenset(m.d), "union": lambda it, fr, a, b: a | b, "inter": lambda it, fr, a, b: a & b,
    "diff": lambda it, fr, a, b: a - b, "subset": lambda it, fr, a, b: a <= b,
    "map_of": lambda it, fr, xs: Map(dict(xs)), "set_of": lambda it, fr, xs: frozenset(xs),
    "sorted": lambda it, fr, s: Seq(sorted(s)), "sorted_keys": lambda it, fr, m: Seq(sorted(m.d)),
    "to_i32": b_to("i32"), "to_i64": b_to("i64"), "code": lambda it, fr, c: ord(c), "char_of": b_char_of,
}


# --- inputs -----------------------------------------------------------------------------------------

def pool(prog):
    """Integers worth trying: the constants, what is near, and the solutions of k * x == c and x * x == c."""
    cs, src = set(), lang.show(prog)
    for k, t in lang.tokens(src):
        if k == "num" and len(t) < 30:
            cs.add(int(t))
    out, near = set(), set()
    for c in sorted(cs)[:40]:
        near |= {c, c - 1, c + 1}
        r = int(c ** 0.5) if c < 2 ** 1000 else 0
        for q in (r - 1, r, r + 1):
            if q * q == c and c > 1:
                out |= {q, -q}
        q = round(c ** (1 / 3)) if c < 2 ** 1000 else 0
        if c > 1 and q ** 3 == c:
            out |= {q, q + 1, -q, -q - 1, -q + 1}
        for k in cs:
            if 1 < k < c and c % k == 0:
                out |= {c // k, -(c // k)}
            if c > 20 and k < c:            # x % c == k
                out |= {k + c * j for j in (1, 2, 5, 7)}
            if c > 20 and -k < 0:           # x + c < 0
                out.add(-c - 1)
    return sorted(near), sorted(out - near)


def other_results(prog, kept, rng, limit=60):
    """Results, other than that of the code, that a contract accepts on one input: [(function, args, result, other)]. The
    contract leaves the result open there, and a contract without `loose` must not."""
    it, out, done = Interp(prog, rng), [], {}
    gen = Inputs(it, rng, pool(prog))
    for f, decl, tn, args, res in kept:
        if decl is not None or f.kind != "fn" or not f.of("ensures") or f.of("loose") or f.name in [o[0] for o in out]:
            continue
        done[f.name] = done.get(f.name, 0) + 1
        if done[f.name] > limit:
            continue
        seen = [k[4] for k in rng.sample(kept, min(8, len(kept))) if k[0] is f]
        for _ in range(12):
            try:
                other = rng.choice(seen) if seen and rng.random() < 0.4 else near(gen, res, rng) if rng.random() < 0.5 else gen.value(f.ret, it.root)
                if other == res:
                    continue
                it.fuel, it.stack, it.reading_now = it.fuel0, [], set()
                it.fits(other, f.ret, "", "", it.root)
                fr = Frame(it.root, dict(zip([p[0] for p in f.params], args)), f, f.name, False)
                fr.result = other
                if all(it.ev(c, fr) for c in f.of("ensures")):
                    out.append((f.name, args, res, other))
                    break
            except (Violation, TooLong, Unknown, KeyError, TypeError, ValueError, AttributeError, RecursionError):
                continue
    return out


def near(gen, v, rng):
    """A value that looks like v."""
    if isinstance(v, bool):
        return not v
    if isinstance(v, int):
        return v + rng.choice([-1, 1, 7])
    if isinstance(v, Seq) and v:
        i = rng.randrange(len(v))
        return Seq(v[:i] + v[i + 1:]) if rng.random() < 0.5 else Seq(v[:i] + (near(gen, v[i], rng),) + v[i + 1:])
    if isinstance(v, tuple) and v:
        i = rng.randrange(len(v))
        return v[:i] + (near(gen, v[i], rng),) + v[i + 1:]
    if isinstance(v, Data) and v.vals:
        i = rng.randrange(len(v.vals))
        return Data(v.type, v.tag, v.vals[:i] + (near(gen, v.vals[i], rng),) + v.vals[i + 1:])
    return v


class Inputs:
    def __init__(self, it, rng, ints, easy=False):
        self.it, self.rng, self.easy = it, rng, easy
        self.near, self.solved = ints
        ints = self.near + self.solved
        self.small = [i for i in self.solved if 6 < i <= 60] or [i for i in self.near if 6 < i <= 60]

    def int(self):
        r = self.rng.random()
        if self.easy:
            return self.rng.choice(self.near) if r < 0.4 and self.near else self.rng.randint(-6, 6)
        if r < 0.35 and self.solved:
            return self.rng.choice(self.solved)
        if r < 0.5 and self.near:
            return self.rng.choice(self.near)
        if r < 0.9:
            return self.rng.randint(-8, 12)
        return self.rng.choice([-1, 1]) * self.rng.randrange(10 ** self.rng.randint(2, 8))

    def length(self, depth):
        if depth == 0 and self.small and not self.easy and self.rng.random() < 0.4:
            return self.rng.choice(self.small)
        return self.rng.choice([0, 1, 1, 2, 3, 4]) if depth < 2 else self.rng.choice([0, 0, 1, 2])

    def value(self, t, m, depth=0, sub=None):
        r, it = self.rng, self.it
        if t == "int":
            return self.int()
        if t == "nat":
            return abs(self.int())
        if t in LIMITS:
            lo, hi = LIMITS[t]
            return r.choice([lo, hi, hi - 1, lo + 1]) if r.random() < 0.15 else max(lo, min(hi, self.int()))
        if t == "bool":
            return r.random() < 0.5
        if t == "char":
            return r.choice("ab01 -;,/Z\n")
        if t == "string":
            return Seq(r.choice("ab01 -;,/") for _ in range(self.length(depth)))
        if t[0] == "seq":
            n = self.length(depth)
            if n and r.random() < 0.3:
                return Seq([self.value(t[1], m, depth + 1, sub)] * n)
            return Seq(self.value(t[1], m, depth + 1, sub) for _ in range(n))
        if t[0] == "set":
            return frozenset(self.value(t[1], m, depth + 1, sub) for _ in range(min(6, self.length(depth))))
        if t[0] == "map":
            return Map({self.value(t[1], m, depth + 1, sub): self.value(t[2], m, depth + 1, sub) for _ in range(min(6, self.length(depth)))})
        if t[0] == "tup":
            return tuple(self.value(x, m, depth + 1, sub) for x in t[1:])
        if t[0] == "named":
            name, args = t[1], t[2:]
            if sub and name in sub:
                return self.value(sub[name], m, depth, None)
            if "." in name:
                a, n = name.split(".", 1)
                mm = it.mods[a]
            else:
                mm, n = m, name
            if mm.name in CAPS and n == CAPS[mm.name]:
                return self.cap(mm.name)
            if n in mm.structs:
                x = mm.structs[n]
                s = dict(zip(x[1], args))
                return Data(it.typename(mm, n), n, tuple(self.value(ft, mm, depth + 1, s) for _, ft in x[2]))
            if n in mm.enums:
                x = mm.enums[n]
                s = dict(zip(x[1], args))
                cases = x[2]
                if depth > 3 + r.randrange(3):
                    cases = [c for c in cases if not any(mentions(ft, n) for _, ft in c[1])] or cases
                c, fs = r.choice(cases)
                if depth > 40:
                    raise Unknown("no end")
                return Data(it.typename(mm, n), c, tuple(self.value(ft, mm, depth + 1, s) for _, ft in fs))
            if n in mm.interfaces:
                own = sorted({k for k in it.methods if it.methods[k][2] in mm.interfaces[n][1]})
                if own:
                    return self.value(("named", r.choice(own)[0]), it.root, depth)
        raise Unknown("values of " + str(t))

    def cap(self, k):
        r = self.rng
        if k == "rand":
            return Cap("rand", 0)
        if k == "clock":
            return Cap("clock", r.choice([0, 5, 1000]))
        line = lambda: Seq(r.choice("ab1") for _ in range(r.randrange(3)))
        if k == "console":
            return Cap("console", (Seq(), Seq(line() for _ in range(r.randrange(4)))))
        return Cap("files", Map({line(): line() for _ in range(r.randrange(4))}))


def mentions(t, n):
    return isinstance(t, tuple) and (t[:2] == ("named", n) or any(mentions(x, n) for x in t[1:]))


INSTANCE = ["int", "int", "nat", "bool", ("seq", "int")]


def entries(it):
    """What can be run: each function and lemma of the program, each method and law of an implementation."""
    out = []
    for f in it.root.fns.values():
        if f.kind != "spec" and f.body is not None and not f.tparams:     # a generic is proved for the types it is used with
            out.append((it.root, f, None, None, None))
    for (tn, n), (m, f, decl, im) in it.methods.items():
        if m is it.root:
            out.append((m, f, decl, im, tn))
    return out


def try_run(it, entry, args):
    """One run: ('ok', result), ('broken', Violation), ('refused',) when the requires do not hold, ('long',), ('unknown', why)."""
    m, f, decl, im, tn = entry
    it.fuel, it.stack, it.reading_now = it.fuel0, [], set()
    label = tn + "." + f.name if tn else None
    names = [p[0] for p in (decl or f).params]
    try:
        for k, c, cm in it.clauses(f, decl, im, m):
            if k == "requires" and not it.ev(c[1], Frame(cm, dict(zip(names, args)), f, "", False)):
                return ("refused",)
    except Violation:
        return ("refused",)
    except TooLong:
        return ("long",)
    except (Unknown, KeyError, AttributeError, TypeError, ValueError) as x:
        return ("unknown", repr(x))
    try:
        return ("ok", it.invoke(m, f, list(args), True, decl, im, label))
    except Violation as v:
        return ("broken", v)
    except (TooLong, RecursionError):
        return ("long",)
    except (Unknown, KeyError, AttributeError, TypeError, ValueError, IndexError) as x:
        return ("unknown", type(x).__name__ + " " + str(x))


def explore(prog, rng, runs=60, tries=4, only=None, fuel=60000, modules=None, stop=True, keep=None, easy=False):
    """Runs every entry on inputs its requires accept. Returns ([(function, args, Violation)], the number of runs, notes)."""
    found, count, notes = [], 0, set()
    it = Interp(prog, rng, fuel, replay=easy, modules=modules)
    ints = pool(prog)
    for entry in entries(it):
        m, f, decl, im, tn = entry
        if only and f.name not in only:
            continue
        gen = Inputs(it, rng, ints, easy)
        done = long = 0
        for _ in range(runs * tries):
            if done >= runs or long >= 4:
                break
            sub = {p: rng.choice(INSTANCE) for p in f.tparams}
            try:
                args = [it_self(gen, tn, it) if t == "self" else gen.value(t, m, 0, sub) for _, t in (decl or f).params]
            except Unknown as x:
                notes.add(f.name + ": " + str(x))
                break
            r = try_run(it, entry, args)
            if r[0] == "refused":
                continue
            done += 1
            if r[0] == "broken":
                found.append(((tn + "." if tn else "") + f.name, args, r[1]))
                if stop:
                    return found, count + done, notes
                break
            if r[0] == "long":
                long += 1
                notes.add(f.name + ": long")
            if r[0] == "unknown":
                notes.add(f.name + ": " + r[1])
                break
            if keep is not None and r[0] == "ok":
                keep.append((f, decl, tn, args, r[1]))
        count += done
    return found, count, notes


def it_self(gen, tn, it):
    return gen.value(("named", tn), it.root)


sys.setrecursionlimit(9000)
