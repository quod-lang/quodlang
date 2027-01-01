"""Looks for false proofs: programs that `quod check` calls verified and that break their contract when they run.

    python tests/fuzz/fuzz.py --seed 1 --minutes 10
    python tests/fuzz/fuzz.py --seed 1 --count 500 --quod path/to/another/quod.exe --kinds knot,host
    python tests/fuzz/fuzz.py --seed 1 --only 1234          one program again, by its number
    python tests/fuzz/fuzz.py --judge file.quod             what the interpreter and quod say of a file

A program is made from the seed and its number (gen.py), then run by an interpreter that is not that of Quod (interp.py) on
inputs that its `requires` accept. Most programs are made false on purpose: one that quod still verifies is a false proof. Some
where nothing false was seen are sent too: when they are verified, they are run on more inputs, their contract is searched for a
second result, and the code generated in Python, then in C# and Rust for a sample, must give the results of the interpreter.

Needs quod (--quod or $QUOD, z3 next to it or $QUOD_Z3) and Python's standard library; dotnet and cargo for --languages all.
The exit code is 1 when something was found. See README.md for what is not covered.
"""
import argparse
import collections
import glob
import hashlib
import json
import os
import random
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
import gen        # noqa: E402
import interp     # noqa: E402
import lang       # noqa: E402
import languages  # noqa: E402
import reduce     # noqa: E402

LOW = {"creationflags": subprocess.BELOW_NORMAL_PRIORITY_CLASS} if os.name == "nt" else {"preexec_fn": lambda: os.nice(10)}
SHARE = {"ring": 25, "knot": 15, "host": 8, "context": 22, "theory": 12, "mutant": 18}


def quod(a, args, wall):
    """Runs quod, and stops it with its z3 when it takes too long."""
    p = subprocess.Popen([a.quod] + args, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, **LOW)
    try:
        return p.communicate(timeout=wall)[0].decode("utf-8", "replace")
    except subprocess.TimeoutExpired:
        if os.name == "nt":
            subprocess.run(["taskkill", "/F", "/T", "/PID", str(p.pid)], capture_output=True)
        else:
            p.kill()
        p.communicate()
        return "TOO LONG"


def verdict(out):
    """verified, empty (nothing is promised), ran (an execution broke it), solver (not proved), static, long."""
    if out == "TOO LONG":
        return "long"
    lines = [l for l in out.strip().split("\n") if l]
    if any(l.startswith("verified:") for l in lines):
        return "verified"
    if "nothing is promised" in out:
        return "empty"
    if any(l.startswith("rejected:") for l in lines):
        return "ran" if "counterexample:" in out else "solver"
    return "static"


def check(a, text, name, timeout=None):
    path = os.path.join(a.work, name + ".quod")
    with open(path, "wb") as f:
        f.write(text.encode())
    out = quod(a, ["check", path, "--timeout", str(timeout or a.timeout), "--budget", str(a.budget)], a.budget * 2 + 15)
    return verdict(out), out


def seeds(a):
    """Small programs of the repository that quod verifies and the interpreter can run: what the mutants are made from."""
    files = sorted(glob.glob(os.path.join(ROOT, "examples", "**", "*.quod"), recursive=True)
                   + glob.glob(os.path.join(ROOT, "tests", "**", "*.quod"), recursive=True))
    # the verdicts are kept: proving all of them again at each start would take a minute or two
    cache = os.path.join(HERE, "out", "seeds.json")
    known, out, todo = {}, [], []
    if os.path.isfile(cache):
        with open(cache, encoding="utf-8") as f:
            known = json.load(f)
    for p in files:
        rel = os.path.relpath(p, ROOT).replace("\\", "/")
        if "/attacks/" in rel or "/fuzz/" in rel or os.path.getsize(p) > 6000:
            continue
        with open(p, encoding="utf-8") as f:
            text = f.read()
        key = hashlib.sha256((a.version + text).encode()).hexdigest()[:20]
        try:
            shown = lang.show(lang.parse(text))
        except lang.Bad:
            continue
        out.append((rel, shown, key))
        if key not in known:
            todo.append(out[-1])

    def prove(s):
        try:
            broken, n, notes = interp.explore(lang.parse(s[1]), random.Random(0), 20, fuel=20000)
        except (interp.Unknown, OSError, RecursionError, KeyError):
            return ["not run", 0]
        if broken or not n or any("Error" in x for x in notes):
            return ["not run", 0]
        t = time.time()
        return [check(a, s[1], "seed_" + s[2], 2)[0], round(time.time() - t, 1)]
    if todo:
        with ThreadPoolExecutor(a.workers) as ex:
            known.update(zip([s[2] for s in todo], ex.map(prove, todo)))
        os.makedirs(os.path.dirname(cache), exist_ok=True)
        with open(cache, "w", encoding="utf-8") as f:
            json.dump(known, f)
    return [s[:2] for s in out if known[s[2]][0] == "verified" and known[s[2]][1] <= 4]


class Case:
    """One generated program, and what the interpreter says of it."""
    def __init__(self, a, number):
        self.number, self.broken, self.open, self.kept, self.skip, self.what = number, [], [], [], None, ""
        r = random.Random(f"{a.seed}-{number}")
        kinds = a.kinds
        self.kind = r.choices(kinds, [SHARE[k] for k in kinds])[0]
        try:
            if self.kind == "mutant":
                self.text, _, self.what = gen.mutant(r, a.seeds)
            else:
                self.text = gen.MAKERS[self.kind](r)
            self.prog = lang.parse(self.text)
            runs = {"context": 120, "theory": 120}.get(self.kind, 70)
            self.broken, self.runs, self.notes = interp.explore(self.prog, r, runs, keep=self.kept, fuel=30000)
            if self.broken and r.random() < 0.9:
                # what small inputs already show, quod finds by running: the solver would not be asked
                easy, n, _ = interp.explore(self.prog, r, 40, easy=True, fuel=20000)
                self.runs += n
                if easy:
                    self.skip = "easy"
            if not self.broken:
                self.open = interp.other_results(self.prog, self.kept, r)
                if not self.open and r.random() > a.plain:
                    self.skip = "nothing"
        except (lang.Bad, interp.Unknown, RecursionError, KeyError, AttributeError, TypeError, ValueError, IndexError) as x:
            self.skip, self.prog = "failed", None
            self.error = type(x).__name__ + " " + str(x)[:80]


def family(c):
    """What a finding looks like, to tell them apart before they are read."""
    if not c.broken:
        return "open contract"
    t = c.text
    marks = [w for w, s in [("law", "law "), ("interface", "interface "), ("lemma", "lemma "), ("property", "property "), ("generic", "<T>"),
                            ("match", "match "), ("while", "while "), ("clock", "import clock"), ("rand", "import rand"), ("files", "import files"),
                            ("console", "import console")] if s in t]
    return c.kind + ": " + c.broken[0][2].kind + (" [" + " ".join(marks) + "]" if marks else "")


def still(a, c, name):
    """A test for the reduction: quod verifies the program, and it is still false."""
    def holds(p):
        try:
            if c.broken:
                if not any(interp.explore(p, random.Random(s), 80, fuel=20000)[0] for s in range(2)):
                    return False
            else:
                kept = []
                if interp.explore(p, random.Random(1), 60, keep=kept, fuel=20000)[0] or not interp.other_results(p, kept, random.Random(1)):
                    return False
        except (interp.Unknown, KeyError, AttributeError, TypeError, ValueError, IndexError, RecursionError):
            return False
        return check(a, lang.show(p), name)[0] == "verified"
    return holds


def describe(c):
    if c.broken:
        f, args, v = c.broken[0]
        return f"{f}({', '.join(map(interp.show, args))}): {v}"
    f, args, res, other = c.open[0]
    return f"{f}({', '.join(map(interp.show, args))}) gives {interp.show(res)}, and the contract accepts {interp.show(other)} too"


def undecided(out, name):
    """quod warns that it does not know whether the contract of this function determines the result: not a false proof."""
    return any(f"in {name}:" in l and "not decided" in l for l in out.split("\n"))


def judge(a):
    with open(a.judge, encoding="utf-8") as f:
        prog = lang.parse(f.read())
    for s in range(5):
        kept = []
        broken, n, notes = interp.explore(prog, random.Random(s), 200, keep=kept)
        if broken or s == 4:
            break
    other = [] if broken else interp.other_results(prog, kept, random.Random(0))
    print("interpreter:", f"{broken[0][0]}({', '.join(map(interp.show, broken[0][1]))}): {broken[0][2]}" if broken else
          f"nothing false in {n} runs" + (", but a second result: " + str(other[0]) if other else ""), *sorted(notes))
    v, out = check(a, lang.show(prog), "judged")
    print("quod:", v, "|", out.strip().split("\n")[-1][:200])
    return 1 if v == "verified" and (broken or other) else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    exe = ".exe" if os.name == "nt" else ""
    ap.add_argument("--quod", default=os.environ.get("QUOD", os.path.join(ROOT, "selfhost", "rust", "target", "release", "quod" + exe)))
    ap.add_argument("--seed", default="1")
    ap.add_argument("--count", type=int, default=0, help="stop after this number of programs (0: no limit)")
    ap.add_argument("--minutes", type=float, default=0, help="stop after this time (0: no limit)")
    ap.add_argument("--first", type=int, default=0, help="the number of the first program, to go on with a seed")
    ap.add_argument("--only", type=int, help="one program of the seed: print it, and what is said of it")
    ap.add_argument("--judge", help="a file instead of generated programs")
    ap.add_argument("--kinds", default=",".join(SHARE))
    ap.add_argument("--workers", type=int, default=2, help="checks at the same time; each is a quod and a z3")
    ap.add_argument("--timeout", type=int, default=1, help="seconds given to z3 for one obligation")
    ap.add_argument("--budget", type=int, default=8, help="seconds given to quod for one program")
    ap.add_argument("--plain", type=float, default=0.15, help="share of the programs where nothing false was seen that are checked")
    ap.add_argument("--languages", default="python", choices=["none", "python", "all"], help="generated code compared with the interpreter")
    ap.add_argument("--batch", type=int, default=40, help="programs in one build of C# and of Rust (--languages all)")
    ap.add_argument("--reduce", type=int, default=3, help="findings of each family to reduce")
    ap.add_argument("--out", default=os.path.join(HERE, "out"), help="folder of the findings and of the report (not in git)")
    a = ap.parse_args()
    a.quod = os.path.abspath(a.quod)
    if not os.path.isfile(a.quod):
        raise SystemExit("no quod at " + a.quod + " (--quod, or QUOD)")
    a.out = os.path.abspath(a.out)
    a.work = os.path.join(a.out, "work")
    a.kinds = a.kinds.split(",")
    os.makedirs(a.work, exist_ok=True)
    threading.stack_size(200 * 1024 * 1024)
    box = {}
    t = threading.Thread(target=lambda: box.update(code=judge(a) if a.judge else run(a)))
    t.start()
    t.join()
    sys.exit(box.get("code", 2))


def run(a):
    version = quod(a, ["--version"], 30).split("\n")[0].strip()
    a.version = version
    a.seeds = seeds(a) if "mutant" in a.kinds else []
    if a.only is not None:
        c = Case(a, a.only)
        print(c.text)
        print("//", c.kind, c.what, "|", describe(c) if c.broken or c.open else "nothing false seen", "|", c.skip or "sent to quod")
        v, out = check(a, c.text, "only")
        print("//", v, "|", out.strip()[-600:])
        return 1 if v == "verified" and (c.broken or c.open) else 0
    start = time.time()
    log = open(os.path.join(a.out, "progress.txt"), "a", encoding="utf-8")

    def say(s):
        print(s, flush=True)
        log.write(s + "\n")
        log.flush()
    say(f"== {time.strftime('%Y-%m-%d %H:%M')} {version}, seed {a.seed} from {a.first}, {len(a.seeds)} programs to change, {a.workers} workers")
    n = collections.Counter()
    by = collections.defaultdict(collections.Counter)
    fams, found, sample = collections.Counter(), [], []
    errors = collections.Counter()

    def finish(c, v, out):
        n["checked"] += 1
        n[v] += 1
        by[c.kind][v] += 1
        false = c.broken or c.open
        if false:
            by[c.kind]["false"] += 1
            by[c.kind]["false, left to the solver"] += v in ("solver", "long")
        if v == "static":
            e = next((l for l in out.split("\n") if "error:" in l), "?").split("error:")[-1].strip()
            errors[" ".join(w for w in e.split() if "'" not in w)[:70]] += 1
        if v != "verified":
            return
        if not false:
            n["accepted, nothing false seen at first"] += 1
            kept = []
            more, runs, _ = interp.explore(c.prog, random.Random(f"{a.seed}-{c.number}-more"), 300, keep=kept, fuel=30000)
            n["runs"] += runs
            if more:
                c.broken = more
            elif others := interp.other_results(c.prog, kept, random.Random(c.number), 300):
                c.open = others
            elif a.languages != "none":
                d = languages.Sample(c.number, c.prog, kept, random.Random(c.number))
                if d.cases:
                    n["accepted programs run in Python"] += 1
                    n["calls compared in Python"] += len(d.cases)
                    bad = languages.python(a, quod, d)
                    bad = bad or languages.evaluator(a, quod, d)
                    n["calls compared with the evaluator of quod"] += d.evaluated
                    if bad:
                        report(c, "languages: " + bad.split("\n")[0][:60], bad)
                    elif a.languages == "all":
                        sample.append(d)
        if c.broken or c.open and not undecided(out, c.open[0][0]):
            report(c, family(c), describe(c))
        elif c.open:
            n["open contracts accepted with a warning"] += 1
            with open(os.path.join(a.out, f"warned-{a.seed}-{c.number}.quod"), "wb") as f:
                f.write((f"// open contract, accepted with a warning\n// {describe(c)}\n" + c.text).encode())
            say(f"warned {a.seed}-{c.number} open contract, quod says that it did not decide | {describe(c)[:160]}")

    def report(c, fam, text):
        fams[fam] += 1
        found.append(c.number)
        name = f"{a.seed}-{c.number}"
        src = c.text
        small = ""
        if fams[fam] <= a.reduce and not fam.startswith("languages"):
            p, tried = reduce.reduce(c.prog, still(a, c, "reduce"), 60)
            small = lang.show(p)
        head = f"// {version}, seed {a.seed}, program {c.number} ({c.kind} {c.what})\n// {fam}\n" + "".join("// " + l + "\n" for l in text.split("\n"))
        with open(os.path.join(a.out, "found-" + name + ".quod"), "wb") as f:
            f.write((head + src).encode())
        if small:
            with open(os.path.join(a.out, "found-" + name + "-small.quod"), "wb") as f:
                f.write((head + small).encode())
        say(f"FOUND {name} {fam} | {text.splitlines()[0][:160]}")

    def batch():
        if not sample:
            return
        ds, sample[:] = list(sample), []
        for lang_name, f in (("C#", languages.csharp), ("Rust", languages.rust)):
            bad = f(a, quod, ds)
            n["accepted programs run in " + lang_name] += len(ds)
            n["calls compared in " + lang_name] += sum(len(d.cases) for d in ds)
            for d, why in bad:
                fams["languages: " + lang_name] += 1
                found.append(d.number)
                with open(os.path.join(a.out, f"found-{a.seed}-{d.number}-{lang_name.replace('#', 's')}.quod"), "wb") as g:
                    g.write(("".join("// " + l + "\n" for l in why.split("\n")) + d.text).encode())
                say(f"FOUND {a.seed}-{d.number} {lang_name} | {why.splitlines()[0][:200]}")

    def summary(final=False):
        m = (time.time() - start) / 60
        say(f"-- {m:.1f} min: {n['made']} made, {n['run']} run by the interpreter ({n['runs']} calls), {n['known false']} known false, {n['easy']} too easy, "
            f"{n['checked']} checked, {n['verified']} verified, {len(found)} found")
        if final:
            for k in sorted(by):
                say(f"   {k}: " + ", ".join(f"{v} {w}" for w, v in by[k].most_common()))
            say("   " + ", ".join(f"{k}: {v}" for k, v in sorted(n.items())))
            if errors:
                say("   refused before any proof: " + "; ".join(f"{v} x {k}" for k, v in errors.most_common(6)))
            for f, v in fams.most_common():
                say(f"   found {v} x {f}")

    number, last = a.first, time.time()
    with ThreadPoolExecutor(a.workers) as ex:
        waiting = []
        while True:
            over = a.count and number >= a.first + a.count or a.minutes and time.time() - start > a.minutes * 60
            while waiting and (over or len(waiting) >= a.workers * 3 or waiting[0][1].done()):
                c, f = waiting.pop(0)
                finish(c, *f.result())
            if over and not waiting:
                break
            if over:
                continue
            c = Case(a, number)
            number += 1
            n["made"] += 1
            if c.skip == "failed":
                n["not understood by the interpreter"] += 1
                errors["interpreter: " + c.error] += 1
                continue
            n["run"] += 1
            n["runs"] += c.runs
            n["known false"] += bool(c.broken)
            n["known open"] += bool(c.open)
            if c.skip:
                n[c.skip] += 1
                continue
            waiting.append((c, ex.submit(check, a, c.text, f"p{number % 50}")))
            if len(sample) >= a.batch:
                batch()
            if time.time() - last > 300:
                last = time.time()
                summary()
    batch()
    summary(True)
    say(f"   next program of this seed: --first {number}")
    return 1 if found else 0


if __name__ == "__main__":
    main()
