"""Prove the compiler written in Quod, one function at a time.

    python tools/prove.py                       every function of every module of selfhost/
    python tools/prove.py parser.quod           the functions of one module (several may be named)
    python tools/prove.py parser.quod:promises  one function

Each function is proved by its own `quod check selfhost/MODULE --function NAME --reverify` (the proof cache is
not trusted), several at a time (W, default the number of processors). QUOD names the quod that proves (default
selfhost/rust/target/release/quod), QUOD_Z3 the z3 it uses. A function that is not proved is printed as soon as it
is known; the exit code is 1 if any is not proved. This is the full proof that comes before each release; the
`prove` workflow runs it every week and publishes its log.
"""
import concurrent.futures, os, re, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXE = ".exe" if os.name == "nt" else ""
QUOD = os.path.abspath(os.environ.get("QUOD", os.path.join(ROOT, "selfhost", "rust", "target", "release", "quod" + EXE)))
LIMIT = 400  # seconds for one function, beyond the solver's own limits


def functions(module):
    text = open(os.path.join(ROOT, "selfhost", module), encoding="utf-8").read()
    return [(module, name) for name in re.findall(r"^fn (\w+)", text, re.M)]


def prove(work):
    module, name = work
    start = time.time()
    try:
        r = subprocess.run([QUOD, "check", "selfhost/" + module, "--function", name, "--reverify"],
                           cwd=ROOT, capture_output=True, timeout=LIMIT)
        errors = [l for l in (r.stdout + r.stderr).decode("utf-8", "replace").split("\n") if "error:" in l][:2]
        return work, r.returncode == 0, time.time() - start, errors
    except subprocess.TimeoutExpired:
        return work, False, LIMIT, ["more than %d s" % LIMIT]


def main():
    named = sys.argv[1:] or sorted(f for f in os.listdir(os.path.join(ROOT, "selfhost")) if f.endswith(".quod"))
    work = [tuple(a.split(":", 1)) for a in named if ":" in a] + sum([functions(a) for a in named if ":" not in a], [])
    workers = int(os.environ.get("W", str(os.cpu_count() or 4)))
    left = {}
    for m, _ in work:
        left[m] = left.get(m, 0) + 1
    failed = {m: 0 for m in left}
    start, done, slow = time.time(), 0, []
    with concurrent.futures.ThreadPoolExecutor(workers) as pool:
        for (module, name), ok, seconds, errors in pool.map(prove, work):
            done += 1
            left[module] -= 1
            if seconds > 60:
                slow.append((round(seconds), module + ":" + name))
            if not ok:
                failed[module] += 1
                print("NOT PROVED %s:%s %s" % (module, name, " | ".join(e[:300] for e in errors)), flush=True)
            if left[module] == 0:
                print("%s: %d not proved (%d of %d functions, %d s)" % (module, failed[module], done, len(work), time.time() - start), flush=True)
    for seconds, where in sorted(slow, reverse=True)[:10]:
        print("slow: %s %d s" % (where, seconds))
    total = sum(failed.values())
    print("%d functions, %d not proved, %d s" % (len(work), total, time.time() - start))
    return 1 if total else 0


if __name__ == "__main__":
    sys.exit(main())
