"""Does the native quod still say the same of the programs of the repository?

    python tools/compare.py            the native against the recorded answers
    python tools/compare.py --fsharp   ... and against the F# compiler, run now
    python tools/compare.py --record   record the answers of the native, once they are judged right

tests/examples holds the programs whose `quod examples` is compared too (the native only: F# has no such command),
and tests/diff the pairs of programs given to `quod diff`.
The programs run several at a time; QUOD_Z3 names z3. The answers are in tools/answers.json.
"""
import concurrent.futures, glob, json, os, random, re, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ANSWERS = os.path.join(ROOT, "tools", "answers.json")
NATIVE = [os.path.join(ROOT, "selfhost", "rust", "target", "release", "quod")]
FSHARP = ["dotnet", os.path.join(ROOT, "src", "Quod", "bin", "Release", "net10.0", "quod.dll")]


def programs():
    tracked = subprocess.run(["git", "ls-files", "bench/*.quod", "stdlib/*.quod"], cwd=ROOT, capture_output=True, text=True).stdout.split()
    random.Random(4).shuffle(tracked)
    examples = [os.path.relpath(f, ROOT).replace("\\", "/") for f in glob.glob(os.path.join(ROOT, "examples", "**", "*.quod"), recursive=True)]
    # minutes of proof: its own test.py and bugs.py look after it
    examples = [f for f in examples if not f.startswith(("examples/tetris/", "examples/quote/"))]
    # three programs of one or two minutes each: with the F# compiler or to record only
    everything = "--fsharp" in sys.argv or "--record" in sys.argv
    tests = sorted("tests/interfaces/" + f for f in os.listdir(os.path.join(ROOT, "tests", "interfaces")) if f.endswith(".quod"))
    # python tools/compare.py tests/interfaces: these programs only
    if "tests/interfaces" in sys.argv:
        return tests
    if "tests/examples" in sys.argv:
        return shown()
    # contracts that contradict themselves, and mistakes that must not be called so: not in the F# compiler
    contracts = sorted("tests/contracts/" + f for f in os.listdir(os.path.join(ROOT, "tests", "contracts")) if f.endswith(".quod"))
    if "tests/contracts" in sys.argv:
        return contracts
    tests += [] if "--fsharp" in sys.argv else contracts + shown()
    return tests + sorted(f for f in examples if ".quod-cache" not in f) + [f for f in tracked[:44] if everything or "/rotate__quod-mcp" not in f]


def shown():
    pairs = [("old", "ship"), ("old", "cap"), ("old", "slip"), ("old", "rewrite"), ("kinds", "kinds_new"), ("edge", "edge_new")]
    return (["examples tests/examples/" + f for f in sorted(os.listdir(os.path.join(ROOT, "tests", "examples"))) if f.endswith(".quod")]
            + ["diff tests/diff/%s.quod tests/diff/%s.quod" % p for p in pairs])


def answer(exe, f):
    start = time.time()
    command = f.split(" ") if f.startswith(("examples ", "diff ")) else ["check", f]
    try:
        r = subprocess.run(exe + command + ["--reverify", "--budget", "120"], cwd=ROOT, capture_output=True, timeout=400)
        text = (r.stdout + r.stderr).decode("utf-8", "replace").replace("\r", "").replace("\\", "/")
        said = [r.returncode, text]
    except subprocess.TimeoutExpired:
        said = ["too long", ""]
    return said, time.time() - start


def shape(text):
    """The text without the values of a witness: z3 may choose other ones on another system."""
    return re.sub(r"^( *witness: ).*$", r"\1...", text, flags=re.M)


def main():
    fs, start = programs(), time.time()
    with concurrent.futures.ThreadPoolExecutor(max(1, (os.cpu_count() or 2) // 3)) as pool:
        native = list(pool.map(lambda f: answer(NATIVE, f), fs))
        others = {"F#": [a for a, _ in pool.map(lambda f: answer(FSHARP, f), fs)]} if "--fsharp" in sys.argv else {}
    if "--record" in sys.argv:
        with open(ANSWERS, encoding="utf-8") as known:
            before = json.load(known)
        with open(ANSWERS, "w", encoding="utf-8", newline="\n") as out:
            json.dump(before | {f: a for f, (a, _) in zip(fs, native)}, out, indent=1, sort_keys=True)
            out.write("\n")
    else:
        with open(ANSWERS, encoding="utf-8") as known:
            recorded = json.load(known)
        others["recorded"] = [recorded.get(f) for f in fs]
    different = 0
    for name, said in others.items():
        for f, (a, _), b in zip(fs, native, said):
            if b is None or a[0] != b[0] or shape(a[1]) != shape(b[1]):
                different += 1
                print("DIFF", f, "native", a[0], name, b and b[0])
                lines = [(x, y) for x, y in zip(a[1].split("\n"), (b or ["", ""])[1].split("\n")) if x != y][:2]
                for x, y in lines:
                    print("   native", ascii(x[:300]), "\n  ", name, ascii(y[:300]))
    slow = sorted(((t, f) for f, (_, t) in zip(fs, native)), reverse=True)[:4]
    print(len(fs), "programs,", different, "different,", round(time.time() - start), "s; slowest:", ", ".join(f"{f} {t:.0f} s" for t, f in slow))
    return 1 if different else 0


if __name__ == "__main__":
    sys.exit(main())
