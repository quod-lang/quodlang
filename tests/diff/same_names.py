"""What a comparison must not miss: QUOD=path/to/quod python tests/diff/same_names.py

Three answers of 1.12.0 that were wrong (review of 2026-12-30): a function of the language written again by the new
version, a function without an ensures whose own text is the same but not what it calls, and a contract removed.
"""
import os
import subprocess
import sys
import tempfile

QUOD = os.path.abspath(os.environ["QUOD"])

SIZE = "fn size(a: set<int>, b: set<int>) -> int\n  ensures result == len(union(a, b))\n{ len(union(a, b)) }\n"
PRICE = "fn price(n: nat) -> int { n + rate(n) }\n"
STEPS = "fn price(n: nat) -> int\n%s{\n  let a = n + %d;\n  return a;\n}\n\nfn other(n: nat) -> int\n  ensures result == n\n{ n }\n"

CASES = [
    ("a function of the language written again", SIZE, SIZE + "\nfn union(a: set<int>, b: set<int>) -> set<int>\n  ensures result == a\n{ a }\n", None, "'union'"),
    ("what a function without an ensures calls", "fn rate(n: nat) -> int { n / 10 }\n" + PRICE, "fn rate(n: nat) -> int { n / 20 }\n" + PRICE, "price", "price: the result changes"),
    ("a contract removed", STEPS % ("  ensures result == n + 1\n", 1), STEPS % ("", 2), None, "its contract was removed"),
]

failed = 0
for title, old, new, name, expected in CASES:
    with tempfile.TemporaryDirectory() as d:
        paths = [os.path.join(d, v, "rules.quod") for v in ("old", "new")]
        for path, text in zip(paths, (old, new)):
            os.mkdir(os.path.dirname(path))
            with open(path, "w", encoding="utf-8", newline="\n") as f:
                f.write(text)
        r = subprocess.run([QUOD, "diff"] + paths + (["--function", name] if name else []), capture_output=True, text=True, encoding="utf-8")
    ok = r.returncode != 0 and expected in r.stdout + r.stderr
    failed += not ok
    print(("ok   " if ok else "WRONG") + " " + title + ("" if ok else "\n" + r.stdout + r.stderr))
sys.exit(1 if failed else 0)
