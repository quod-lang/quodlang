"""Names that a target language cannot hold: QUOD=path/to/quod python tests/runtime/names.py

`quod build` refuses them with the reason, instead of writing a file that does not compile (review of 2026-12-30).
"""
import os
import subprocess
import sys
import tempfile

QUOD = os.path.abspath(os.environ["QUOD"])
LIB = "fn one() -> int { 1 }\n"
CASES = [
    ("python", "app", "enum Token { Token(int), End }\nfn f() -> int { 1 }\n", None),
    ("csharp", "app", "enum Token { Token(int), End }\nfn f() -> int { 1 }\n", None),
    ("csharp", "app", "enum E { Match(int), End }\nfn f() -> int { 1 }\n", None),
    ("csharp", "app", "struct P { first_name: int, firstName: int }\nfn f(p: P) -> int { p.first_name }\n", None),
    ("python", "app", "import types\nfn f() -> int { types.one() }\n", "types"),
    ("python", "app", "import global\nfn f() -> int { global.one() }\n", "global"),
]

failed = 0
for target, name, text, module in CASES:
    with tempfile.TemporaryDirectory() as d:
        for n, t in [(name, text)] + ([(module, LIB)] if module else []):
            with open(os.path.join(d, n + ".quod"), "w", encoding="utf-8", newline="\n") as f:
                f.write(t)
        r = subprocess.run([QUOD, "build", name + ".quod", "--target", target, "--skip-proofs", "-o", "out"], cwd=d, capture_output=True, text=True, encoding="utf-8")
    ok = r.returncode != 0 and "not built:" in r.stdout + r.stderr
    failed += not ok
    print("ok   " if ok else "WRONG", target, text.split("\n")[0], "" if ok else r.stdout + r.stderr)
sys.exit(1 if failed else 0)
