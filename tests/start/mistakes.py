"""The mistakes that people and agents bring from other languages: does quod say what to write instead?

    python tests/start/mistakes.py [path to quod]

Each one is a program that is refused, with a part of the message that must be there. The messages are in
selfhost/lexer.quod (habit), parser.quod (hint, compared, in_place) and typecheck.quod (..._elsewhere).
"""
import concurrent.futures
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
EXE = "quod.exe" if os.name == "nt" else "quod"
QUOD = str(Path(sys.argv[1] if len(sys.argv) > 1 else ROOT / "selfhost/rust/target/release" / EXE).resolve())


def body(text):
    return ("enum C { A, B }\nstruct S { a: int }\nfn f(x: int, xs: seq<int>, c: C, s: S) -> int\n  ensures result == x\n{\n  " + text + "\n}\n")


def ensures(text):
    return "fn f(x: int) -> int\n  " + text + "\n{\n  x\n}\n"


def typed(name):
    return "fn f(x: " + name + ") -> int\n  ensures result == 0\n{\n  0\n}\n"


# what is written, and what the message must say
MISTAKES = [
    (ensures("ensures result == x * 0.9"), "Quod has no decimals: count in the smallest unit (cents, not euros)"),
    (ensures("ensures result == 0.05 * x"), "'x * 90 / 100' for 90 percent"),
    (typed("float"), "Quod has no decimals. Use 'int'"),
    (typed("Decimal"), "Quod has no decimals. Use 'int'"),
    (typed("str"), "did you mean 'string'?"),
    (typed("boolean"), "did you mean 'bool'?"),
    (typed("usize"), "did you mean 'nat'?"),
    (typed("List<int>"), "did you mean 'seq<T>'?"),
    (typed("dict"), "did you mean 'map<K, V>'?"),
    (body("let mut y = x; y += 1; return y;"), "Quod has no '+=': write 'y = y + ...;'"),
    (body("let mut y = x; y *= 2; return y;"), "write 'y = y * ...;'"),
    (body("let mut y = x; y++; return y;"), "Quod has no '++': write 'y = y + ...;'"),
    (ensures("ensures result = x"), "'==' compares"),
    (body("if x = 3 { x } else { x }"), "'==' compares"),
    (body("if x = 3 { return x; } return x;"), "'==' compares"),
    (ensures("ensures result == (x > 3 ? 1 : 0)"), "write 'if c { a } else { b }'"),
    ("# my rule\n" + ensures("ensures result == x"), "a comment starts with '//'"),
    (ensures("ensure result == x"), "with an s"),
    (ensures("require x > 0"), "with an s"),
    ("def f(x: int) -> int\n", "every function is declared with 'fn'"),
    ("pub " + ensures("ensures result == x"), "every function is declared with 'fn'"),
    (body("match c { C.A => x, C.B => x }"), "'A', not 'C.A'"),
    (body("if c == C.A { x } else { x }"), "'C' is a type. A case is written without it"),
    (body("if x > 3 { x } elif x > 2 { x } else { x }"), "write 'else if'"),
    (body("if x > 3 { return x; } elif x > 2 { return x; } return x;"), "write 'else if'"),
    (body("xs.length"), "its length is written 'len(...)'"),
    (body("xs.len()"), "Its length is 'len(xs)'"),
    (body("xs[0] = 3; return x;"), "'xs = xs[..i] + [v] + xs[i + 1..];'"),
    (body("s.a = 3; return x;"), "'p = p with { x: v };'"),
    (body("if x > 3 && True { x } else { x }"), "did you mean 'true'?"),
    (body("let y = null; x"), "Quod has no null"),
    (body("max(x, x)"), "write 'if a >= b { a } else { b }'"),
    (body("abs(x)"), "write 'if x >= 0 { x } else { -x }'"),
    (body("if x > 3 and x < 5 { x } else { x }"), "use '&&'"),
    (body("if (x > 3) return 0; return x;"), "always between braces: 'if c { return 0; }'"),
    (body("if x > 3 { return x; } else return 0;"), "always between braces"),
    (body("let mut y = x; while (y > 0) y = y - 1; return y;"), "always between braces"),
    ("fn f(x: int) -> int = x + 1\n", "the body of a function is between braces, with no '=' before it"),
    ("fn f(x: int) -> int => x + 1\n", "with no '=>' before it"),
    (ensures("ensures result == 4,90"), "Quod has no decimals: count in the smallest unit (cents, not euros)"),
    (ensures("ensures result == x * 15%"), "For 15 percent of x, write 'x * 15 / 100'"),
    (body("return 15% * x;"), "For 15 percent of x, write 'x * 15 / 100'"),
]

# accepted, with a warning: the comment hides a part of the formula, in the rule and in the code
DIVISION = "A whole division is written '/'"
WARNED = [
    "fn tenth(x: int) -> int\n  ensures result == x // 10\n{\n  x // 10\n}\n",
    "fn left(x: int) -> int\n  ensures result == (x) // 100 * 90\n{\n  x\n}\n",
    "fn left(x: int) -> int\n  ensures result == x\n{\n  return x; }  // 100\nfn right(x: int) -> int { x //10\n}\n",
]
# comments, and no warning
SILENT = [
    "// 10\nfn f(x: int) -> int\n  ensures result == x + 5000 // 50.00\n{\n  x + // 10\n  5000 // 10 euros\n}\n",
    "fn f(x: int) -> string\n  ensures result == \"a // 10\"\n{\n  \"a // 10\" // 1st\n}\n",
]

# what looks like a mistake and is not
FINE = [
    "fn f(t: ((int, int), int)) -> int\n  ensures result == t.0.1 - -t.1\n{\n  t.0.1 - -t.1\n}\n",
    "fn f(x: int) -> int\n  ensures result == x\n{\n  let mut elif = x; elif = elif + 0;\n  return elif;\n}\n",
    "fn len2(count: int) -> int\n  ensures result == count - -1\n{\n  let ensure = count;\n  ensure - -1\n}\n",
]


def said(folder, k, text):
    file = Path(folder) / ("p%d.quod" % k)
    file.write_text(text, encoding="utf-8")
    r = subprocess.run([QUOD, "check", str(file)], capture_output=True, text=True, encoding="utf-8", timeout=120)
    return r.returncode, r.stdout + r.stderr


with tempfile.TemporaryDirectory() as folder, concurrent.futures.ThreadPoolExecutor(4) as pool:
    programs = [t for t, _ in MISTAKES] + FINE + SILENT + WARNED
    answers = list(pool.map(lambda x: said(folder, *x), enumerate(programs)))
wrong = 0
for k, (code, out) in enumerate(answers):
    ok = code == 1 and MISTAKES[k][1] in out if k < len(MISTAKES) else code == 0 and (DIVISION in out) == (programs[k] in WARNED)
    if not ok:
        wrong += 1
        print("WRONG\n" + programs[k] + "\n" + out + "\nexpected: " + (MISTAKES[k][1] if k < len(MISTAKES) else "verified") + "\n")
print(len(MISTAKES), "mistakes,", len(WARNED), "warnings and", len(FINE + SILENT), "programs that are right,", wrong, "wrong answer(s)")
sys.exit(1 if wrong else 0)
