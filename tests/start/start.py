"""Plays what `quod start` tells a newcomer to do, and the first mistakes on the command line.

    python tests/start/start.py [path to quod]
"""
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
EXE = "quod.exe" if os.name == "nt" else "quod"
QUOD = str(Path(sys.argv[1] if len(sys.argv) > 1 else ROOT / "selfhost/rust/target/release" / EXE).resolve())
failures = []


def quod(folder, *args):
    r = subprocess.run([QUOD, *args], cwd=folder, capture_output=True, text=True, encoding="utf-8", timeout=120)
    return r.returncode, r.stdout.replace("\r\n", "\n"), r.stderr.replace("\r\n", "\n")


def expect(what, ok, seen=""):
    print(("ok      " if ok else "FAILED  ") + what)
    if not ok:
        failures.append(what)
        print(seen)


def change(file, line, old, new):
    """Edits the line that the text names, and only that one."""
    lines = file.read_text(encoding="utf-8").split("\n")
    assert lines[line - 1].count(old) == 1, (file, line, lines[line - 1])
    lines[line - 1] = lines[line - 1].replace(old, new)
    file.write_text("\n".join(lines), encoding="utf-8", newline="\n")


with tempfile.TemporaryDirectory() as t:
    here = Path(t)
    code, out, err = quod(here, "start")
    folder = here / "quod-start"
    expect("start writes two programs", code == 0 and sorted(p.name for p in folder.iterdir()) == ["before.quod", "price.quod"], out + err)
    said = re.findall(r"^     (.+)$", out, re.M)
    expect("start gives the commands", [c.split(" -c ")[0] for c in said[:4]] == ["cd quod-start", "quod check price.quod", "quod diff before.quod price.quod", "quod build price.quod"], out)

    program = folder / "price.quod"
    written = program.read_text(encoding="utf-8")
    code, out2, err = quod(here, "start")
    expect("start writes nothing over files", code == 2 and "already has files" in err and program.read_text(encoding="utf-8") == written, err)

    code, _, err = quod(folder, "check", "price.quod")
    expect("the mistake is found", code == 1 and "client = Standard, amount = 50\n" in err, err)
    change(program, int(re.search(r"Line (\d+) says > 50", out).group(1)), "> 50", ">= 50")
    code, seen, err = quod(folder, "check", "price.quod")
    expect("corrected, it is verified", code == 0 and seen.startswith("verified: "), seen + err)
    expect("and it is the program to compare with", program.read_bytes() == (folder / "before.quod").read_bytes())

    change(program, int(re.search(r"\(line (\d+)\)", out).group(1)), "Partner => 10", "Partner => 15")
    code, seen, err = quod(folder, "diff", "before.quod", "price.quod")
    expect("the diff shows who pays more", code == 1 and re.search(r"amount = 55\n\s+result  50  ->  53\n", seen) is not None, seen + err)
    code, seen, err = quod(folder, "build", "price.quod")
    python = re.search(r'python3? -c "(.+)"', out).group(1)
    r = subprocess.run([sys.executable, "-c", python], cwd=folder, capture_output=True, text=True)
    expect("Python uses it", code == 0 and r.stdout.strip() == "53", err + r.stdout + r.stderr)

    (here / "fee.quod").write_text("fn fee(amount: int) -> int {\n  if amount >= 50 { 0 } else { 6 }\n}\n", encoding="utf-8")
    code, seen, err = quod(here, "check", "fee.quod")
    expect("without a contract, nothing is promised", code == 0 and seen.startswith("nothing is promised: ") and "verified" not in seen, seen + err)
    (here / "at.quod").write_text("fn at(x: int, y: int) -> int\n  requires y > 0\n{\n  x / y\n}\n", encoding="utf-8")
    code, seen, err = quod(here, "check", "at.quod")
    expect("and what was proved is counted", code == 0 and "(1 proof obligation(s) proved: indexes, divisions, calls)" in seen, seen + err)
    for what, text, promised in [
            ("a library that promises something does not count", "import strings\nfn shout(s: string) -> string {\n  strings.join([s, s], \"!\")\n}\n", False),
            ("a property is a promise", "fn low(x: int) -> int\n  property result <= x\n{\n  x - 1\n}\n", True),
            ("so is what a method promises", "interface Rate {\n  open fn price(self, base: nat) -> nat\n    property result <= base\n}\nfn one(rate: Rate) -> nat {\n  rate.price(1)\n}\n", True)]:
        (here / "said.quod").write_text(text, encoding="utf-8")
        code, seen, err = quod(here, "check", "said.quod")
        expect(what, code == 0 and seen.startswith("verified: " if promised else "nothing is promised: "), seen + err)
    (here / "fee.quod").write_text("fn fee(amount: int) -> int\n  ensures result == (if amount >= 50 { 0 } else { 6 })\n{\n  if amount >= 50 { 0 } else { 6 }\n}\n", encoding="utf-8")
    code, seen, err = quod(here, "check", "fee.quod")
    expect("with the contract it advises, it is verified", code == 0 and seen.startswith("verified: "), seen + err)

    code, seen, _ = quod(here)
    expect("quod alone fits on a screen", code == 0 and "quod start" in seen and len(seen.splitlines()) <= 15, seen)
    for word in ["--help", "help", "-h"]:
        code, seen, _ = quod(here, word)
        expect(word + " prints the usage", code == 0 and seen.startswith("usage: quod ") and "--budget" in seen, seen)
    for args, answer in [(["init"], "there is no command init. To begin: quod start"),
                         (["chek", "fee.quod"], "Did you mean check?"),
                         (["exemples", "fee.quod"], "Did you mean examples?"),
                         (["Build", "fee.quod"], "Did you mean build?"),
                         (["fee.quod"], "quod check fee.quod"),
                         (["--verbose"], "there is no option --verbose"),
                         (["check"], "usage: quod ")]:
        code, seen, err = quod(here, *args)
        expect("quod " + " ".join(args), code == 2 and seen == "" and answer in err and (args == ["check"] or err.count("\n") == 1), seen + err)

print("all as expected" if not failures else str(len(failures)) + " failure(s)")
sys.exit(1 if failures else 0)
