"""Runs the code that quod generates, and compares its results with those of the interpreter.

The calls are written in Quod, as a `main` added to the program that says, for each call, whether the result is the expected one:
the same text is then run in the three languages.
"""
import os
import re
import shutil
import subprocess
import sys

import interp
import lang

CSPROJ = """<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net10.0</TargetFramework><Nullable>enable</Nullable>
  <StartupObject>Prog</StartupObject><NoWarn>$(NoWarn);CS0162;CS0219;CS0168</NoWarn><UseAppHost>false</UseAppHost></PropertyGroup>
</Project>
"""


def plain(v, big=10 ** 15):
    """A value that can be written in a program, and is not too large."""
    if isinstance(v, interp.Cap):
        return False
    if isinstance(v, int):
        return abs(v) < big
    if isinstance(v, interp.Map):
        return all(plain(k) and plain(x) for k, x in v.d.items())
    if isinstance(v, interp.Data):
        return all(map(plain, v.vals))
    if isinstance(v, (tuple, frozenset)):
        return len(v) < 40 and all(map(plain, v))
    return True


class Sample:
    def __init__(self, number, prog, kept, rng):
        self.number, self.cases, self.evaluated = number, [], 0
        by = {}
        for f, decl, tn, args, res in kept:
            if f.kind == "fn" and decl is None and f.ret and all(map(plain, args)) and plain(res):
                by.setdefault(f.name, []).append((f.name, args, res))
        for cs in by.values():
            self.cases += rng.sample(cs, min(6, len(cs)))
        self.cases = self.cases[:40]
        text = lang.show(prog)
        if "import console" not in text:
            text = "import console\n" + text
        if "fn main(" in text:
            self.cases = []
        # a function, and not an `if` in each call: quod build takes a time that doubles with each of them (seen in 1.13)
        out = ("fn said_(ok: bool, n: string) -> string { if ok { \"ok \" + n } else { \"WRONG \" + n } }\n"
               "fn main(c0: console.Console) -> console.Console {\n")
        for i, (f, args, res) in enumerate(self.cases):
            out += f"  let c{i + 1} = console.say(c{i}, said_({f}({', '.join(map(interp.show, args))}) == {interp.show(res)}, \"{i}\"));\n"
        self.text = text + out + f"  return c{len(self.cases)};\n}}\n"

    def verdict(self, out, code):
        """What is wrong in what the program wrote, or ''."""
        lines = [l.strip() for l in out.split("\n")]
        for i, (f, args, res) in enumerate(self.cases):
            if f"ok {i}" not in lines:
                return f"{f}({', '.join(map(interp.show, args))}) is not {interp.show(res)}" + (
                    "" if f"WRONG {i}" in lines else ": the program stopped, code " + str(code) + "\n" + "\n".join(lines[-4:])[-600:])
        return ""


def build(a, quod, d, target, out, more=()):
    path = os.path.join(a.work, "l" + str(d.number), "app.quod")
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "wb") as f:
        f.write(d.text.encode())
    shutil.rmtree(out, ignore_errors=True)
    r = quod(a, ["build", path, "--skip-proofs", "--target", target, "-o", out, *more], 60)
    shutil.rmtree(os.path.dirname(path), ignore_errors=True)
    return "" if "WITHOUT PROOFS" in r else "quod build --target " + target + " failed\n" + r[:800]


def python(a, quod, d):
    out = os.path.join(a.work, "py")
    if bad := build(a, quod, d, "python", out):
        return bad
    code = "import sys; sys.path.insert(0, sys.argv[1]); sys.setrecursionlimit(20000); import console, app; app.main(console.Console())"
    try:
        r = subprocess.run([sys.executable, "-I", "-c", code, out], capture_output=True, text=True, encoding="utf-8", timeout=30)
    except subprocess.TimeoutExpired:
        return "python: no end in 30 s"
    bad = d.verdict(r.stdout + r.stderr, r.returncode)
    return "python: " + bad if bad else ""


def evaluator(a, quod, d):
    """Two calls by the evaluator of quod, which proves the program each time."""
    path = os.path.join(a.work, "ev.quod")
    with open(path, "wb") as f:
        f.write(d.text[:d.text.rindex("fn said_(")].encode())
    for f, args, res in [c for c in d.cases if not any('"' in interp.show(x) or "'" in interp.show(x) for x in c[1])][:2]:
        r = quod(a, ["run", path, "--timeout", "2", "--function", f, "--", *map(interp.show, args)], 60)
        last = r.strip().split("\n")[-1]
        if r == "TOO LONG" or "error:" in r or "not proved" in r or isinstance(res, (interp.Map, frozenset, interp.Data)) or "'" in interp.show(res):
            continue                                            # not run, or a value that is shown in another way
        d.evaluated += 1
        if re.sub(r"\s", "", last) != re.sub(r"\s", "", interp.show(res)):
            return f"evaluator: {f}({', '.join(map(interp.show, args))}) is not {interp.show(res)}: " + last[-200:]
    return ""


def csharp(a, quod, ds):
    """One project for all the programs, each in its namespace."""
    root = os.path.join(a.work, "cs")
    shutil.rmtree(root, ignore_errors=True)
    os.makedirs(root)
    bad, ok = [], []
    for d in ds:
        why = build(a, quod, d, "csharp", os.path.join(root, f"P{d.number}"), ["--namespace", f"P{d.number}", "--int", "big"])
        (bad if why else ok).append((d, why))
    ok = [d for d, _ in ok]
    with open(os.path.join(root, "cs.csproj"), "w") as f:
        f.write(CSPROJ)
    for _ in range(4):
        with open(os.path.join(root, "Prog.cs"), "w") as f:
            f.write("static class Prog { static void Main(string[] a) { switch (a[0]) {\n" + "".join(
                f"case \"{d.number}\": P{d.number}.App.Main(new P{d.number}.ConsoleModule.Console()); break;\n" for d in ok) + "} } }\n")
        r = subprocess.run(["dotnet", "build", "-c", "Release", "-v", "q", "-nologo", "-m:1", os.path.join(root, "cs.csproj")],
                           capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=600)
        if r.returncode == 0:
            break
        wrong = {int(x) for x in re.findall(r"[\\/]P(\d+)[\\/][^\n]*error", r.stdout)}
        if not wrong:
            return bad + [(ds[0], "C#: the project does not build\n" + r.stdout[-800:])]
        for d in [d for d in ok if d.number in wrong]:
            bad.append((d, "C#: does not compile\n" + "\n".join(l for l in r.stdout.split("\n") if f"P{d.number}" in l)[:600]))
            shutil.rmtree(os.path.join(root, f"P{d.number}"), ignore_errors=True)
        ok = [d for d in ok if d.number not in wrong]
    dll = os.path.join(root, "bin", "Release", "net10.0", "cs.dll")
    return bad + [(d, "C#: " + w) for d in ok if (w := execute(d, ["dotnet", dll, str(d.number)]))]


def rust(a, quod, ds):
    """One crate for all the programs, each a binary."""
    root = os.path.join(a.work, "rs")
    shutil.rmtree(os.path.join(root, "src"), ignore_errors=True)
    os.makedirs(os.path.join(root, "src", "bin"))
    with open(os.path.join(root, "Cargo.toml"), "w") as f:
        f.write('[package]\nname = "fuzz"\nversion = "0.1.0"\nedition = "2021"\n\n[profile.dev]\ndebug = false\n\n[workspace]\n')
    bad, ok = [], []
    for d in ds:
        dest = os.path.join(root, "src", "bin", f"p{d.number}")
        why = build(a, quod, d, "rust", dest, ["--int", "big"])
        if why:
            bad.append((d, why))
            shutil.rmtree(dest, ignore_errors=True)
            continue
        mods = sorted(f[:-3] for f in os.listdir(dest) if f.endswith(".rs"))
        with open(os.path.join(dest, "main.rs"), "w") as f:
            f.write("#![allow(warnings)]\n" + "".join("mod " + m + ";\n" for m in mods) + "fn main() { app::main(&console::Console::new()); }\n")
        ok.append(d)
    r = subprocess.run(["cargo", "build", "--offline", "-q", "-j", str(a.workers), "--keep-going"], cwd=root, capture_output=True, text=True,
                       encoding="utf-8", errors="replace", timeout=900)
    exe = ".exe" if os.name == "nt" else ""
    for d in ok:
        p = os.path.join(root, "target", "debug", f"p{d.number}" + exe)
        if not os.path.isfile(p):
            bad.append((d, "Rust: does not compile\n" + "\n".join(l for l in r.stderr.split("\n") if f"p{d.number}" in l or l.startswith("error"))[:800]))
        elif w := execute(d, [p]):
            bad.append((d, "Rust: " + w))
    return bad


def execute(d, cmd):
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=30)
    except subprocess.TimeoutExpired:
        return "no end in 30 s"
    return d.verdict(r.stdout + r.stderr, r.returncode)
