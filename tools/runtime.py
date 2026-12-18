"""Does the code that quod generates run, and say the same in Python, C# and Rust?

    python tools/runtime.py            every program of tests/runtime
    python tools/runtime.py --keep     and keep the build folders (under tests/runtime/out)

Each program of tests/runtime has a `main(c: console.Console)` and, in a comment at its end, the lines it
must write (`// expect: ...`). The program is built WITHOUT proofs (the proofs are the business of
compare.py and of the full proof): what is tested here is the generated code, run by python, dotnet and
cargo. QUOD names the native quod (default selfhost/rust/target/release/quod.exe).
"""
import os, shutil, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
QUOD = os.path.abspath(os.environ.get("QUOD", os.path.join(ROOT, "selfhost", "rust", "target", "release", "quod" + (".exe" if os.name == "nt" else ""))))

CSPROJ = """<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup><OutputType>Exe</OutputType><TargetFramework>net10.0</TargetFramework><Nullable>enable</Nullable><StartupObject>Prog</StartupObject></PropertyGroup>
</Project>
"""


def expected(path):
    return [l.strip()[len("// expect:"):].strip() for l in open(path, encoding="utf-8") if l.strip().startswith("// expect:")]


def build(src, target, out):
    r = subprocess.run([QUOD, "build", src, "--target", target, "--skip-proofs", "-o", out], capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(target + ": quod build failed\n" + r.stdout + r.stderr)


def lines(r, what):
    if r.returncode != 0:
        raise RuntimeError(what + " failed\n" + r.stdout[-2000:] + r.stderr[-2000:])
    return [l.rstrip("\r") for l in r.stdout.split("\n") if l.strip() != ""]


def python(src, mod, work):
    out = os.path.join(work, "py")
    build(src, "python", out)
    code = "import sys; sys.path.insert(0, sys.argv[1]); import console, " + mod + "; " + mod + ".main(console.Console())"
    return lines(subprocess.run([sys.executable, "-I", "-c", code, out], capture_output=True, text=True), "python")


def csharp(src, mod, work):
    out = os.path.join(work, "cs")
    build(src, "csharp", out)
    open(os.path.join(out, "cs.csproj"), "w").write(CSPROJ)
    cls = mod[0].upper() + mod[1:]
    open(os.path.join(out, "Prog.cs"), "w").write(
        "using Quod.Generated;\nstatic class Prog { static void Main() { " + cls + ".Main(new ConsoleModule.Console()); } }\n")
    return lines(subprocess.run(["dotnet", "run", "-c", "Release", "--project", out], capture_output=True, text=True), "dotnet")


def rust(src, mod, work):
    out = os.path.join(work, "rs")
    build(src, "rust", os.path.join(out, "src"))
    mods = sorted(f[:-3] for f in os.listdir(os.path.join(out, "src")) if f.endswith(".rs"))
    open(os.path.join(out, "Cargo.toml"), "w").write('[package]\nname = "prog"\nversion = "0.1.0"\nedition = "2021"\n\n[dependencies]\n')
    open(os.path.join(out, "src", "main.rs"), "w").write(
        "".join("mod " + m + ";\n" for m in mods) + "fn main() { " + mod + "::main(&console::Console::new()); }\n")
    r = subprocess.run(["cargo", "run", "--release", "--offline", "-q"], cwd=out, capture_output=True, text=True)
    return lines(r, "cargo")


def main():
    keep = "--keep" in sys.argv
    folder = os.path.join(ROOT, "tests", "runtime")
    failed = 0
    for name in sorted(f for f in os.listdir(folder) if f.endswith(".quod")):
        src = os.path.join(folder, name)
        mod = name[:-5]
        want = expected(src)
        work = os.path.join(folder, "out", mod) if keep else tempfile.mkdtemp(prefix="quod-runtime-")
        try:
            for lang, run in (("python", python), ("csharp", csharp), ("rust", rust)):
                try:
                    got = run(src, mod, work)
                    ok = got == want
                    detail = "" if ok else ": wrote " + repr(got) + ", expected " + repr(want)
                except RuntimeError as e:
                    ok, detail = False, ": " + str(e)
                failed += 0 if ok else 1
                print(name + " " + lang + (" ok" if ok else " DIFFERENT" + detail))
        finally:
            if not keep:
                shutil.rmtree(work, ignore_errors=True)
    print(("0 different" if failed == 0 else str(failed) + " different"))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
