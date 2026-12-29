# Makes the Python packages (wheels) of a release, for `pip install quodlang`.
# Usage: python3 packaging/wheel.py <folder with the release packages> <output folder> <version> [<version of the package>]
# The packages are those of the release (quod-<version>-<system>.zip/.tar.gz). A wheel holds quod and z3 (and on Windows the C++
# runtime) in quodlang/bin, away from the PATH: a z3 of the user's stays the one that `z3` runs.
import base64, hashlib, os, re, sys, tarfile, zipfile

HERE = os.path.dirname(os.path.abspath(__file__))
# the tags say what the programs of the release need: z3 4.12.1 is built for glibc 2.35, the macOS ones for macOS 11
SYSTEMS = [("win-x64", "win_amd64", ["quod.exe", "z3.exe", "msvcp140.dll", "vcruntime140.dll", "vcruntime140_1.dll"]),
           ("linux-x64", "manylinux_2_35_x86_64", ["quod", "z3"]),
           ("osx-arm64", "macosx_11_0_arm64", ["quod", "z3"])]
LICENSES = ["LICENSE", "NOTICE", "LICENSE-z3.txt"]

LAUNCHER = '''"""Runs the native quod that this package holds."""
import os
import sys


def main():
    windows = os.name == "nt"
    exe = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bin", "quod.exe" if windows else "quod")
    args = [exe] + sys.argv[1:]
    if not windows:
        os.execv(exe, args)
    import subprocess
    p = subprocess.Popen(args)
    while True:
        try:
            return p.wait()
        except KeyboardInterrupt:
            pass  # quod has it too, and ends


if __name__ == "__main__":
    sys.exit(main())
'''

METADATA = """Metadata-Version: 2.4
Name: quodlang
Version: {version}
Summary: Rules proved for every input, or refused with an example that breaks them: a verified language that builds to Python, C# and Rust
License-Expression: Apache-2.0 AND MIT
{licenses}Keywords: formal-verification,contracts,z3,smt,proof,mcp,agents
Classifier: Development Status :: 4 - Beta
Classifier: Environment :: Console
Classifier: Intended Audience :: Developers
Classifier: Programming Language :: Python :: 3
Classifier: Topic :: Software Development :: Code Generators
Classifier: Topic :: Software Development :: Quality Assurance
Requires-Python: >=3.8
Project-URL: Homepage, https://quod-lang.github.io/quodlang/
Project-URL: Source, https://github.com/quod-lang/quodlang
Project-URL: Documentation, https://github.com/quod-lang/quodlang/blob/main/docs/first-rule.md
Project-URL: Issues, https://github.com/quod-lang/quodlang/issues
Project-URL: Release notes, https://github.com/quod-lang/quodlang/releases
Description-Content-Type: text/markdown

{description}"""


def released(folder, version, system, names):
    top = f"quod-{version}-{system}"
    if system.startswith("win"):
        with zipfile.ZipFile(os.path.join(folder, top + ".zip")) as z:
            return {n: z.read(f"{top}/{n}") for n in names}
    with tarfile.open(os.path.join(folder, top + ".tar.gz")) as t:
        return {n: t.extractfile(f"{top}/{n}").read() for n in names}


def wheel(folder, out, release, version, system, tag, programs):
    files = released(folder, release, system, programs + LICENSES)
    info = f"quodlang-{version}.dist-info"
    with open(os.path.join(HERE, "pypi.md"), encoding="utf-8") as f:
        description = f.read()
    entries = [("quodlang/__init__.py", b'__version__ = "%s"\n' % version.encode(), False),
               ("quodlang/__main__.py", LAUNCHER.encode(), False)]
    entries += [("quodlang/bin/" + n, files[n], True) for n in programs]
    entries += [(f"{info}/licenses/{n}", files[n], False) for n in LICENSES]
    entries += [(f"{info}/METADATA", METADATA.format(version=version, description=description, licenses="".join(f"License-File: {n}\n" for n in LICENSES)).encode(), False),
                (f"{info}/WHEEL", f"Wheel-Version: 1.0\nGenerator: quod packaging/wheel.py\nRoot-Is-Purelib: false\nTag: py3-none-{tag}\n".encode(), False),
                (f"{info}/entry_points.txt", b"[console_scripts]\nquod = quodlang.__main__:main\nquodlang = quodlang.__main__:main\n", False)]
    record = "".join(f"{n},sha256={base64.urlsafe_b64encode(hashlib.sha256(d).digest()).rstrip(b'=').decode()},{len(d)}\n" for n, d, _ in entries)
    entries.append((f"{info}/RECORD", (record + f"{info}/RECORD,,\n").encode(), False))
    path = os.path.join(out, f"quodlang-{version}-py3-none-{tag}.whl")
    with zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED) as z:
        for name, data, is_program in entries:
            zi = zipfile.ZipInfo(name, date_time=(2026, 12, 29, 0, 0, 0))   # the same files give the same wheel
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.create_system = 3
            zi.external_attr = (0o100755 if is_program else 0o100644) << 16
            z.writestr(zi, data)
    print(os.path.basename(path), f"{os.path.getsize(path) / 1e6:.1f} MB")


if __name__ == "__main__":
    folder, out, release = sys.argv[1:4]
    version = sys.argv[4] if len(sys.argv) > 4 else release
    assert re.fullmatch(r"\d+(\.\d+)*((a|b|rc|\.post|\.dev)\d+)?", version), version
    os.makedirs(out, exist_ok=True)
    for system, tag, programs in SYSTEMS:
        wheel(folder, out, release, version, system, tag, programs)
