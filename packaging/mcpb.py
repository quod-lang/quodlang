# Makes the MCP bundles (.mcpb) of a release and the server.json of the MCP registry.
# Usage: python3 packaging/mcpb.py <folder with the release packages> <output folder> <version>
# The packages are those of the release (quod-<version>-<system>.zip/.tar.gz); each bundle holds
# quod and z3 (and on Windows the C++ runtime) under server/, and a manifest that runs `quod mcp`.
import sys, json, zipfile, tarfile, hashlib, os
dl, out, V = sys.argv[1], sys.argv[2], sys.argv[3]
plats = [("win-x64","win32","zip","quod.exe",["quod.exe","z3.exe","msvcp140.dll","vcruntime140.dll","vcruntime140_1.dll"]),
         ("linux-x64","linux","tar","quod",["quod","z3"]),
         ("osx-arm64","darwin","tar","quod",["quod","z3"])]
common = ["LICENSE","NOTICE","LICENSE-z3.txt"]
packages = []
for tag, plat, kind, exe, bins in plats:
    src = os.path.join(dl, f"quod-{V}-{tag}." + ("zip" if kind=="zip" else "tar.gz"))
    files = {}
    if kind == "zip":
        with zipfile.ZipFile(src) as z:
            for n in bins+common: files[n] = (z.read(f"quod-{V}-{tag}/{n}"), n in bins)
    else:
        with tarfile.open(src) as t:
            for n in bins+common: files[n] = (t.extractfile(f"quod-{V}-{tag}/{n}").read(), n in bins)
    manifest = {
      "manifest_version": "0.3",
      "name": "quod",
      "display_name": "Quodlang",
      "version": V,
      "description": "Write proved functions: Quod checks each contract with Z3 and refuses contracts that do not determine their result.",
      "long_description": "Quodlang (Quod for short) is a programming language written by AI agents and checked by machines. Every function carries a contract that the compiler proves with Z3, and a contract that does not determine the result is refused. Verified programs compile to Python, C# or Rust. Z3 4.12.1 is included.",
      "author": {"name": "Malek Aït Ouaret", "url": "https://github.com/quod-lang"},
      "repository": {"type": "git", "url": "https://github.com/quod-lang/quodlang"},
      "homepage": "https://quod-lang.github.io/quodlang/",
      "documentation": "https://github.com/quod-lang/quodlang/blob/main/docs/mcp.md",
      "support": "https://github.com/quod-lang/quodlang/issues",
      "license": "Apache-2.0",
      "keywords": ["formal-verification","contracts","z3","smt","programming-language","agents"],
      "server": {"type": "binary", "entry_point": f"server/{exe}",
                 "mcp_config": {"command": "${__dirname}/server/" + exe, "args": ["mcp"]}},
      "tools": [
        {"name":"quod_check","description":"Types, proofs (z3) and completeness of a Quod program; diagnostics with counterexamples."},
        {"name":"quod_build","description":"Checks, then returns the generated Python module."},
        {"name":"quod_run","description":"Runs one function on given arguments, checking every contract on the way."},
        {"name":"quod_examples","description":"Shows what each contract says, on inputs at the edges of its comparisons, for the person who approves it."},
        {"name":"quod_reference","description":"The language reference, or one section of it."}],
      "compatibility": {"platforms": [plat]}
    }
    name = os.path.join(out, f"quod-{V}-{tag}.mcpb")
    with zipfile.ZipFile(name, "w", zipfile.ZIP_DEFLATED) as z:
        z.writestr("manifest.json", json.dumps(manifest, indent=2, ensure_ascii=False) + "\n")
        for n, (data, isbin) in files.items():
            zi = zipfile.ZipInfo("server/"+n, date_time=(2026,12,12,0,0,0))
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.create_system = 3
            zi.external_attr = ((0o100755 if isbin else 0o100644) << 16)
            z.writestr(zi, data)
    h = hashlib.sha256(open(name,"rb").read()).hexdigest()
    print(os.path.basename(name), os.path.getsize(name), h)
    packages.append({"registryType": "mcpb",
                     "identifier": f"https://github.com/quod-lang/quodlang/releases/download/v{V}/quod-{V}-{tag}.mcpb",
                     "version": V, "fileSha256": h, "transport": {"type": "stdio"}})
description = "Proved functions: Z3 checks each contract, and contracts that leave the result open are refused."
assert len(description) <= 100
server = {
  "$schema": "https://static.modelcontextprotocol.io/schemas/2025-12-11/server.schema.json",
  "name": "io.github.quod-lang/quodlang",
  "title": "Quodlang",
  "description": description,
  "version": V,
  "websiteUrl": "https://quod-lang.github.io/quodlang/",
  "repository": {"url": "https://github.com/quod-lang/quodlang", "source": "github"},
  "packages": packages,
}
with open(os.path.join(out, "server.json"), "w", encoding="utf-8") as f:
    f.write(json.dumps(server, indent=2, ensure_ascii=False) + "\n")
