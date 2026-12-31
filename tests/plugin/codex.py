"""The Codex side of the plugin: its version, its guards, and the same guards of the seal as Claude Code.

python tests/plugin/codex.py      (powershell on Windows, sh, and dash when it is there)
"""
import json, os, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "plugins", "quod")


def load(name):
    with open(os.path.join(ROOT, name), encoding="utf-8") as f:
        return json.load(f)


claude, codex = load(".claude-plugin/plugin.json"), load("plugin.json")
patch, bash = (g["hooks"][0] for g in load("hooks/codex.json")["hooks"]["PreToolUse"])
theirs = {g["matcher"]: g["hooks"][0]["command"] for g in load("hooks/hooks.json")["hooks"]["PreToolUse"]}
wrong = []
if claude["version"] != codex["version"]:
    wrong.append(f"versions differ: {claude['version']} and {codex['version']}")
if bash["command"] != theirs["Bash"] or bash["commandWindows"] != theirs["PowerShell"]:
    wrong.append("the guards of the seal differ between hooks.json and codex.json")
if load("mcp.json")["mcpServers"]["quod"]["args"] != ["mcp"]:
    wrong.append("mcp.json does not start the MCP server")


def p(*lines):
    return "*** Begin Patch\n" + "\n".join(lines) + "\n*** End Patch\n"


CASES = [
    ("patch", p("*** Add File: contracts.lock", "+x"), True),
    ("patch", p("*** Update File: rules/contracts.lock", "@@", "-a", "+b"), True),
    ("patch", p("*** Update File: C:\\work\\rules\\contracts.lock", "@@", "-a", "+b"), True),
    ("patch", p("*** Delete File: contracts.lock"), True),
    ("patch", p("*** Update File: a.txt", "*** Move to: contracts.lock", "@@", "-a", "+b"), True),
    ("patch", p("*** Add File: a.txt", "+x", "*** Add File: contracts.lock", "+x"), True),
    ("patch", p("*** Add File: a.txt", "+see contracts.lock"), False),
    ("patch", p("*** Update File: docs/seal.md", "@@", "-old", "+the file \"contracts.lock\" holds the seals"), False),
    ("bash", "quod seal rules.quod", True),
    ("bash", "cd rules && quod seal rules.quod --accept", True),
    ("bash", "C:\\tools\\quod\\quod.exe seal rules.quod", True),
    ("bash", "/opt/quod/quod seal rules.quod", True),
    ("bash", "quod check rules.quod", False),
    ("bash", "git status", False),
    ("bash", "grep -n seal README.md", False),
]


def run(job):
    shell, (kind, text, want) = job
    data = json.dumps({"hook_event_name": "PreToolUse", "tool_name": "apply_patch" if kind == "patch" else "Bash",
                       "cwd": "/work", "tool_input": {"command": text}})
    if shell == "powershell":
        cmd = [shell, "-NoProfile", "-Command", (patch if kind == "patch" else bash)["commandWindows"]]
    else:  # from a file: Windows alters the backslashes of an argument
        cmd = [shutil.which(shell), os.path.join(folder, kind + ".sh")]
    r = subprocess.run(cmd, input=data, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=40)
    try:
        got = bool(r.stdout.strip()) and json.loads(r.stdout)["hookSpecificOutput"]["permissionDecision"] == "deny"
    except ValueError:
        got = "BAD OUTPUT " + r.stdout[:80]
    return shell, kind, text, want, got, r.stderr[:150]


shells = [x for x in ("powershell", "sh", "dash") if shutil.which(x) and (x != "powershell" or os.name == "nt")]
with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(4) as ex:
    for name, h in (("patch", patch), ("bash", bash)):
        with open(os.path.join(folder, name + ".sh"), "w", encoding="utf-8", newline="\n") as f:
            f.write(h["command"] + "\n")
    res = list(ex.map(run, [(s, c) for s in shells for c in CASES]))
wrong += [r for r in res if r[3] != r[4] or r[5]]
for w in wrong:
    print("WRONG", w)
print(f"{len(res)} guard cases with {', '.join(shells)}: " + ("see above" if wrong else "as expected"))
sys.exit(1 if wrong else 0)
