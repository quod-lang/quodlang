"""The guard of the Claude Code plugin: what it refuses, and what it lets through.

    python tools/guard_test.py

Runs the commands of plugins/quod/hooks/hooks.json as Claude Code does: the tool call as JSON on the
standard input. A command that seals must be refused; a text that only names the command must not.
The PowerShell cases need Windows PowerShell and are skipped elsewhere.
"""
import json
import os
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HOOKS = os.path.join(ROOT, "plugins", "quod", "hooks", "hooks.json")

BASH_REFUSED = [
    "quod seal a.quod",
    "quod.exe seal a.quod --accept",
    "/c/tools/quod/quod seal a.quod",
    "cd x && quod seal a.quod",
    "cd x\nquod seal a.quod",
    "quod --json seal a.quod",
    "echo y | quod seal a.quod",
    "bash -c 'quod seal a.quod'",
    'bash -c "quod seal a.quod"',
    "echo `quod seal a.quod`",
    "x=$(quod seal a.quod)",
    "timeout 10 quod seal a.quod",
    'Q=/opt/quod; "$Q" seal a.quod',
    # after a text that is let through, the rest of the command still counts
    "cat > n.md <<'E'\nnote\nE\nquod seal a.quod",
    "cat > n.md <<'E' && quod seal a.quod\nnote\nE",
    "git commit -m 'note' && quod seal a.quod",
    "echo 'note' >> n.md; quod seal a.quod",
    "git commit -m \"$(cat <<'E'\nnote\nE\n)\" && quod seal a.quod",
    # a text that a shell runs, or may run
    "bash <<'E'\nquod seal a.quod\nE",
    "cat > run.sh <<'E'\nquod seal a.quod\nE",
    "cat > n.md <<E\n`quod seal a.quod`\nE",
    "cat <<'E' | bash\nquod seal a.quod\nE",
    "cat > n.md <<'E' | bash\nquod seal a.quod\nE",
    "echo 'quod seal a.quod' | bash",
    "echo 'quod seal a.quod' > run.sh",
]

BASH_ALLOWED = [
    "quod check a.quod",
    "quod check seal.quod",
    "quod --budget 900 check seal.quod",
    "cd selfhost && quod check --budget 900 seal.quod",
    "git add selfhost/quod.quod selfhost/seal.quod",
    "cat > n.md <<'E'\nThe person types `quod seal a.quod`.\nquod seal a.quod\nE",
    "cd notes && cat >> \"C:/notes/n.md\" <<'E'\n`quod seal` is for a person\nE\nls",
    "cat <<'E' > n.txt\n(quod seal)\nE",
    "echo '- one click on `quod seal`' >> INDEX.md && tail -1 INDEX.md",
    "git commit -m 'Say that `quod seal` is for a person'",
    "git commit -q -F - -- README.md <<'E'\nREADME\n\n`quod seal` is for a person\nE\ngit push",
    "git commit -m \"$(cat <<'EOF'\nGuard\n\n`quod seal` is for a person\nEOF\n)\"",
    "gh pr create --title x --body \"$(cat <<'EOF'\n`quod seal` is for a person\nEOF\n)\"",
]

POWERSHELL_REFUSED = [
    "quod seal a.quod",
    "& 'C:\\tools\\quod\\quod.exe' seal a.quod",
    "cd x; quod seal a.quod",
    "git commit -m @'\nnote\n'@; quod seal a.quod",
    "@'\nquod seal a.quod\n'@ | Set-Content run.ps1",
    "@'\nquod seal a.quod\n'@ | iex",
]

POWERSHELL_ALLOWED = [
    "quod check seal.quod",
    "git commit -m @'\nGuard\n\n`quod seal` is for a person\n'@",
    "@'\n`quod seal` is for a person\n'@ | Set-Content -Encoding utf8 n.md",
]


def guards(tool):
    """The distinct commands of the guard for a tool (the entries differ by their 'if' only)."""
    with open(HOOKS, encoding="utf-8") as f:
        groups = json.load(f)["hooks"]["PreToolUse"]
    return sorted({h["command"] for g in groups if g["matcher"] == tool for h in g["hooks"]})


def refused(shell, guard, tool, command):
    call = {"hook_event_name": "PreToolUse", "tool_name": tool, "tool_input": {"command": command}}
    done = subprocess.run(shell + [guard], input=json.dumps(call).encode(), capture_output=True, timeout=60)
    if done.returncode != 0 or done.stderr:
        raise SystemExit(f"the guard failed on {command!r}: {done.stderr.decode(errors='replace')}")
    out = done.stdout.decode().strip()
    return bool(out) and json.loads(out)["hookSpecificOutput"]["permissionDecision"] == "deny"


def main():
    wrong = total = 0
    bash = os.environ.get("GUARD_BASH") or shutil.which("bash")
    plans = [("Bash", [bash, "-c"], BASH_REFUSED, BASH_ALLOWED)]
    powershell = shutil.which("powershell")
    if powershell:
        plans.append(("PowerShell", [powershell, "-NoProfile", "-Command"], POWERSHELL_REFUSED, POWERSHELL_ALLOWED))
    for tool, shell, no, yes in plans:
        commands = guards(tool)
        if len(commands) != 1:
            raise SystemExit(f"{tool}: the entries of the guard differ")
        for command, expected in [(c, True) for c in no] + [(c, False) for c in yes]:
            total += 1
            if refused(shell, commands[0], tool, command) != expected:
                wrong += 1
                print(f"{tool}: should be {'refused' if expected else 'let through'}: {command!r}")
    # Without perl, the guard cannot tell a text from a command: it must refuse, never let through.
    strict = guards("Bash")[0].replace("| perl ", "| no-such-perl ")
    for command in BASH_REFUSED:
        total += 1
        if not refused([bash, "-c"], strict, "Bash", command):
            wrong += 1
            print(f"Bash without perl: should be refused: {command!r}")
    print(f"{total - wrong} of {total} as expected")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
