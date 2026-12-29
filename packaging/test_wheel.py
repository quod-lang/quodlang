# Tries the installed package, on the example of its page on PyPI (packaging/pypi.md).
# Usage: python packaging/test_wheel.py [<command that runs quod>...], `quod` when none is given
import json, os, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
command = sys.argv[1:] or ["quod"]
command = [os.path.abspath(a) if os.path.isdir(a) else a for a in command]   # the tests run in another folder


def quod(*args, folder, stdin=None):
    return subprocess.run(command + list(args), cwd=folder, input=stdin, capture_output=True, text=True, encoding="utf-8", timeout=120)


def expect(condition, p):
    if not condition:
        sys.exit(f"unexpected: {p.args}\nexit code {p.returncode}\n{p.stdout}\n{p.stderr}")


with open(os.path.join(HERE, "pypi.md"), encoding="utf-8") as f:
    program = re.search(r"```\n(enum.*?)```", f.read(), re.S)[1]

with tempfile.TemporaryDirectory() as d:
    path = os.path.join(d, "cart.quod")
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(program)
    p = quod("check", "cart.quod", folder=d)
    expect(p.returncode == 1 and "counterexample: client = Standard, amount = 50" in p.stdout + p.stderr, p)
    assert program.count("rest > 50") == 1
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(program.replace("rest > 50", "rest >= 50"))
    p = quod("check", "cart.quod", folder=d)
    expect(p.returncode == 0 and "verified" in p.stdout, p)
    p = quod("build", "cart.quod", folder=d)
    expect(p.returncode == 0, p)
    p = subprocess.run([sys.executable, "-c", "import cart; print(cart.price(cart.Partner(), 60))"], cwd=d, capture_output=True, text=True)
    expect(p.stdout.strip() == "54", p)
    hello = {"jsonrpc": "2.0", "id": 1, "method": "initialize",
             "params": {"protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": {"name": "test", "version": "1"}}}
    p = quod("mcp", folder=d, stdin=json.dumps(hello) + "\n")
    expect(p.returncode == 0 and json.loads(p.stdout.splitlines()[0])["result"]["serverInfo"]["name"] == "quod", p)
print("ok:", " ".join(command))
