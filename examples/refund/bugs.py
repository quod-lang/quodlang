"""Six mistakes in the rule, one at a time: quod must refuse each of them.

    python bugs.py [path to quod]
"""
import concurrent.futures, os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
QUOD = sys.argv[1] if len(sys.argv) > 1 else "quod"

BUGS = [
    ("the amount is not compared with the approval", " && amount == r.amount", ""),
    ("an approval can be used again", "&& !used &&", "&&"),
    ("an approval is not marked as used", "Signed(order, amount, until, true)", "Signed(order, amount, until, false)"),
    ("what was already refunded is forgotten", "o.refunded + r.amount > o.paid", "r.amount > o.paid"),
    ("each small refund is allowed, whatever their sum", "else if o.refunded + r.amount <= alone()", "else if r.amount <= alone()"),
    ("any order will do", "if r.order != o.id || r.amount", "if r.amount"),
    ("a negative refund is accepted", " || r.amount <= 0", ""),
]


def refused(bug):
    name, right, wrong = bug
    with open(os.path.join(HERE, "refund.quod"), encoding="utf-8") as f:
        text = f.read()
    assert text.count(right) == 1, right
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "refund.quod")
        with open(path, "w", encoding="utf-8", newline="\n") as f:
            f.write(text.replace(right, wrong))
        r = subprocess.run([QUOD, "check", path], capture_output=True, text=True, encoding="utf-8")
    shown = [line.strip() for line in r.stderr.splitlines() if "counterexample: " in line]
    # refused by a proof that failed, and not by a mistake in the program
    return name, r.returncode == 1 and "proof obligation(s) proved" in r.stderr, shown[0] if shown else "(no counterexample shown)"


with concurrent.futures.ThreadPoolExecutor(3) as pool:
    answers = list(pool.map(refused, BUGS))
for name, ok, shown in answers:
    print(("refused  " if ok else "ACCEPTED ") + name + "\n         " + shown)
sys.exit(0 if all(ok for _, ok, _ in answers) else 1)
