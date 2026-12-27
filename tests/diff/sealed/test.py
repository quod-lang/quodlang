"""`quod diff FILE`, the program against the rule that a person sealed: QUOD=path/to/quod python tests/diff/sealed/test.py

rules.quod is the sealed program. Each case is a copy of it with another version in its place, next to a copy of the
two locks: contracts.lock, and before-1.11.lock that quod 1.10 wrote and that holds no type.
"""
import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
QUOD = os.path.abspath(os.environ["QUOD"])


def text(name):
    with open(os.path.join(HERE, name), encoding="utf-8") as f:
        return f.read()


SEALED = text("rules.quod")
SWAPPED = SEALED.replace("left: int, shipping: int", "shipping: int, left: int")
# the version, the exit code and the first line, with the lock and with the old one when it says something else
CASES = {
    "same": (SEALED, 0, "price: as sealed", None),
    "ship": (text("../ship.quod"), 1, "price: sealed, and the result changes when 250 <= left_of(o) < 300, and only then (proved)", None),
    "cap": (text("../cap.quod"), 1, "price: sealed, and the result changes when is_over(o) in the sealed rule and cap(o.goods) is not the same, and only then (proved)", None),
    "slip": (text("../slip.quod"), 1, "price: sealed, and the result changes when o.day == last where o.code is Coded(_, last), and only then (proved)", None),
    "rewrite": (text("../rewrite.quod"), 0, "price: sealed, and nothing changes (proved for every input)", None),
    "swapped": (SWAPPED, 1, "price: sealed, and not compared: the type Sums is not the one that was sealed", (0, "price: as sealed")),
    "signature": (SEALED.replace("fn price(o: Order)", "fn price(o: Order, z: int)"), 1, "price: sealed, and not compared: its signature is not the one that was sealed", None),
    "gone": (SEALED.replace("fn price(", "fn cost("), 1, "price: sealed, and not compared: it is no longer in the program", None),
}


def one(name):
    program, code, first, old = CASES[name]
    wrong = []
    with tempfile.TemporaryDirectory() as d:
        with open(os.path.join(d, "rules.quod"), "w", encoding="utf-8", newline="\n") as f:
            f.write(program)
        for lock, (c, line) in (("contracts.lock", (code, first)), ("before-1.11.lock", old or (code, first))):
            shutil.copy(os.path.join(HERE, lock), d)
            r = subprocess.run([QUOD, "diff", "rules.quod", "--lock", lock], cwd=d, capture_output=True, text=True, encoding="utf-8")
            if r.returncode != c or r.stdout.split("\n")[0].strip() != line:
                wrong.append(f"{name}, {lock}: exit {r.returncode}\n{r.stdout}{r.stderr}")
    return wrong


with ThreadPoolExecutor(4) as pool:
    failed = [w for ws in pool.map(one, CASES) for w in ws]
print("\n".join(failed) or f"{len(CASES)} programs against 2 locks: as expected")
sys.exit(1 if failed else 0)
