"""A threshold moved deep under a rule: QUOD=path/to/quod python tests/diff/threshold.py

In the quote of the examples shipping is free from 300 euros; here it is free over 300 euros. The answer does not
compare the goods itself: it calls a rule that calls a rule. One amount of goods only tells the two versions apart.
"""
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
QUOD = os.path.abspath(os.environ["QUOD"])
OLD = os.path.join(ROOT, *"examples/quote/quote.quod".split("/"))
EXPECTED = "answer: the result changes when goods_of(o) == free_from() where refusal_of(o) is None, and only then (proved)"

with open(OLD, encoding="utf-8") as f:
    old = f.read()
new = old.replace("goods >= free_from()", "goods > free_from()")
if new == old:
    sys.exit("the example is not the one expected")
with tempfile.TemporaryDirectory() as d:
    path = os.path.join(d, "quote.quod")
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(new)
    r = subprocess.run([QUOD, "diff", OLD, path, "--function", "answer"], capture_output=True, text=True, encoding="utf-8")
ok = r.returncode == 1 and EXPECTED in r.stdout
print("as expected" if ok else r.stdout + r.stderr)
sys.exit(0 if ok else 1)
