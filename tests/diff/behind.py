"""The contract changed and the code did not follow: QUOD=path/to/quod python tests/diff/behind.py

A full refund goes from 14 days to 10 in the contract only. The contracts are compared, so the change is told, with the
results that the contracts state; quod check is the one to say that the code breaks its contract.
"""
import os
import subprocess
import sys
import tempfile

QUOD = os.path.abspath(os.environ["QUOD"])
IFS = """fn refund(paid: int, days: int) -> int
  requires paid >= 0 && days >= 0
  ensures result == if days <= %s { paid } else { if days <= 30 { paid / 2 } else { 0 } }
{
  if days <= 14 { paid } else { if days <= 30 { paid / 2 } else { 0 } }
}
"""
CLAUSES = """fn is_free(days: int) -> bool
  requires days >= 0
  ensures days <= %s ==> result
  ensures days > %s ==> !result
{
  days <= 14
}

fn refund(paid: int, days: int) -> int
  requires paid >= 0 && days >= 0
  ensures days <= %s ==> result == paid
  ensures days > %s ==> result == paid / 2
{
  if days <= 14 { paid } else { paid / 2 }
}
"""


def diff(d, old, new):
    for name, text in (("old.quod", old), ("new.quod", new)):
        with open(os.path.join(d, name), "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
    r = subprocess.run([QUOD, "diff", "old.quod", "new.quod", "--function", "refund"], cwd=d, capture_output=True, text=True, encoding="utf-8")
    return r.returncode, r.stdout + r.stderr


ok = True
with tempfile.TemporaryDirectory() as d:
    for old, new in ((IFS % 14, IFS % 10), (CLAUSES % (14, 14, 14, 14), CLAUSES % (10, 10, 10, 10))):
        code, said = diff(d, old, new)
        if code != 1 or "refund: the result changes" not in said or "->" not in said:
            ok = False
            print(said)
print("as expected" if ok else "NOT as expected")
sys.exit(0 if ok else 1)
