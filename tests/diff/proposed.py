"""An input that z3 proposes without being sure of it: QUOD=path/to/quod python tests/diff/proposed.py

offers.quod gives the customer the better of two offers; the new version always takes the one with the higher percentage.
The two bills are not the same for a few amounts of usage only: the search meets none, and z3 proposes one without being sure
that it holds. Up to 1.13.0 the answer was `not decided`, with that very input. Then the contrary: with a version that gives the
same bills, nothing may be told as a change.
"""
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
QUOD = os.path.abspath(os.environ["QUOD"])
OLD = os.path.join(HERE, "offers.quod")

with open(OLD, encoding="utf-8") as f:
    old = f.read()
AID = "min2(energy * 10 / 100, 800 * months)"
BETTER = "max2((if paperless { min2(energy * 6 / 100, 1000 * months) } else { 0 }), " + AID + ")"
VERSIONS = {"takes": old.replace(BETTER, AID), "same": old.replace("kwh / months <= 600", "kwh < 601 * months")}
if old in VERSIONS.values():
    sys.exit("offers.quod is not the one expected")


def said(*args):
    r = subprocess.run([QUOD] + list(args), capture_output=True, text=True, encoding="utf-8")
    return r.returncode, r.stdout


def result(path, args):
    words = [v[0] if isinstance(v, list) else str(v).lower() for v in args.values()]
    return said("run", path, "--function", "bill", "--", *words)[1].strip()


def bill_of(path):
    code, out = said("diff", OLD, path, "--function", "bill", "--json")
    return code, next(b for b in json.loads(out) if b["function"] == "bill")


failed = 0
with tempfile.TemporaryDirectory() as d:
    for name, text in VERSIONS.items():
        path = os.path.join(d, name + ".quod")
        with open(path, "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
        code, bill = bill_of(path)
        if name == "same":
            ok = bill["status"] in ("same", "undecided")
        else:
            # what is told is true: each program, run on the input, gives the result said
            ok = code == 1 and bill["status"] == "changes" and len(bill["examples"]) > 0 and all(
                x["changes"][0]["old"] != x["changes"][0]["new"]
                and [result(OLD, x["args"]), result(path, x["args"])] == [x["changes"][0]["old"], x["changes"][0]["new"]]
                for x in bill["examples"])
        failed += not ok
        print(("ok   " if ok else "WRONG") + " " + name + ": " + bill["status"] + ("" if ok else "\n" + json.dumps(bill, indent=2)))
sys.exit(1 if failed else 0)
