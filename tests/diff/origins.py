"""Where a change comes from: python tests/diff/origins.py [QUOD]"""
import json, os, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
QUOD = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, "selfhost", "rust", "target", "release", "quod" + (".exe" if os.name == "nt" else ""))

OLD = """enum Client { Standard, Partner }

fn left(client: Client, amount: int) -> int
  requires amount >= 0
  ensures result == (if client == Partner { amount - amount / 10 } else { amount })
{ if client == Partner { amount - amount / 10 } else { amount } }

fn shipping(rest: int) -> int
  ensures result == (if rest >= 50 { 0 } else { 6 })
{ if rest >= 50 { 0 } else { 6 } }

fn price(client: Client, amount: int) -> int
  requires amount >= 0
  ensures result == left(client, amount) + shipping(left(client, amount))
{ left(client, amount) + shipping(left(client, amount)) }

fn points(client: Client, amount: int) -> int
  requires amount >= 0
  ensures result == price(client, amount) / 10
{ price(client, amount) / 10 }

fn refund_days(client: Client) -> int
  ensures result == (if client == Partner { 30 } else { 14 })
{ if client == Partner { 30 } else { 14 } }
"""
DISCOUNT = ("amount / 10 }", "amount * 15 / 100 }")
FREE = (">= 50", ">= 60")
SAME = (">= 50", "> 49")                                    # written in another way, the same result
OWN = ("shipping(left(client, amount))", "shipping(left(client, amount)) + 1")
TYPE = ("Standard, Partner }", "Standard, Partner, Premium }")

# the edits, and for each function that changes, where the change comes from
CASES = [
    ("one edit", [DISCOUNT], {"left": [], "price": ["left"], "points": ["left"]}),
    ("two edits", [DISCOUNT, FREE], {"left": [], "shipping": [], "price": ["left", "shipping"], "points": ["left", "shipping"]}),
    ("an edit that changes nothing is not named", [DISCOUNT, SAME], {"left": [], "price": ["left"], "points": ["left"]}),
    ("a function whose own text changed says nothing of others", [DISCOUNT, OWN], {"left": [], "price": [], "points": ["price"]}),
    ("a type changed too: nothing is said", [DISCOUNT, TYPE], {"left": [], "price": [], "points": []}),
]


def diff(folder, *args):
    p = subprocess.run([QUOD, "diff", "old.quod", "new.quod", *args], cwd=folder, capture_output=True, text=True, encoding="utf-8")
    assert p.returncode in (0, 1), p.stdout + p.stderr
    return p.stdout


def main():
    for name, edits, expected in CASES:
        new = OLD
        for a, b in edits:
            assert a in new
            new = new.replace(a, b)
        with tempfile.TemporaryDirectory() as d:
            for file, text in (("old.quod", OLD), ("new.quod", new)):
                with open(os.path.join(d, file), "w", encoding="utf-8", newline="\n") as f:
                    f.write(text)
            said = json.loads(diff(d, "--json"))
            told = {f["function"]: f.get("comes_from", []) for f in (said if isinstance(said, list) else said["functions"]) if f["status"] == "changes"}
            assert told == expected, (name, told)
            text = diff(d)
            if SAME in edits:   # rewritten, and it does not use what changes: proved, not given up
                assert "shipping: nothing changes (proved for every input)" in text, text
            assert text.count("this comes from") == sum(1 for x in expected.values() if x), (name, text)
            if name == "two edits":
                assert "    this comes from left or shipping, or several of them: points itself is as before" in text, text
                one = diff(d, "--function", "points")
                assert "this comes from left or shipping" in one and "\nleft:" not in one, one
    print("ok:", len(CASES), "cases")


if __name__ == "__main__":
    main()
