"""How a program reaches a counterexample: QUOD=path/to/quod python tests/story/run.py

card: two tills read one gift card, then take money from what they read. events: the same with one function and an enum, and
nothing that keeps a till from paying twice. stock: the code is right and the contract too weak. no_start: nothing makes a Shop.
"""
import json
import os
import subprocess

QUOD = os.path.abspath(os.environ["QUOD"])
HERE = os.path.dirname(os.path.abspath(__file__))


def check(name, *options):
    r = subprocess.run([QUOD, "check", name + ".quod", *options], cwd=HERE, capture_output=True, text=True, encoding="utf-8")
    return r.stdout + r.stderr


def refused(name):
    return [d for d in json.loads(check(name, "--json")) if d["status"] == "refuted"]


def calls(name):
    return [[s["call"] for s in d["story"]] for d in refused(name) if "story" in d]


assert [len(c) for c in calls("card")] == [5], calls("card")
card = calls("card")[0]
assert card[0] == "new_card()" and sorted(card[1:3]) == ["look(A)", "look(B)"] and all(c.startswith("pay(") for c in card[3:]), card
assert card[3][4] != card[4][4], card
assert "it can happen, in 4 steps:" in check("card")

assert [len(c) for c in calls("events")] == [4], calls("events")

[stock] = refused("stock")
assert "story" not in stock and "no story leads there" in stock["noStory"] and "starting from delivery" in stock["noStory"], stock
assert "no story leads there" in check("stock")
assert refused("stock_fixed") == [] and "story" not in check("stock_fixed")

[alone] = refused("no_start")
assert "a story needs a start" in alone["noStory"], alone
print("story: ok")
