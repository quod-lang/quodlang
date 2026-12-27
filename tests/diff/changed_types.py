"""`quod diff` when a type changes: QUOD=path/to/quod python tests/diff/changed_types.py [NAME]

Each case is an old program, the replacements that make the new one, the exit code, the lines that the answer must
hold, and what it must not say. Several are traps: a rule that reads the same in the two files and does not say the
same, because a value of the type is no longer the same thing.
"""
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
QUOD = os.path.abspath(os.environ["QUOD"])

with open(os.path.join(HERE, "old.quod"), encoding="utf-8") as f:
    QUOTE = f.read()
PREMIUM = ("Loyal, Partner }", "Loyal, Partner, Premium }")
RATE = "Loyal => 3, Partner => 8 }"
OLD_ONLY = "nothing changes for the inputs that the old version accepts (proved)"

ORDER = """struct Order { id: int, goods: nat }
"""
EXPRESS = ("goods: nat }", "goods: nat, express: bool }")
SHAPE = """enum Shape { Dot, Line(nat) }
fn size(s: Shape) -> nat { match s { Dot => 0, Line(n) => n } }
"""
BOX = ("Line(nat) }", "Line(nat), Box(nat, nat) }")
SIZE = ("Line(n) => n }", "Line(n) => n, Box(a, b) => a * b }")
SUM = """enum V { A, B }
fn rate(v: V) -> int { match v { A => 1, B => 2 } }
fn total(vs: seq<V>, k: nat) -> int requires k <= len(vs) decreases k { if k == 0 { 0 } else { total(vs, k - 1) + rate(vs[k - 1]) } }
fn f(vs: seq<V>) -> int ensures result == total(vs, len(vs)) { total(vs, len(vs)) }
"""

# name: old program, replacements, exit code, what is said, what is not
CASES = {
    "case": (QUOTE, [PREMIUM, (RATE, "Loyal => 3, Partner => 8, Premium => 12 }")], 1,
             ["the type Client has a new case: Premium", "price: " + OLD_ONLY, "new: Premium has no old result to compare with"], []),
    "case_slip": (QUOTE, [PREMIUM, (RATE, "Loyal => 3, _ => 12 }")], 1, ["price: the result changes only when o.client is Partner (proved)"], []),
    "field": (QUOTE, [("goods: nat, day: int }", "goods: nat, day: int, express: bool }"),
                      ("shipping_on(left_of(o)), left_of(o) + shipping_on(left_of(o)))", "shipping_for(o), left_of(o) + shipping_for(o))"),
                      ("let s = shipping_on(left);", "let s = shipping_for(o);"),
                      ("fn price(", "fn shipping_for(o: Order) -> int { shipping_on(left_of(o)) + (if o.express { 10 } else { 0 }) }\n\nfn price(")], 1,
              ["price: the result changes when o.express, and only then (proved)", "total is 10 higher there, always (proved)"], []),
    "result_field": (QUOTE, [("shipping: int, total: int }", "shipping: int, points: int, total: int }"),
                             ("shipping_on(left_of(o)), left_of(o) +", "shipping_on(left_of(o)), left_of(o) / 10, left_of(o) +"),
                             ("left, s, left + s)", "left, s, left / 10, left + s)")], 1,
                     ["price: nothing changes in the fields that the old version has (proved)", "new: points has no old value to compare with"], []),
    # the same text, and `==` no longer compares the same thing: 1 == 1 but for the new field
    "equality": (ORDER + "fn same(a: Order, b: Order) -> bool ensures result == (a == b) { a == b }", [EXPRESS], 1,
                 ["same: not compared: it compares whole values of the type Order, which has a new field"], ["nothing changes"]),
    "equality_deep": (ORDER + "fn eq(a: seq<Order>, b: seq<Order>) -> bool { a == b }\nfn n(a: seq<Order>, b: seq<Order>) -> int ensures result == (if eq(a, b) { 1 } else { 0 }) { if eq(a, b) { 1 } else { 0 } }",
                      [EXPRESS], 1, ["n: not compared: it compares whole values"], ["nothing changes"]),
    "generic": (ORDER + "fn has<T>(xs: seq<T>, x: T, k: nat) -> bool decreases len(xs) - k { k < len(xs) && (xs[k] == x || has(xs, x, k + 1)) }\nfn n(xs: seq<Order>, x: Order) -> bool ensures result == has(xs, x, 0) { has(xs, x, 0) }",
                [EXPRESS], 1, ["n: not compared: it compares whole values"], ["nothing changes"]),
    "in_set": (ORDER + "fn n(xs: set<Order>) -> nat ensures result == len(xs) { len(xs) }", [EXPRESS], 1, ["n: not compared: it keeps whole values"], ["nothing changes"]),
    "two_clauses": (ORDER + "fn a(o: Order) -> Order { Order(o.id, o.goods) }\nfn f(o: Order) -> Order ensures result == a(o) ensures result == o { o }",
                    [EXPRESS, ("Order(o.id, o.goods)", "Order(o.id, o.goods, o.express)"), ("ensures result == a(o) ensures result == o { o }", "ensures result == Order(o.id + 1, o.goods, true) { Order(o.id + 1, o.goods, true) }")], 1,
                    ["f: not compared: it compares whole values"], ["f: nothing changes"]),
    # the text of the rule does not change, its new case falls under `_`
    "under_all": ("enum C { A, B }\nfn f(c: C) -> int ensures result == (match c { A => 1, _ => 2 }) { match c { A => 1, _ => 2 } }", [("A, B }", "A, B, D }")], 1,
                  ["f: nothing changes for the inputs that the old version accepts (the contract is the same)", "new: D has no old result"], []),
    "with_fields": (SHAPE + "fn f(s: Shape) -> nat ensures result == size(s) + 1 { size(s) + 1 }", [BOX, SIZE], 1, ["f: " + OLD_ONLY, "new: Box has no old result"], []),
    "in_seq": (SHAPE + "fn f(xs: seq<Shape>) -> nat ensures result == (if len(xs) > 0 { size(xs[0]) } else { 0 }) { if len(xs) > 0 { size(xs[0]) } else { 0 } }", [BOX, SIZE], 1,
               ["f: " + OLD_ONLY], []),
    "in_map": (SHAPE + "fn f(m: map<int, Shape>) -> nat ensures result == (if 0 in m { size(m[0]) } else { 0 }) { if 0 in m { size(m[0]) } else { 0 } }", [BOX, SIZE], 1,
               ["f: not compared: a type with a new case is in a map"], []),
    "in_option": ("import option\n" + SHAPE + "fn f(s: option.Option<Shape>) -> nat ensures result == (match s { None => 0, Some(x) => size(x) }) { match s { None => 0, Some(x) => size(x) } }", [BOX, SIZE], 1,
                  ["f: " + OLD_ONLY], []),
    "recursive": ("enum T { Leaf(int), Node(seq<T>) }\nfn f(t: T) -> bool ensures result == (match t { Leaf(_) => true, _ => false }) { match t { Leaf(_) => true, _ => false } }",
                  [("Node(seq<T>) }", "Node(seq<T>), Empty }"), ("Leaf(_) => true", "Leaf(n) => n > 0")], 1, ["f: not compared: a type with a new case is in a map, a set or a recursive type"], ["f: nothing changes"]),
    # the new version asks its own rule about the new case, for an input that the old one accepts
    "made_inside": ("enum C { A, B }\nfn rate(c: C) -> int { match c { A => 1, B => 2 } }\nfn f(c: C, vip: bool) -> int ensures result == rate(c) { rate(c) }",
                    [("A, B }", "A, B, D }"), ("B => 2 }", "B => 2, D => 9 }"), ("result == rate(c) { rate(c) }", "result == rate(if vip { D } else { c }) { rate(if vip { D } else { c }) }")], 1,
                    ["f: the result changes when vip, and only then (proved)"], ["f: nothing changes"]),
    # `P(o.a, o.b)` reads the same and no longer builds the same value
    "moved": ("struct P { a: int, b: int }\nfn f(x: int, y: int) -> P ensures result == P(x, y) { P(x, y) }", [("a: int, b: int", "b: int, a: int")], 1,
              ["the type P has its fields in another order: they are compared by their names", "f: the result changes", "b       100  ->  25"], ["nothing changes"]),
    "moved_match": ("struct P { a: int, b: int }\nfn f(p: P) -> int ensures result == (match p { P(x, _) => x }) { match p { P(x, _) => x } }", [("a: int, b: int", "b: int, a: int")], 1,
                    ["f: the result changes", "result  3  ->  2"], ["nothing changes"]),
    "gone_case": ("enum C { A, B, D }\nfn f(c: C) -> int ensures result == (match c { A => 1, _ => 2 }) { match c { A => 1, _ => 2 } }\nfn g(x: int) -> int ensures result == x + 1 { x + 1 }",
                  [("A, B, D }", "A, B }"), ("x + 1 { x + 1 }", "x + 2 { x + 2 }")], 1,
                  ["the type C is not compared: its case D is gone", "f: not compared: it uses the type C: its case D is gone", "g: the result changes for every input (proved)"], []),
    "other_type": (ORDER + "fn f(o: Order) -> int ensures result == o.goods { o.goods }", [("goods: nat", "goods: int")], 1, ["f: not compared: it uses the type Order: its field goods has another type"], []),
    "renamed": ("enum C { A, B }\nfn f(c: C) -> int ensures result == (match c { A => 1, B => 2 }) { match c { A => 1, B => 2 } }", [("enum C {", "enum K {"), ("c: C)", "c: K)")], 1,
                ["f: not compared: it uses the type C: it is gone, and A means something else"], []),
    "statements": (SHAPE + "fn f(s: Shape) -> nat ensures result == size(s) { match s { Dot => { return 0; } Line(n) => { let k = n; return k; } } }",
                   [BOX, SIZE, ("Line(n) => { let k = n; return k; } }", "Line(n) => { let k = n; return k; } Box(a, b) => { return a * b; } }")], 1, ["f: " + OLD_ONLY], []),
    "unused_field": (ORDER + "fn f(o: Order) -> int ensures result == o.goods + 1 { o.goods + 1 }", [EXPRESS, ("ensures result == o.goods + 1", "ensures result == 1 + o.goods")], 0,
                     ["the type Order has a new field: express", "f: nothing changes (proved for every input)"], []),
    # a rule that reads the same, over a sequence: proved from the small rule that was written again
    "through_rules": (SUM, [("A, B }", "A, B, D }"), ("B => 2 }", "B => 2, D => 9 }")], 1, ["f: " + OLD_ONLY, "rate: " + OLD_ONLY], ["not decided"]),
    "through_rules_same_types": (SUM, [("A => 1, B => 2 }", "B => 1 + 1, A => 1 }")], 0, ["f: nothing changes (proved for every input)"], ["not decided"]),
    "through_rules_slip": (SUM, [("A, B }", "A, B, D }"), ("A => 1, B => 2 }", "A => 1, _ => 9 }")], 1, ["f: the result changes", "rate: the result changes when v is B, and only then (proved)"], ["nothing changes"]),
    # the library of the two versions, in a module
    "module": ("import shop\nfn f(c: shop.C) -> int ensures result == shop.rate(c) { shop.rate(c) }", [], 1,
               ["the type shop.C has a new case: D", "f: the result changes", "shop.rate: the result changes when c is B, and only then (proved)", "new: D has no old result"], []),
}
MODULE = ("enum C { A, B }\nfn rate(c: C) -> int ensures result == (match c { A => 1, B => 2 }) { match c { A => 1, B => 2 } }\n",
          "enum C { A, B, D }\nfn rate(c: C) -> int ensures result == (match c { A => 1, _ => 9 }) { match c { A => 1, _ => 9 } }\n")


def one(name):
    old, changes, code, said, unsaid = CASES[name]
    new = old
    for a, b in changes:
        if a not in new:
            return [f"{name}: the case has nothing to replace: {a}"]
        new = new.replace(a, b)
    with tempfile.TemporaryDirectory() as d:
        paths = []
        for v, (text, module) in enumerate(((old, MODULE[0]), (new, MODULE[1]))):
            os.mkdir(os.path.join(d, str(v)))
            paths.append(os.path.join(d, str(v), "rules.quod"))
            for path, t in ((paths[-1], text), (os.path.join(d, str(v), "shop.quod"), module)):
                with open(path, "w", encoding="utf-8", newline="\n") as f:
                    f.write(t)
        r = subprocess.run([QUOD, "diff", *paths], capture_output=True, text=True, encoding="utf-8")
    missing = [s for s in said if s not in r.stdout] + ["(not) " + s for s in unsaid if s in r.stdout]
    return [f"{name}: exit {r.returncode}, not {code}; missing: {missing}\n{r.stdout}{r.stderr}"] if missing or r.returncode != code else []


names = sys.argv[1:] or list(CASES)
with ThreadPoolExecutor(6) as pool:
    failed = [w for ws in pool.map(one, names) for w in ws]
print("\n".join(failed) or f"{len(names)} changes of types: as expected")
sys.exit(1 if failed else 0)
