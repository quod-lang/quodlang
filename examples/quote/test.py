"""Python, C# and Rust, generated from the same quote.quod, against rules written apart in plain Python (draft.py).

    dotnet build cs -c Release; cargo build --release --manifest-path rust/Cargo.toml
    python test.py                 20000 orders
    python test.py --web           the WebAssembly of the page only (web/build.sh first; needs node)
    python test.py --python DIR    the Python of DIR only (for bugs.py)
"""
import collections, os, random, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ONLY = sys.argv[2] if sys.argv[1:2] == ["--python"] else None
sys.path.insert(0, ONLY or os.path.join(HERE, "gen"))
import draft, option
import quote as Q

CS = ["dotnet", os.path.join(HERE, "cs", "bin", "Release", "net10.0", "Quotes.dll")]
WEB = ["node", os.path.join(HERE, "web", "replay.mjs"), os.path.join(HERE, "..", "..", "site", "quote", "quote.wasm")]
RUST = [os.path.join(HERE, "rust", "target", "release", "quotes" + (".exe" if os.name == "nt" else ""))]

# the example of docs/design/devis.fr.md
EXAMPLE = ("Partner", 100, ("Percent", 15, 20000, 100), [(60, 250, "Normal"), (12, 1990, "Reduced"), (1, 4999, "Normal")])
EXPECTED = "42806 3424 Capped 5907 8561 5137 34245 0 3076 0 1038 38359;14225 2844 11381;23582 4717 18865;4999 1000 3999"


def at_random(r):
    size = r.choice([0, 1, 1, 2, 3, 5, 8, 100, 101] if r.random() < 0.1 else [1, 1, 2, 3, 4])
    top = r.choice([100, 3000, 20000, 1000000])
    lines = [(r.choice([1, 9, 10, 49, 50, 99, 100, 10000, r.randint(1, 200)]), r.randint(0, top), r.choice(list(draft.RATES))) for _ in range(size)]
    if lines and r.random() < 0.05:
        lines[r.randrange(size)] = r.choice([(0, 5, "Normal"), (10001, 5, "Middle"), (-3, 5, "Normal"), (1, -1, "Reduced"), (1, 1000001, "Normal")])
    # the thresholds themselves come up often
    subtotal = sum(draft.amount(q, p) for q, p, _ in lines)
    kind = r.choice(["Percent", "Amount"])
    value = r.choice([0, 5, 10, 15, 20, 100, r.randint(-1, 101)] if kind == "Percent" else [0, 500, 5000, 10**9, r.randint(-1, 30000)])
    promo = (kind, value, r.choice([0, subtotal, subtotal + 1, 20000, -1 if r.random() < 0.1 else 0]), r.randint(8, 12))
    return r.choice(list(draft.CLIENTS)), 10, r.choice([None, promo, promo]), lines


def written(o):
    client, day, promo, lines = o
    return f"{client} {day} {' '.join(map(str, promo)) if promo else '-'}" + "".join(f";{q} {p} {v}" for q, p, v in lines)


def python_answer(o):
    client, day, promo, lines = o
    code = option.Option__Promo_Some(Q.Promo(getattr(Q, promo[0])(promo[1]), promo[2], promo[3])) if promo else option.Option__Promo_None()
    a = Q.answer(Q.Order([Q.Line(q, p, getattr(Q, v)()) for q, p, v in lines], getattr(Q, client)(), code, day))
    if isinstance(a, Q.Refused):
        name = type(a.f0).__name__
        return f"{name} {a.f0.f0}" if name == "WrongLine" else name
    s = a.f0.sums
    figures = [s.subtotal, s.client_off, type(s.fate).__name__, s.promo_asked, s.cap, s.promo_off, s.goods, s.shipping, s.vat_normal, s.vat_middle, s.vat_reduced, s.total]
    return " ".join(map(str, figures)) + "".join(f";{r.amount} {r.share} {r.net}" for r in a.f0.rows)


def units(quantity):
    ranks = range(1, quantity + 1)
    return " ".join(str(sum(low <= n <= high for n in ranks)) for low, high in ((1, 9), (10, 49), (50, 99), (100, 10**9)))


def web_answers(text):
    out = subprocess.run(WEB, input=text, capture_output=True, text=True, check=True).stdout.splitlines()
    clients, tiers = [10 * c for c in draft.CLIENTS.values()], [10 * off for _, off in draft.TIERS]
    assert out[0] == " ".join(map(str, [*draft.RATES.values(), *clients, *tiers, 30000])), out[0]
    assert out[1] == ";".join(map(units, (1, 9, 10, 49, 50, 99, 100, 10000))), out[1]
    return out[2:]


def main():
    r = random.Random(1)
    orders = [EXAMPLE] + [at_random(r) for _ in range(20000)]
    expected = [draft.answer(*o) for o in orders]
    assert expected[0] == EXPECTED, expected[0]
    text = "\n".join(map(written, orders)) + "\n"
    web = sys.argv[1:] == ["--web"]
    said = {"the page": web_answers(text)} if web else {"Python": [python_answer(o) for o in orders]}
    for name, exe in () if ONLY or web else (("C#", CS), ("Rust", RUST)):
        said[name] = subprocess.run(exe, input=text, capture_output=True, text=True, check=True).stdout.splitlines()
    for name, answers in said.items():
        assert len(answers) == len(orders), (name, len(answers))
        for o, a, e in zip(orders, answers, expected):
            assert a == e, f"{name}\n{written(o)}\nsaid     {a}\nexpected {e}"
    seen = collections.Counter(e.split()[0] if e[0].isalpha() else e.split()[2] for e in expected)
    assert len(seen) == 9, seen
    print(f"{len(orders)} orders, the same answer from {', '.join(said)} and the draft:", dict(seen))


main()
