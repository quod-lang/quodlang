"""Call functions with values from the command line, as a person does: python tools/calls.py

Each case is a file of tests/calls, the arguments after it, the exit code, and what must be printed (the whole
standard output when the code is 0, a part of the error output otherwise). QUOD names the quod to test.
"""
import concurrent.futures, os, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
QUOD = os.path.abspath(os.environ.get("QUOD", os.path.join(ROOT, "selfhost", "rust", "target", "release", "quod" + (".exe" if os.name == "nt" else ""))))


def f(name, *values):
    return ["--function", name] + (["--"] + list(values) if values else [])


CASES = [
    ("values", f("delivery_fee", "3000"), 0, "490"),
    ("values", f("delivery_fee", "5000"), 0, "0"),
    ("values", f("answer"), 0, "42"),
    ("values", f("price", "700", "Free", "false"), 0, "700"),
    ("values", f("price", "700", "Gold", "false"), 0, "0"),
    ("values", f("upgraded", 'User("Ana Lía", Free)'), 0, 'User("Ana Lía", Gold)'),
    ("values", f("shout", "two words"), 0, '"two words!"'),
    ("values", f("shout", ""), 0, '"!"'),
    ("values", f("shout", "3000"), 0, '"3000!"'),
    ("values", f("sum", "[1, -2, 30]", "0"), 0, "29"),
    ("values", f("sum", "[]", "0"), 0, "0"),
    ("values", f("or_zero", "option.Some(-7)"), 0, "-7"),
    ("values", f("or_zero", "option.None"), 0, "0"),
    ("values", f("look", 'map_of([(1, "one"), (2, "two")])', "2"), 0, '"two"'),
    ("values", f("look", "map_of([])", "2"), 0, '""'),
    ("values", f("small", "-2147483648"), 0, "-2147483648"),
    ("values", f("swap", "(5, true)"), 0, "(true, 5)"),
    ("values", f("has", "set_of([3, 4])", "4"), 0, "true"),
    ("values", f("initial", "x"), 0, "'x'"),
    ("values", f("sum", "[123456789012345678901234567890]", "0"), 0, "123456789012345678901234567890"),
    # the mistakes of a first day
    ("values", f("delivery_fee", "-1"), 2, "'delivery_fee' does not take these values: they break requires total >= 0"),
    ("values", f("delivery_fee", "49.90"), 2, "'total' is not an int: 49.90: Quod has whole numbers only"),
    ("values", f("delivery_fee", "49,90"), 2, "Quod has whole numbers only"),
    ("values", f("delivery_fee", "abc"), 2, "'total' is not an int: abc"),
    ("values", f("delivery_fee"), 2, "'delivery_fee' takes 1 value(s), total: int: quod run"),
    ("values", f("delivery_fee", "1", "2"), 2, "-- <total>"),
    ("values", f("price", "700", "gold", "false"), 2, "'tier' is not a Tier: gold: write Free or Gold"),
    ("values", f("price", "700", "Gold", "yes"), 2, "'first' is not a bool: yes: write true or false"),
    ("values", f("price", "-1", "Gold", "true"), 2, "'total' is not a nat: -1"),
    ("values", f("upgraded", "User(Ana, Free)"), 2, "write User(name: string, tier: Tier), with a string between double quotes"),
    ("values", f("upgraded", 'User("Ana")'), 2, "'u' is not a User"),
    ("values", f("small", "2147483648"), 2, "'x' is not an i32"),
    ("values", f("sum", '["a"]', "0"), 2, "write a sequence as [1, 2]"),
    ("values", f("sum", "[1, 2", "0"), 2, "'xs' is not a seq<int>"),
    ("values", f("delivery_fee", "1 + 1"), 2, "'total' is not an int"),
    ("values", f("delivry_fee", "1"), 2, "name one of its functions with --function (delivery_fee, price,"),
    ("values", [], 2, "has no function 'main' to run"),
    # programs run as before
    ("program", ["--", "a", "b", "c"], 3, ""),
    ("program", f("shown"), 0, "shown"),
    ("program", f("double", "21"), 0, "42"),
    ("refused", f("delivery_fee", "3000"), 1, "counterexample: total = 5000"),
]


def wrong(case):
    name, args, code, text = case
    r = subprocess.run([QUOD, "run", "tests/calls/" + name + ".quod"] + args, cwd=ROOT, stdin=subprocess.DEVNULL, capture_output=True, timeout=60)
    out, err = (b.decode("utf-8", "replace").replace("\r\n", "\n") for b in (r.stdout, r.stderr))
    good = r.returncode == code and (out == text + "\n" if code == 0 else text in err and out == "" and not ("write Free or Gold" in err and "quotes" in err))
    if "-v" in sys.argv:
        print(" ".join(args), "->", r.returncode, (out or err).strip())
    return "" if good else "%s %s\n  expected %d %r\n  got %d %r %r" % (name, " ".join(args), code, text, r.returncode, out, err)


if __name__ == "__main__":
    with concurrent.futures.ThreadPoolExecutor(8) as pool:
        bad = [w for w in pool.map(wrong, CASES) if w]
    print("\n".join(bad + ["%d calls, %d wrong" % (len(CASES), len(bad))]))
    sys.exit(1 if bad else 0)
