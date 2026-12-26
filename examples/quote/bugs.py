"""Plants a bug in quote.quod, one at a time.

The first list: quod refuses the program. The second: a rule itself is changed, the program then follows the new rule, and no
proof can object. Rules written apart (draft.py), or a person who reads the rule, can.
"""
import concurrent.futures as cf, os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))

# (what is wrong, the text, its replacement, the function that no longer holds)
REFUSED = [
    ("the units from the 10th to the 49th are miscounted", "else if q <= 49 { 950 * q + 450 } else if q <= 99 { 900 * q + 2900 } else { 850 * q + 7850 };", "else if q <= 49 { 950 * q + 400 } else if q <= 99 { 900 * q + 2900 } else { 850 * q + 7850 };", "amount_of"),
    ("the part of a line forgets those before it", "    before = now;\n", "", "shared"),
    ("a line keeps its price before the discounts", "let left = m - taken;", "let left = m;", "shared"),
    ("the lines at 10 % count as 5.5 %", "Middle => { middle = middle + left; }", "Middle => { reduced = reduced + left; }", "shared"),
    ("there is no VAT on shipping", "vat_on(Normal, s.normal + shipping)", "vat_on(Normal, s.normal)", "price"),
    ("shipping is not in the total", "let total = goods + shipping + normal", "let total = goods + normal", "price"),
    ("a wrong code is let through", "  if !is_code(o.promo) { return Refused(WrongCode); }\n", "", "answer"),
    ("the wrong line is said to be the next one", "Refused(WrongLine(wrong))", "Refused(WrongLine(wrong + 1))", "answer"),
    ("the last line is not added", "  while k < len(lines)\n    invariant k <= len(lines) && acc == gross(lines, k)\n    decreases", "  while k + 1 < len(lines)\n    invariant k <= len(lines) && acc == gross(lines, k)\n    decreases", "add_up"),
    # in the rules, against what must hold of them
    ("50 units cost less than 49", "weight(quantity - 1) + 1000 - unit_rate(quantity)", "quantity * (1000 - unit_rate(quantity))", "more_never_costs_less"),
    ("the cap is forgotten", "{ if is_over(o, subtotal) { cap_on(subtotal) - client_part(o, subtotal) } else { code_gives(o, subtotal) } }", "{ code_gives(o, subtotal) }", "discounts_hold"),
    ("the parts of the lines are rounded each on its own", "{ due(lines, off, k + 1) - due(lines, off, k) }", "{ part(off, amount(lines[k]), gross(lines, len(lines))) }", "sums_so_far"),
    ("an expired code still gives its discount", "Some(x) => day > x.last_day || subtotal < x.minimum }", "Some(x) => subtotal < x.minimum }", "fate_is_true"),
    ("the minimum, just reached, is not enough", "Some(x) => day > x.last_day || subtotal < x.minimum }", "Some(x) => day > x.last_day || subtotal <= x.minimum }", "fate_is_true"),
]

NOT_SEEN = [
    ("shipping is free from 310 euros", "-> nat { 30000 }", "-> nat { 31000 }", "price"),
    ("a loyal client has 5 %", "Loyal => 30", "Loyal => 50", "price"),
    ("the code is counted before the discount of the client", "asked(o.promo, o.day, subtotal, subtotal - client_part(o, subtotal))", "asked(o.promo, o.day, subtotal, subtotal)", "price"),
]


def planted(old, new, folder):
    with open(os.path.join(HERE, "quote.quod"), encoding="utf-8") as f:
        text = f.read()
    assert text.count(old) == 1, (text.count(old), old)
    path = os.path.join(folder, "quote.quod")
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(text.replace(old, new))
    return path


def quod(*args):
    r = subprocess.run(["quod", *args], capture_output=True, text=True, encoding="utf-8")
    return r.stdout + r.stderr


def refused(bug):
    what, old, new, function = bug
    with tempfile.TemporaryDirectory() as folder:
        said = quod("check", planted(old, new, folder), "--function", function, "--budget", "60")
    return "rejected:" in said and "not attempted" not in said, f"refused by {function}: {what}", said


def not_seen(bug):
    what, old, new, function = bug
    with tempfile.TemporaryDirectory() as folder:
        path, gen = planted(old, new, folder), os.path.join(folder, "gen")
        said = quod("check", path, "--function", function, "--budget", "100") + quod("build", path, "--skip-proofs", "-o", gen)
        test = subprocess.run([sys.executable, os.path.join(HERE, "test.py"), "--python", gen], capture_output=True, text=True)
    return "verified:" in said and "AssertionError" in test.stderr, f"proved all the same, seen by test.py: {what}", said + test.stderr


def main():
    with cf.ThreadPoolExecutor(6) as pool:
        results = list(pool.map(refused, REFUSED)) + list(pool.map(not_seen, NOT_SEEN))
    for right, line, said in results:
        print("ok " if right else "NO ", line)
        if not right:
            print(said[:1500])
    sys.exit(any(not right for right, _, _ in results))


main()
