"""The rules in plain Python, written before the Quod and without looking at it: what the three languages are compared with."""

TIERS = [(9, 0), (49, 5), (99, 10), (10**9, 15)]
CLIENTS = {"Standard": 0, "Loyal": 3, "Partner": 8}
RATES = {"Normal": 200, "Middle": 100, "Reduced": 55}


def near(n, d):
    return (2 * n + d) // (2 * d)


def amount(quantity, price):
    total = done = 0
    for last, off in TIERS:
        units = max(0, min(quantity, last) - done)
        total += units * price * (100 - off)
        done = last
    return near(total, 100)


def answer(client, day, promo, lines):
    """promo: None or (Percent or Amount, value, minimum, last day); lines: (quantity, price, VAT)"""
    if len(lines) > 100:
        return "TooManyLines"
    for i, (q, p, _) in enumerate(lines):
        if not (1 <= q <= 10000 and 0 <= p <= 1000000):
            return f"WrongLine {i}"
    if promo and (promo[1] < 0 or promo[2] < 0 or promo[0] == "Percent" and promo[1] > 100):
        return "WrongCode"
    amounts = [amount(q, p) for q, p, _ in lines]
    subtotal = sum(amounts)
    if subtotal > 1000000000:
        return "TooLarge"
    client_off, asked, fate = near(subtotal * CLIENTS[client], 100), 0, "NoCode"
    if promo:
        kind, value, minimum, last = promo
        if day > last:
            fate = "Expired"
        elif subtotal < minimum:
            fate = "UnderMinimum"
        else:
            left = subtotal - client_off
            asked, fate = near(left * value, 100) if kind == "Percent" else min(value, left), "Applied"
    cap = subtotal * 20 // 100
    if client_off + asked > cap:
        fate = "Capped"
    off = min(client_off + asked, cap)
    shares, before = [], 0
    for a in amounts:
        shares.append((off * (before + a) // subtotal - off * before // subtotal) if subtotal else 0)
        before += a
    nets = [a - s for a, s in zip(amounts, shares)]
    goods = subtotal - off
    shipping = 0 if not lines or goods >= 30000 else 1500
    bases = {"Normal": shipping, "Middle": 0, "Reduced": 0}
    for net, (_, _, vat) in zip(nets, lines):
        bases[vat] += net
    vats = [near(bases[v] * RATES[v], 1000) for v in RATES]
    sums = [subtotal, client_off, fate, asked, cap, off - client_off, goods, shipping, *vats, goods + shipping + sum(vats)]
    return " ".join(map(str, sums)) + "".join(f";{a} {s} {n}" for a, s, n in zip(amounts, shares, nets))
