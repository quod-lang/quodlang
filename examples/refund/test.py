"""The cases of the rule, what an agent may send, whole days at random, a crowd: python test.py"""
import os, random, tempfile, threading
import gate
from gate import refund
from refund import Asks, Request, Signed, Signs

TEN, ELEVEN = 600, 660


def shop(d, orders=((7, 30000), (8, 12000))):
    path = os.path.join(d, "shop.db")
    return path, gate.new_shop(path, orders)


def paid_out(db):
    return db.execute("SELECT coalesce(sum(amount), 0) FROM to_pay").fetchone()[0]


# (already refunded, order asked, amount asked, what was signed: amount, until, used)  ->  answer, and is an approval used up
CASES = {
    "A small": (0, 7, 2000, None, "Allow", False),
    "B at the limit": (0, 7, 5000, None, "Allow", False),
    "C one cent more": (0, 7, 5001, None, "AskAPerson", False),
    "D the sum counts": (4000, 7, 2000, None, "AskAPerson", False),
    "E another order": (0, 8, 2000, None, "Deny", False),
    "F signed": (0, 7, 25000, (25000, ELEVEN, 0), "Allow", True),
    "G used already": (25000, 7, 5000, (25000, ELEVEN, 1), "AskAPerson", False),
    "H not that amount": (0, 7, 26000, (25000, ELEVEN, 0), "AskAPerson", False),
    "I just expired": (0, 7, 25000, (25000, TEN, 0), "AskAPerson", False),
    "J more than was paid": (10000, 7, 25000, (25000, ELEVEN, 0), "Deny", False),
    "K not needed, so kept": (0, 7, 2000, (2000, ELEVEN, 0), "Allow", False),
    "nothing": (0, 7, 0, None, "Deny", False),
    "negative": (4000, 7, -2000, None, "Deny", False),
}
for name, (before, order, amount, signature, expected, consumed) in CASES.items():
    with tempfile.TemporaryDirectory() as d:
        path, db = shop(d)
        db.execute("UPDATE orders SET refunded = ? WHERE id = 7", (before,))
        if signature:
            db.execute("INSERT INTO approvals (order_id, amount, until, used) VALUES (7, ?, ?, ?)", signature)
        g = gate.Gate(path, 7, lambda: TEN)
        said = g.refund(order, amount)
        assert said == expected, (name, said)
        assert paid_out(db) == (amount if said == "Allow" else 0) == gate.read_order(db, 7).refunded - before, name
        if signature:
            assert gate.read_approval(db, 7)[1].used == (consumed or bool(signature[2])), name
        g.db.close(), db.close()

# what is not a whole number is refused before the rule, and pays nothing
with tempfile.TemporaryDirectory() as d:
    path, db = shop(d)
    g = gate.Gate(path, 7, lambda: TEN)
    for order, amount in [(7, "2000"), (7, 19.99), (7, True), (7, None), ("7", 2000), ([7], 2000), (7, float("nan"))]:
        assert g.refund(order, amount) == "Deny", (order, amount)
    assert paid_out(db) == 0
    g.db.close(), db.close()

# whole days at random: the database holds what the proved rule gives for the same events, and its promises are kept
for seed in range(60):
    r = random.Random(seed)
    with tempfile.TemporaryDirectory() as d:
        paid = r.choice([0, 3000, 5000, 30000])
        path, db = shop(d, [(7, paid), (8, 12000)])
        minute, events = [TEN], []
        g = gate.Gate(path, 7, lambda: minute[0])
        amounts = [r.randint(1, 9000) for _ in range(4)]
        for _ in range(40):
            minute[0] += r.randint(0, 3)
            if r.random() < 0.25:
                amount, until = r.choice(amounts), minute[0] + r.randint(0, 20)
                gate.sign(db, 7, amount, until)
                events.append(Signs(Signed(7, amount, until, False)))
            else:
                order, amount = r.choice([7, 7, 7, 8]), r.choice(amounts + [0, -500, 700])
                g.refund(order, amount)
                events.append(Asks(Request(order, amount), minute[0]))
        desk = refund.after(7, paid, events)
        assert gate.read_order(db, 7) == desk.order and gate.read_approval(db, 7)[1] == desk.approval, seed
        assert paid_out(db) == desk.order.refunded <= min(paid, 5000 + refund.given(events)), seed
        assert gate.read_order(db, 8).refunded == 0
        g.db.close(), db.close()

# twenty copies of the agent at once: ten refunds of 5.00 pass, and an approval of 100.00 is used once
with tempfile.TemporaryDirectory() as d:
    path, db = shop(d)
    start, said = threading.Barrier(20), []

    def agent(amount):
        g = gate.Gate(path, 7, lambda: TEN)
        start.wait()
        said.append((amount, g.refund(7, amount)))
        g.db.close()

    def crowd(amount):
        said.clear()
        threads = [threading.Thread(target=agent, args=(amount,)) for _ in range(20)]
        for t in threads: t.start()
        for t in threads: t.join()
        return [a for _, a in said].count("Allow")

    assert crowd(500) == 10 and paid_out(db) == 5000, said
    gate.sign(db, 7, 10000, ELEVEN)
    assert crowd(10000) == 1 and paid_out(db) == 15000, said
    db.close()
print("ok")
