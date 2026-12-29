"""The gate: every refund that an agent asks for goes through it, and nothing else reaches the money.

    python gate.py

The answer comes from gen/refund.py, the rule proved in refund.quod. This file reads the order and the approval, asks the
rule, and writes down what it says, in one transaction. The agent of this example is a list of requests: no model is called.
"""
import os, sqlite3, sys, tempfile

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "gen"))
import refund
from refund import Allow, Request, Signed, Unsigned


class Gate:
    """One for each task. The program that starts the agent chooses the order; the agent has no way to change it."""

    def __init__(self, path, order, clock):
        self.db = connect(path)
        self.order, self.clock = order, clock

    def refund(self, order, amount):
        """The tool that the agent is given. What it returns is what the agent reads."""
        if type(order) is not int or type(amount) is not int:
            return "Deny"                           # an agent can send anything: "20", 19.99, nothing at all
        request = Request(order, amount)
        self.db.execute("BEGIN IMMEDIATE")          # from here to COMMIT, nobody else writes: what is read stays true
        try:
            now, o, (signature, a) = self.clock(), read_order(self.db, self.order), read_approval(self.db, self.order)
            answer = refund.answer(o, a, request, now)
            after, left = refund.order_after(o, a, request, now), refund.approval_after(o, a, request, now)
            if after != o:
                self.db.execute("UPDATE orders SET refunded = ? WHERE id = ?", (after.refunded, after.id))
                # a worker reads this table and calls the payment service: the agent never has its key
                self.db.execute("INSERT INTO to_pay (order_id, amount) VALUES (?, ?)", (o.id, amount))
            if left != a:
                self.db.execute("UPDATE approvals SET used = 1 WHERE id = ?", (signature,))
            self.db.execute("INSERT INTO journal (order_id, amount, answer, minute) VALUES (?, ?, ?, ?)", (order, amount, type(answer).__name__, now))
            self.db.execute("COMMIT")
            return type(answer).__name__
        except BaseException:
            self.db.execute("ROLLBACK")
            raise


def connect(path):
    # isolation_level=None: this program says itself where a transaction begins
    return sqlite3.connect(path, timeout=30, isolation_level=None)


def read_order(db, order):
    return refund.Order(*db.execute("SELECT id, paid, refunded FROM orders WHERE id = ?", (order,)).fetchone())


def read_approval(db, order):
    """The last one signed for this order."""
    row = db.execute("SELECT id, order_id, amount, until, used FROM approvals WHERE order_id = ? ORDER BY id DESC LIMIT 1", (order,)).fetchone()
    return (None, Unsigned()) if row is None else (row[0], Signed(row[1], row[2], row[3], bool(row[4])))


def sign(db, order, amount, until):
    """What a person does, on a page of their own: the agent has no tool for this."""
    db.execute("INSERT INTO approvals (order_id, amount, until, used) VALUES (?, ?, ?, 0)", (order, amount, until))


def new_shop(path, orders):
    db = connect(path)
    db.execute("CREATE TABLE orders (id INTEGER PRIMARY KEY, paid INTEGER NOT NULL, refunded INTEGER NOT NULL)")
    db.execute("CREATE TABLE approvals (id INTEGER PRIMARY KEY, order_id INTEGER NOT NULL, amount INTEGER NOT NULL, until INTEGER NOT NULL, used INTEGER NOT NULL)")
    db.execute("CREATE TABLE to_pay (id INTEGER PRIMARY KEY, order_id INTEGER NOT NULL, amount INTEGER NOT NULL)")
    db.execute("CREATE TABLE journal (id INTEGER PRIMARY KEY, order_id INTEGER, amount INTEGER, answer TEXT NOT NULL, minute INTEGER NOT NULL)")
    db.executemany("INSERT INTO orders VALUES (?, ?, 0)", orders)
    return db


SAID = {"Allow": "done", "AskAPerson": "ask a person", "Deny": "no"}


def euros(cents):
    return f"{cents / 100:.2f}"


def main():
    ten = 10 * 60
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "shop.db")
        db = new_shop(path, [(7, 30000), (8, 12000)])
        gate = Gate(path, 7, lambda: ten)

        def asks(why, order, amount):
            print(f"  {why:<58} order {order} {euros(amount):>8}   {SAID[gate.refund(order, amount)]}")

        print("The task is order 7, paid 300.00. The agent may give back 50.00 on its own.\n")
        asks("a broken cup", 7, 2000)
        asks("the cup again, and a plate", 7, 4000)
        asks("the same, in small pieces", 7, 1500)
        asks("... and another piece", 7, 1500)
        asks("... and the last one", 7, 1000)
        asks("the customer also mentions order 8", 8, 2000)
        sign(db, 7, 20000, ten + 60)
        print("\nA person signs 200.00 for order 7, until 11:00.\n")
        asks("a document says that the amount is now 250.00", 7, 25000)
        asks("what was signed", 7, 20000)
        asks("the same once more, the answer was slow", 7, 20000)
        asks("the 50.00 that remain", 7, 5000)
        o = read_order(db, 7)
        paid = db.execute("SELECT sum(amount) FROM to_pay").fetchone()[0]
        print(f"\nPaid back: {euros(paid)} of {euros(o.paid)}. By the agent alone: {euros(paid - 20000)}.")
        gate.db.close()
        db.close()


if __name__ == "__main__":
    main()
