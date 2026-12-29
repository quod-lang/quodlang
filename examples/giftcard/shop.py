"""Two tills, one gift card of 50 euros, a purchase of 40 at each, at the same time.

    python shop.py

The rule is the same in both cases, proved: gen/card.py, from card.quod. What changes is what the database does between the
moment a till reads the card and the moment it writes it back.
"""
import os, sqlite3, sys, tempfile, threading, time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "gen"))
import card


def connect(path):
    # isolation_level=None: this program says itself where a transaction begins
    return sqlite3.connect(path, timeout=30, isolation_level=None)


def sell(path, amount):
    c = card.new_card(amount)
    db = connect(path)
    db.execute("CREATE TABLE card (balance INTEGER NOT NULL, spent INTEGER NOT NULL)")
    db.execute("CREATE TABLE payment (id INTEGER PRIMARY KEY, till TEXT NOT NULL, amount INTEGER NOT NULL)")
    db.execute("INSERT INTO card VALUES (?, ?)", (c.balance, c.spent))
    db.close()


def read(db):
    return card.Card(*db.execute("SELECT balance, spent FROM card").fetchone())


def pay_in_pieces(db, till, amount, wait):
    before = read(db)
    wait()                                   # the network, the receipt, a customer who looks for their bag
    if not card.accepts(before, amount):
        return False
    after = card.pay(before, amount)
    db.execute("UPDATE card SET balance = ?, spent = ?", (after.balance, after.spent))
    db.execute("INSERT INTO payment (till, amount) VALUES (?, ?)", (till, amount))
    return True


def pay_as_a_whole(db, till, amount, wait):
    db.execute("BEGIN IMMEDIATE")            # from here to COMMIT, no other till writes: what is read stays true
    try:
        accepted = pay_in_pieces(db, till, amount, wait)
        db.execute("COMMIT")
        return accepted
    except BaseException:
        db.execute("ROLLBACK")
        raise


def at_once(path, pay, purchases, wait):
    """Each purchase at its own till, all started together. What each till answered."""
    start, answers = threading.Barrier(len(purchases)), {}

    def till(name, amount):
        db = connect(path)
        start.wait()
        try:
            answers[name] = pay(db, name, amount, wait)
        except sqlite3.Error as e:
            answers[name] = e
        db.close()

    threads = [threading.Thread(target=till, args=p) for p in purchases]
    for t in threads: t.start()
    for t in threads: t.join()
    return answers


def payments(db):
    return [a for a, in db.execute("SELECT amount FROM payment ORDER BY id")]


def euros(cents):
    return f"{cents / 100:.2f}"


def show(title, pay):
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "shop.db")
        sell(path, 5000)
        answers = at_once(path, pay, [("till A", 4000), ("till B", 4000)], lambda: time.sleep(0.3))
        db = connect(path)
        c, paid = read(db), sum(payments(db))
        db.close()
    print(title)
    for name, ok in sorted(answers.items()):
        print(f"  {name}: 40.00 {ok if isinstance(ok, Exception) else 'accepted' if ok else 'refused'}")
    print(f"  the card says   {euros(c.balance)} left, {euros(c.spent)} spent")
    print(f"  the tills say   {euros(paid)} spent, on a card of {euros(card.loaded(c))}\n")


if __name__ == "__main__":
    show("In pieces: read, then write", pay_in_pieces)
    show("As a whole: one transaction", pay_as_a_whole)
