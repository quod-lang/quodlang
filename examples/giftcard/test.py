"""The two ways of paying, then a crowd: python test.py"""
import os, random, tempfile, threading, time
import shop
from shop import card


def day(pay, amount, purchases, wait):
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "shop.db")
        shop.sell(path, amount)
        answers = shop.at_once(path, pay, purchases, wait)
        db = shop.connect(path)
        c, paid = shop.read(db), shop.payments(db)
        db.close()
    errors = [a for a in answers.values() if isinstance(a, Exception)]
    assert not errors, errors
    assert sorted(a for n, a in purchases if answers[n]) == sorted(paid)
    return c, paid


two = [("A", 4000), ("B", 4000)]

# in pieces: both tills have read the card before one of them writes, and every row of the table is still a valid card
both_have_read = threading.Barrier(2)
c, paid = day(shop.pay_in_pieces, 5000, two, both_have_read.wait)
assert card.is_card(c) and card.loaded(c) == 5000 and paid == [4000, 4000], (c, paid)

c, paid = day(shop.pay_as_a_whole, 5000, two, lambda: time.sleep(0.05))
assert c == card.Card(1000, 4000) and paid == [4000], (c, paid)

# twenty tills at once, four times: the card is the one that the proved rule gives for these payments, one after the other
for seed in range(4):
    r = random.Random(seed)
    purchases = [(f"till {k}", r.randint(1, 2000)) for k in range(20)]
    c, paid = day(shop.pay_as_a_whole, 5000, purchases, lambda: time.sleep(0.001))
    assert c == card.after(card.new_card(5000), paid) and c.spent == sum(paid) <= 5000, (seed, c, paid)
print("ok")
