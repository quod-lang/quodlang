# A gift card, two tills and a database

[Play it in your browser](https://quod-lang.github.io/quodlang/two-payments/): you decide which till moves first.

One gift card with 50 euros on it. Two tills, a purchase of 40 at each, at the same time. The rule of the card is proved ([card.quod](card.quod), 36 lines). Is that enough?

```
> python shop.py

In pieces: read, then write
  till A: 40.00 accepted
  till B: 40.00 accepted
  the card says   10.00 left, 40.00 spent
  the tills say   80.00 spent, on a card of 50.00

As a whole: one transaction
  till A: 40.00 accepted
  till B: 40.00 refused
  the card says   10.00 left, 40.00 spent
  the tills say   40.00 spent, on a card of 50.00
```

The till that is refused may be either one. **The rule is the same in both cases, and it is never broken**: each till applied it correctly to the card that it had read. In the first case, the card had changed in between. The card in the database looks fine, too: 10 euros left is a perfectly good balance, and a `CHECK (balance >= 0)` would have found nothing to say.

## Who answers for what

| | |
|---|---|
| **Quodlang proves** | that a payment never overdraws a card and never loses a cent, for every card and every amount, and that this stays true after any number of payments, in any order (`after`) |
| **The database guarantees** | that the payments do happen one after the other: nobody writes between the moment a till reads the card and the moment it writes it back |
| **You connect the two** | the read, the proved function and the write go in the same transaction |

Here that is one line of [shop.py](shop.py), and the `COMMIT` that goes with it:

```python
db.execute("BEGIN IMMEDIATE")
```

## With your database

- **SQLite.** `BEGIN IMMEDIATE` makes the second till wait. With a plain `BEGIN`, nothing is sold twice either, but one of the two tills gets the error `database is locked` and has to try again.
- **PostgreSQL, MySQL and others.** A transaction alone is often not enough: at the usual isolation levels, two of them can read the same card. Lock the row as you read it (`SELECT ... FOR UPDATE`), or ask for `SERIALIZABLE` and try again when the database refuses. This example runs on SQLite only.

## What is not proved

- `shop.py`: the SQL, the transaction, the threads. [test.py](test.py) runs them, with twenty tills at once, and compares the card with what the proved rule gives for the same payments.
- That the two halves are connected as they should be. Quodlang takes each call as happening as a whole; it cannot see that a program reads the card too early.

If the reading and the paying are two separate events in your program, write them as two functions, and Quodlang tells you how that goes wrong: see [the two tills in the tests](../../tests/story/card.quod) (new in 1.12).

## Running it

```
quod check card.quod          less than a second
quod build card.quod -o gen   the Python that shop.py calls (already in gen)
python shop.py                nothing to install: SQLite comes with Python
python test.py                a few seconds
```
