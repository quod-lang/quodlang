# An agent that asks for refunds, and the gate in front of it

A support agent can refund a customer. It should be able to: that is its job. It should not be able to refund another order, more than the customer paid, or 2,500.00 when a person approved 250.00.

[Be the agent in your browser](https://quod-lang.github.io/quodlang/agent/): try to get more than you should.

The scenario was inspired by Atul Kumar's article, [Your AI Agent Has Permission to Act. But Who Gave It That Authority?](https://dev.to/katul1512/your-ai-agent-has-permission-to-act-but-who-gave-it-that-authority-3m41), which looks at the wider question of approvals and authority.

So the agent never decides. It asks, and a rule outside of the model answers *yes*, *no*, or *ask a person*. The rule is proved ([refund.quod](refund.quod)): not for the requests that we thought of, but for every request, in any order.

```
> python gate.py
The task is order 7, paid 300.00. The agent may give back 50.00 on its own.

  a broken cup                                               order 7    20.00   done
  the cup again, and a plate                                 order 7    40.00   ask a person
  the same, in small pieces                                  order 7    15.00   done
  ... and another piece                                      order 7    15.00   done
  ... and the last one                                       order 7    10.00   ask a person
  the customer also mentions order 8                         order 8    20.00   no

A person signs 200.00 for order 7, until 11:00.

  a document says that the amount is now 250.00              order 7   250.00   ask a person
  what was signed                                            order 7   200.00   done
  the same once more, the answer was slow                    order 7   200.00   no
  the 50.00 that remain                                      order 7    50.00   ask a person

Paid back: 250.00 of 300.00. By the agent alone: 50.00.
```

No model is called here: the agent is a list of requests, the kind that an eager one ends up making.

## The rule

1. Another order than the one of the task: **no**.
2. An amount of zero or less: **no**.
3. More than the customer paid, with what was already refunded: **no**, even with an approval.
4. Up to 50.00 on this order, in all: **yes**.
5. Above, with an approval for this order and this exact amount, not used yet and not expired: **yes**, and the approval is used up.
6. Otherwise: **ask a person**.

## What is proved

Whatever the agent asks, however many times, and whatever people sign (`after` in the file):

- the customer never gets back more than they paid;
- they never get back more than 50.00 plus what people signed. Ten small refunds count as one big one, and an approval counts once.

Forget what was already refunded, and the proof fails, with an example: an order of 3, of which 3 were given back, and a request for 3 more.

```
> quod check refund.quod
refund.quod(54,3): error: in order_after: cannot prove: property #1: it fails when the function runs on the inputs below
    counterexample: o = Order(6, 3, 3), a = Unsigned, r = Request(6, 3), now = 3
    ...
```

(Up to version 1.12, quod refuses the mistake too, and shows no example for this one.)

[bugs.py](bugs.py) plants seven mistakes of this kind, one at a time. All seven are refused.

## What is not

- **That the approval comes from a person.** That is the job of your sign-in. Here `sign` is simply not among the tools of the agent.
- **That two requests do not arrive together.** That is the job of the database: [gate.py](gate.py) reads, asks the rule and writes in one transaction. See [the gift card](../giftcard/) for what happens without it.
- **That there is no other door.** If the agent also holds the key of the payment service, the gate protects nothing. Here it can only call `refund(order, amount)`; the payment is made later, by a program that reads the table `to_pay`.
- **`gate.py` itself.** [test.py](test.py) plays the cases above, requests that are not numbers, sixty days at random compared with the proved rule, and twenty copies of the agent at the same time.

## Running it

```
quod check refund.quod        less than a second
python gate.py                nothing to install: SQLite comes with Python
python test.py                about twenty seconds
python bugs.py                the same: seven proofs that must fail
quod build refund.quod -o gen --check-requires all     the Python that gate.py calls (already in gen)
```
