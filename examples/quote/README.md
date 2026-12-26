# A business quote

Lines with quantity discounts, a discount for the client, a promo code, a cap on both, VAT at three rates, shipping: [quote.quod](quote.quod) works out what a customer pays, to the cent, and says why. The rates and the thresholds are made up. [Try it in your browser](https://quod-lang.github.io/quodlang/quote/): the page works out no price, it sends the order to these rules, compiled to WebAssembly, and shows the reason of each figure.

## The rules

1. A line has 1 to 10,000 units, at 0 to 10,000 euros. An order has at most 100 lines, and comes to ten million euros at most.
2. Units 1 to 9 are at full price, 10 to 49 have 5 % off, 50 to 99 have 10 %, the next ones 15 %. **Each rate is for its own units**, as for income tax: otherwise 50 units would cost less than 49.
3. A loyal client has 3 % off the subtotal, a partner 8 %.
4. A promo code gives a percentage, or an amount, off what is left. It has a minimum order and a last day, both included. A code that does not apply is ignored, and the quote says why.
5. Both discounts together stay under 20 % of the subtotal; over it, the code gives less.
6. The discounts are shared between the lines in proportion, since each line has its own VAT. The parts add up exactly.
7. Shipping is 15 euros, free from 300 euros of goods after discounts.
8. VAT is rounded once for each rate, not for each line. Shipping has the normal rate.

## What is proved, for every order

- **The answer is the one the rules give, and there is only one.** The program does not count as the rules do: they go unit by unit, it goes tier by tier, in one pass over the lines.
- Not a cent is lost: the parts of the lines add up to the discounts, and what is left of them to the goods.
- The discounts stay under the cap, and no line goes below zero.
- The part of a line is less than a cent away from its exact proportion.
- One unit more on a line never costs less.
- The units said to be at each rate are all the units of the line, and make its price.
- A code that is ignored changes no amount, and what is said of the code is true.

## What is not

- **That the rules are the right ones.** Free shipping from 310 euros instead of 300 is another rule, and the program follows it just as well. A person has to read the rules: they are the first half of the file, before `the calculation`.
- That adding an article never lowers the total: it can, when shipping becomes free.
- That it complies with tax law.
- That nothing overflows in C# and Rust, where `int` has 64 bits: an overflow would stop the program rather than give a wrong price, and the limits of rule 1 keep the amounts far from it.

## Checking it

```
quod check quote.quod --budget 900      about 3 minutes
python bugs.py                          17 bugs, about a minute
python test.py                          Python, C# and Rust on 20,000 orders
python test.py --web                    the WebAssembly of the page (web/build.sh first)
```

`bugs.py` plants 14 bugs that Quod refuses, and 3 changes to the rules themselves that it cannot object to. `test.py` sees those: it compares the three languages with [draft.py](draft.py), the same rules written apart in plain Python, before the Quod.

The files in `gen`, `cs/gen` and `rust/src` (but `main.rs` and `text.rs`) are generated:

```
quod build quote.quod -o gen --budget 900
quod build quote.quod --target csharp --namespace Quotes -o cs/gen --budget 900
quod build quote.quod --target rust -o rust/src --budget 900
```
