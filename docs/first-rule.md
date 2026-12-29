# Your first rule in Quod

*English · [Français](first-rule.fr.md)*

Ten minutes, one small business rule: *delivery is free from €50; below that, it costs €4.90*. You will see Quod refuse a
promise that is too vague, then find a mistake at the edge of the rule, then give you a Python function.

No need to install anything for the first three steps: each program opens in the browser, ready to check.

## 1. Say what you want, too vaguely

Quod has whole numbers and no decimals, so **count money in cents**: €50 is `5000`, €4.90 is `490`. Nothing is lost
to rounding.

```rust
// Amounts are in cents: 5000 is 50.00 euros.
fn delivery_fee(total: int) -> int
  requires total >= 0
  ensures result >= 0
{
  if total >= 5000 { 0 } else { 490 }
}
```

- `requires` is what the caller must respect: an order total is never negative.
- `ensures` is what the function promises. `result` is the value it returns.
- Between the braces is the code. The last expression is the result.

**[Check it in the browser](https://quod-lang.github.io/quodlang/playground/#code=RY3BCsIwEETv-Yo56sE2Bz1YsOCXSNEJBGKC2Y0gpf_uth48LDPzdofte1yfpWUVTJWIGXdaGHDy3iOKaWeGrRbpXMh4MMU36-cWyJ0WndJgLd3jMK7qgMpXi5WCbYvxAm-UWdoKbVrSH52Nx_C_237O8FjAJDR7PFtwi_sC)**: the code is right, and Quod refuses it.

```
error: in delivery_fee: the contract accepts two different results for the same input: add ensures clauses until only the intended result is allowed, or declare the freedom with 'loose'
    witness: total = 0, result_a = 1, result_b = 0
```

"The fee is not negative" is true, and says almost nothing: for an order of 0, a fee of 1 cent and a fee of 0 would both
keep that promise. Someone who reads only the promise does not know the rule.

## 2. Say it completely

Replace that promise with the rule itself. `==>` reads "then":

```rust
// Amounts are in cents: 5000 is 50.00 euros.
fn delivery_fee(total: int) -> int
  requires total >= 0
  ensures total >= 5000 ==> result == 0
  ensures total < 5000 ==> result == 490
{
  if total >= 5000 { 0 } else { 490 }
}
```

**[Check it in the browser](https://quod-lang.github.io/quodlang/playground/#code=bY2xDsIwDET3fMWNMNB6gIGKVOJLUAWOFCkkIk4qoSr_jukG6nTn8_O573F9phqLYMoMH3FnHQaciAheVDs1XHOSzriIBwc_c37fHPOupDKFQa_KHofxqwbI_Ko-s2DdYrQgTTlK_QnXB9aOyksNRe0Gd9nCjmcyi6Le_bUtIDRwEFarFJpp5gM)**:

```
verified: 2 proof obligation(s) proved; 1 of 1 contract(s) determine their result; how the contracts are stated: 1 by properties
```

This is not a set of tests that passed. It holds for every order total.

## 3. Make a mistake

Write `>` instead of `>=` in the code, and leave the promise as it is: `if total > 5000 { 0 } else { 490 }`.

**[Check it in the browser](https://quod-lang.github.io/quodlang/playground/#code=bY3BCgIxDETv_Yo56sHdHPTgYhf8Elk0hUJtsWkFWfrvxhUPwp5mMnmZ9D3O91RjEUyZ4SOurMOAAxHBi2qnhmtO0hkXcePgn5xfF8e8KalMYdCrssVu_KgBMj-qzyxYthgtSFOOUv_C5YG1o_JSQ1G7wp3WsP2RzKyod7-2LzWD0MBBWK1CaKaZNw)**:

```
error: in delivery_fee: cannot prove: postcondition (ensures #1): it fails when the function runs on the inputs below
    counterexample: total = 5000
```

An order of exactly €50 would have paid for delivery. Quod names the broken promise (`ensures #1`, the first one) and gives
the order that breaks it.

## 4. Use it in your code

With Python on your machine, `pip install quodlang` gives you the `quod` command, with Z3 inside. Save the program of step 2 as
`delivery.quod`, open a terminal in its folder, and run:

```
quod check delivery.quod
quod examples delivery.quod
quod run delivery.quod --function delivery_fee -- 3000
quod build delivery.quod --target python
```

In VS Code, the [extension](https://marketplace.visualstudio.com/items?itemName=quod-lang.quodlang) checks the program each time you save it, with nothing else to install.

Without Python, [download Quod](https://github.com/quod-lang/quodlang/releases/latest), unpack it, and work in that folder: write `./quod` instead of `quod` (`.\quod` in PowerShell). On macOS, first run `xattr -d com.apple.quarantine quod z3`.

`examples` shows the rule as results, which is the easiest way to see whether it is the one you wanted:

```
    total = 5000  ->  0      at the edge of total >= 5000
    total = 0     ->  490    at the edge of total >= 0
    total = 5001  ->  0
    total = 4999  ->  490
```

`run` calls your function with the values after `--`, one per parameter, and prints `490` here. Try yours: `5000`, `-1`, `49.90`.

`build` writes `delivery.py`, an ordinary module:

```python
from delivery import delivery_fee

print(delivery_fee(3000))  # 490
print(delivery_fee(5000))  # 0
```

`--target csharp` and `--target rust` write the same function for those languages.

## If Quod says no

| You wrote | What to do |
|---|---|
| `float`, or `4.90` | Count in the smallest unit: cents for money, minutes for time. |
| 15% of an amount | `total * 15 / 100`. For amounts that are not negative, `/` drops the remainder: if your rule rounds another way, say so in the promise. |
| `total >= 5000 => ...` | "Then" is written `==>`. |
| `fee += 1000` | `fee = fee + 1000`, with `fee` declared by `let mut fee = ...`. |
| Code that looks right, and a promise that "cannot be proved" | Follow your code by hand with the values of the counterexample, and compare with the promise: one of the two is not what you meant. |
| "the contract contradicts itself" | Your code is not at fault: two promises cannot both hold. "Free for members" and "€4.90 below €50" conflict for a member who orders for €30. Say which one wins: `!member && total < 5000 ==> result == 490`. |

## Next

- **Let an agent write it.** With the [plugin for Claude Code](../plugins/quod/README.md), or [another agent](mcp.md), describe
  your rule in plain words: the agent writes the program and its proof, and you read the promises and the examples.
- **Keep the promise from changing.** `quod seal` records the contracts you approve: see
  [sealed contracts](../spec/quodlang.md#sealed-contracts).
- **The whole language** is in the [reference](../spec/quodlang.md#the-language).

Something was unclear, or did not work? [Tell us](https://github.com/quod-lang/quodlang/issues/new/choose): the first ten
minutes are what we most want to get right.
