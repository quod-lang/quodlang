# Does the contract say what the user meant?

A proof cannot answer this: the intent is written nowhere. When a rule comes in sentences, you settle what they leave
open, often without noticing. This protocol puts those choices in front of the user, as results to choose from.

Use it for a business rule given in words. Skip it when the request already settles every case, or when the user
declines.

## 1. Ask for one expected result, with its calculation

Before you write the contract, unless the request already has one:

> Give me one case you know, with its result and how you get it.

Ask it first and on its own: the questions of section 4 do not replace it, because they only cover what you thought of.
When the rule chooses or allows instead of computing, ask for a situation, the outcome, and why.

The calculation matters more than the number: it shows what the rule is applied to. If the number does not follow from
the calculation, say so and ask which one is meant.

If the user prefers to go on without an example, go on.

## 2. Write the contract, and list your choices

Write down each point where the sentences allow another reading, or say nothing, and what you chose. Look for:

1. **The base**: what the rate or the limit applies to (net or gross, a month or a year, the whole or the part above
   the threshold), and any unit you assumed.
2. **Two rules at once**: which one wins, above all when one of them removes a right or an amount. With several limits or
   exceptions, take them two by two, then two people or items under the same one. Treating them as equal is a choice too.
3. **Silence**: the cases that no sentence covers, and that you filled with 0, `false` or a refusal.
4. **Words you could not express**: something the signature does not receive, such as "shipping excluded".
5. **The edges**: "from", "over", "until", "after". For a duration, say what the number counts: during the 13th month, 12
   months are completed and the 13th is under way, so `> 12` is right for one count and a month late for the other. Ask
   with dates ("hired on 1 January 2025, on 15 January 2026?"), never with "exactly 12 months", which has both meanings.
   Then write in the program what the caller must pass.
6. **Rounding.**

A second agent that reads the same sentence and agrees with you proves nothing: it tends to make the same choices.

## 3. Find a case that separates the readings

For each choice in 1 to 5, write the other reading and let Quod compare the two, in a program apart from the project:

```rust
fn as_written(late: nat, child: bool) -> int { ... }
fn other_reading(late: nat, child: bool) -> int { ... }
lemma same(late: nat, child: bool)
  requires late <= 90
  ensures as_written(late, child) == other_reading(late, child)
{ }
```

- A counterexample is the case to ask about. Use `requires` to get ordinary values, such as a round amount.
- `verified` means that the readings agree for every input that `requires` allows: drop the question only if that covers
  every real case.
- "could not prove" is neither: narrow `requires`, or choose a case yourself and compute both results with `quod_run`.

When the other reading needs an input that the signature lacks, give both functions that parameter.

## 4. Ask

Ask in the order of the list above, at most four questions at a time, and the most costly mistake first. Always ask about
the choices of kinds 1 and 2, in a second round if needed: at the end, in a list, they come too late. Do not ask about
rounding unless it matters to the user: say what you chose.

> A child returns a book 61 days late. What is the fee?
> A. 0.20 (only the day after the 60th counts)
> B. 5.00 (every day counts, up to the maximum)
> Or neither.

- Show **two results**, never "is 5.00 right?": a plausible number gets a yes.
- Show how each one is obtained, with results computed by Quod. You only add the units.
- Do not say which one is in the contract, and do not always put it in the same place.
- Always offer "neither". It means that both readings are wrong: ask for the result and its calculation.
- List in one line each the choices you did not ask about. Never leave one out silently.

Only the user answers. If nobody can, keep your choices, and give the list with the result.

## 5. Keep the answers

Correct the contract, then write the expected results and the answers beside the function, as a lemma:

```rust
// Answers of the user, 2026-12-22
lemma fee_answers()
  ensures fee(4, false) == 80
  ensures fee(61, true) == 500
{ }
```

Each check proves them again, and the generated code does not contain them. When one fails, the contract contradicts an
answer: correct the contract. Change an answer only when the user changes their mind, and tell them.

Keep the lemma without parameters: `quod seal FILE` then seals it with the contracts (quod 1.7 and later), and a program
that changes or removes a sealed answer is refused. You may add a new answer of the user to it: `quod_check` says
`proposal`, and the user accepts it with `quod seal FILE --accept`.

After a correction, look again: one difference can hide another.

## What this does not find

A case that neither the user nor you thought of. Say so rather than call the contract confirmed.
