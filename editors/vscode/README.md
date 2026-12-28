# Quodlang

**You change a discount. Who pays more?**

![A partner discount goes from 10 to 15 percent: the panel shows that an order of 55 now costs 53 instead of 50](https://raw.githubusercontent.com/quod-lang/quodlang/main/editors/vscode/images/change.gif)

The better discount takes an order of 55 below the free shipping limit: that customer pays 53 instead of 50. The editor says
it when you save, and proves that nobody but partners is concerned.

Quodlang is a language for the rules that must be right in every case: prices, refunds, rights, quotas. A program in [Quod](https://quod-lang.github.io/quodlang/) says what each function promises, and a solver proves that the code
keeps the promise, for every input. Quod and the solver, Z3, come with the extension: there is nothing else to install.

## What you see

- **The code breaks its promise.** The line is underlined, with the input on which it fails.
- **The promise says too little.** Quod refuses a contract that accepts two different results for the same input, and shows both.
- **You changed a rule.** Above the function, *Results change since the last commit* opens a panel: which results change, for which
  inputs, and what is proved about it.
- **Examples.** *Show examples* gives results of a contract at its edges, with their calculation.

![The code forgets the shipping: the line is underlined, with an input on which it fails](https://raw.githubusercontent.com/quod-lang/quodlang/main/editors/vscode/images/error.png)

## An example

Save this as `price.quod`:

```
enum Client { Standard, Loyal, Partner }

// in percent
fn discount(client: Client) -> int {
  match client { Standard => 0, Loyal => 5, Partner => 10 }
}

fn left(client: Client, amount: int) -> int {
  amount - amount * discount(client) / 100
}

fn shipping(left: int) -> int {
  if left >= 50 { 0 } else { 6 }
}

fn price(client: Client, amount: int) -> int
  requires amount >= 0
  ensures result == left(client, amount)
                  + shipping(left(client, amount))
{
  let rest = left(client, amount);
  return rest + shipping(rest);
}
```

Commit it with Git, change 10 to 15, save, and click *Results change since the last commit*, above `price`.

## Good to know

- A program is proved when it is opened and each time it is saved. A small one takes less than a second, a large one can take
  minutes: click *proving* in the status bar to stop.
- Settings: `quod.compareWith` (the last commit by default; a branch such as `main` works too), `quod.checkOnSave`, and `quod.path`
  to use another `quod`.
- The comparison reads the history with `git`, which has to be installed.
- Your programs stay on your computer.

[Your first rule](https://github.com/quod-lang/quodlang/blob/main/docs/first-rule.md) takes ten minutes. The
[reference](https://github.com/quod-lang/quodlang/blob/main/spec/quodlang.md) has the whole language.
[Tell us](https://github.com/quod-lang/quodlang/issues) what is missing.
