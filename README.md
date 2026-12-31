# Quodlang, a verified language for AI agents

*English · [Français](README.fr.md)*

**An agent changes one line of a business rule. The code is what you asked for, and some customers now pay more.
Quodlang tells you which ones before you merge.**

When agents write the code, reading all of it is no longer the way to stay in charge. With Quodlang you review the **rule**: what it promises, and
whose result changes. The machine checks that the code follows.

A shop gives its partners a better discount:

```diff
 fn discount(client: Client) -> int {
-  match client { Standard => 0, Loyal => 5, Partner => 10 }
+  match client { Standard => 0, Loyal => 5, Partner => 15 }
 }
```

```
$ quod diff old.quod new.quod
price: the result changes only when client is Partner (proved)
    client = Partner
    amount = 100
        result  90  ->  85
    client = Partner
    amount = 55
        result  50  ->  53
    ...
```

A partner who orders for 55 now pays **more**: the bigger discount takes the order below the limit for free shipping, in a rule that
nobody touched. And *proved* means every client and every amount, not the ones somebody thought of testing.

### ▶ [Change the rule yourself, in the browser](https://quod-lang.github.io/quodlang/diff/)

Nothing to install, no account.

## How it works

1. **The agent writes the rule, and what it promises.** The promise is a contract, a few lines above the code.
2. **Quodlang proves that the code keeps it**, for every input. When it cannot, it usually shows an input that breaks the promise. When the promise is too vague
   to decide the result, it is refused too.
3. **You approve the promise, not the code.** Once you seal it, a change that breaks it stops there, until a person accepts it.

The result is ordinary Python, C# or Rust that you call from your program.
[Watch a real session](https://www.youtube.com/watch?v=spH4C0h6qOw) (2 min 18), or [play the agent](https://quod-lang.github.io/quodlang/agent/) and try to get a refund you should not have.

## A promise that says too little is refused

An agent can always make a proof pass by promising less. This one verifies, and says almost nothing:

```rust
fn clamp(x: int, lo: int, hi: int) -> int
  requires lo <= hi
  ensures lo <= result <= hi
{
  if x < lo { lo } else if x > hi { hi } else { x }
}
```

```
$ quod check clamp_weak.quod
error: in clamp: the contract accepts two different results for the same input: ...
    witness: x = 0, lo = 0, hi = 1, result_a = 1, result_b = 0
```

Both 1 and 0 are between 0 and 1, and only 0 is right. The contract has to say so, or declare the freedom in so many words.

## Install

| | |
|---|---|
| **Python** | `pip install quodlang` |
| **VS Code** | the [extension](https://marketplace.visualstudio.com/items?itemName=quod-lang.quodlang), also [on Open VSX](https://open-vsx.org/extension/quod-lang/quodlang) |
| **Claude Code** | the [plugin](plugins/quod/README.md); [Codex, Cursor and others](docs/mcp.md#other-agents) through MCP |
| **Without any of them** | [download it](https://github.com/quod-lang/quodlang/releases/latest) for Windows, Linux or macOS ([one more step on macOS](docs/install.md)) |

The extension is the shortest way: Quodlang and its solver are inside, and it opens on the example above.

![A partner discount goes from 10 to 15 percent in VS Code: a panel shows that an order of 55 now costs 53 instead of 50](editors/vscode/images/change.gif)

Then run `quod start`: it writes a small rule with a mistake in it, and says what to do. To write one of yours,
[your first rule](docs/first-rule.md) takes ten minutes.

Quodlang is young (1.13.0) and moving. If something stops you, [tell me](https://github.com/quod-lang/quodlang/issues): it is what helps the most.

## What you can rely on

- **Proved, for every input the contract accepts:** the promises, the end of every loop, every index and every division. Z3 decides, and no
  answer from Z3 means not proved.
- **Tested:** the translation to Python, C# and Rust, on random inputs in the three languages, at every release.
- **Decided by you:** that the promise is what you wanted. That is what the seal is for.

Good to know before you start:

- Checking takes seconds to a minute on programs of a few hundred lines.
- A correct program can need a hint before it is proved. That is the agent's work, and until then `quod build --runtime-checks` builds it
  with its contracts checked at run time.
- Your application keeps its usual technology. Quodlang holds the rules that must be right in every case: prices, rights, quotas, dates.

## Go further

| | |
|---|---|
| [The language in more detail](docs/tour.md) | what it adds to other verified languages, interfaces, files and network, what is proved |
| [Reference](spec/quodlang.md) | all of the language |
| [Examples](examples/) | [a business quote](examples/quote/), [a gift card on a database](examples/giftcard/), [a gate in front of an agent](examples/refund/), [a Tetris](examples/tetris/) |
| [What we measured](docs/measured.md) | what agents write when nobody checks, and with Quodlang |
| [The sources](docs/source.md) | the compiler is written in Quod and verified by it; how to build it |
| [Related work](docs/related-work.md) | who else works on this question |
| [Releases](https://github.com/quod-lang/quodlang/releases) | what each version brought |

## License

Free, and it will stay so: the compiler, the tools and the benchmark under [Apache 2.0](LICENSE), the specification under
[CC BY 4.0](spec/LICENSE).

*Quodlang is its full name, **Quod** for short; the command is `quod`. [Site](https://quod-lang.github.io/quodlang/).
By the same author: [Pseudo.NET](https://pseudonet-lang.github.io/?utm_source=github&utm_campaign=quodlang-readme), which runs pseudocode written in your own words.*
