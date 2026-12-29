# Quodlang

A language for the rules that must be right in every case: prices, rights, dates, quotas. Each function carries a contract, and the compiler proves it with [Z3](https://github.com/Z3Prover/z3) for every input, or shows an input that breaks it. A verified program becomes a plain Python module (or C#, or Rust) that you call like any other.

```
pip install quodlang
quod start
```

`quod start` writes a small example in a folder of its own, and leads you through it. Or by hand: save this as `cart.quod`:

```
enum Client { Standard, Partner }

fn left(client: Client, amount: int) -> int {
  match client { Standard => amount, Partner => amount - amount / 10 }
}

fn price(client: Client, amount: int) -> int
  requires amount >= 0
  ensures result == left(client, amount) + (if left(client, amount) >= 50 { 0 } else { 6 })
{
  let rest = left(client, amount);
  if rest > 50 { return rest; }
  return rest + 6;
}
```

```
> quod check cart.quod
cart.quod(13,3): error: in price: cannot prove: postcondition (ensures #1): it fails when the function runs on the inputs below
    counterexample: client = Standard, amount = 50
```

The code says `> 50` where the rule says 50 or more. Write `>= 50`, then:

```
> quod check cart.quod
verified: ...
> quod build cart.quod
> python -c "import cart; print(cart.price(cart.Partner(), 60))"
54
```

- [Your first rule, in ten minutes](https://github.com/quod-lang/quodlang/blob/main/docs/first-rule.md)
- [Try it in the browser](https://quod-lang.github.io/quodlang/playground/)
- `quod reference` prints the whole language, and `quod --help` the commands
- For an AI agent, `quod mcp` is an MCP server; without installing anything first: `uvx quodlang mcp` ([guide](https://github.com/quod-lang/quodlang/blob/main/docs/mcp.md))
- [Source, releases and issues](https://github.com/quod-lang/quodlang)

The package holds the native compiler and Z3 4.12.1, for Windows x64, Linux x64 (glibc 2.35 or later: Ubuntu 22.04, Debian 12) and macOS on Apple silicon. It installs two commands, `quod` and `quodlang`, which are the same. What `quod build` generates does not need this package.

Quodlang is young. The compiler and Z3 are trusted, and what is proved is what the contract says: a person has to read it.
