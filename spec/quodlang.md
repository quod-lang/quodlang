# Quod reference

*English · [Français](quodlang.fr.md)*

> This is the reference of Quod as it is today (1.9, and what has been added since and is marked
> as such). `quod reference` prints its language part, from [The language](#the-language) to the
> backends, and `quod mcp` serves the same text to agents. The principles are in the [kernel draft](kernel.md).

## What Quod is

A programming language meant to be **written by AI agents and checked by machines**. Every function
carries a contract (`requires`, `ensures`); the compiler proves with Z3 that the code keeps it, and
refuses a contract that leaves the result open (two different results allowed for the same input),
unless that freedom is declared with `loose`. Functions are pure unless they receive a capability
(console, files, clock, random numbers, network, other programs). Contracts can be sealed by a
person, so that an agent can change the code but not the promises.

## Technical choices

- The compiler is **written in Quod** ([selfhost/](../selfhost/)) and compiled to native code
  through its own Rust generator: the `quod` you download is a single binary, z3 next to it. The
  first compiler, in F#, is still tested and gives the same results.
- Solver: **Z3**, spoken to in **SMT-LIB** through a **persistent `z3` process** (`push` / `pop`).
  In the browser, the [playground](https://quod-lang.github.io/quodlang/playground/) runs the same
  compiler and Z3 as WebAssembly.
- Targets: **Python**, **C#** (with an MSBuild package for .NET projects) and **Rust**. Each is a
  translator of the verified program; nothing is generated from a program that is not proved
  (unless asked: `--runtime-checks`, or `--skip-proofs` while developing).

## The language

### Types

| Type | Meaning |
|---|---|
| `int` | mathematical integer, unbounded (no overflow exists in 0.1) |
| `nat` | `int` known to be `>= 0`; the only refinement type of 0.1 |
| `bool` | `true`, `false` |
| `seq<T>` | immutable finite sequence |
| `map<K, V>`, `set<T>` | immutable finite map and set, with keys of an ordered type (see [Maps and sets](#maps-and-sets)) |
| `(T1, T2, ...)` | tuple, components `t.0`, `t.1`, ... |

Assigning an `int` expression to a `nat` creates a proof obligation.

### Functions

```rust
fn name(p1: T1, p2: T2) -> T
  requires P          // zero or more
  ensures Q           // zero or more; `result` is the returned value
  property F          // zero or more, expression functions only: a fact about the definition
  loose (r1, r2) => L // optional: declared freedom (pillar 5)
  decreases D         // required for recursive functions: an int, a tree (its size), or `a, b` in order
{ body }
```

All functions are pure (no input/output, no mutation of their arguments) except those that receive a capability: see [Capabilities](#capabilities-the-console). Multiple results are a
tuple (`-> (int, int)`, `result.0`).

There are two kinds of bodies, told apart by their content:

- **Expression functions**: the body is a single expression (possibly `if c { a } else { b }`).
  They can be used inside contracts, and the verifier knows their definition.
- **Statement functions**: the body contains statements. They can only be called from code, and
  callers know them through their contract only (modular verification).

**`property`** (since 0.15.1), on an expression function only, states a fact about its definition:
it is proved like an `ensures`, and callers know it, but it does not have to determine the result,
since the definition does. This is where a fact goes that a caller needs and the solver cannot see
by itself, typically about a recursive function: where a scan stops, or that a step of a loop
written as a recursion moves forward.

```rust
fn skip(s: seq<int>, i: nat) -> nat
  requires i <= len(s)
  property i <= result && result <= len(s)
  decreases len(s) - i
{
  if i < len(s) && s[i] == 0 { skip(s, i + 1) } else { i }
}
```

The same clause written `ensures` is a contract, which must determine the result: there it would
be refused as underspecified. A function with statements, or a lemma, has no `property`: it is
known by its contract only. `property` is a word, not a keyword: a variable may be named so.

A **lemma** is a proof, not a function: it has no result, its `ensures` is what it proves, and
its body is the proof steps. It is checked like a statement function, and **erased** from the
generated code.

```rust
lemma name(p1: T1, p2: T2)
  requires P          // zero or more
  ensures Q           // what it proves (no `result`)
  decreases D         // required for recursive lemmas
{ steps }             // asserts, lemma calls, `if` to split cases; no `return`
```

A **`spec fn`** (*new in 1.8*) gives a name to a rule that says "for all", for the contracts only:

```rust
spec fn all_valid(lines: seq<Line>) -> bool {
  forall i in 0..len(lines): is_line(lines[i])
}

fn add_up(lines: seq<Line>) -> int
  requires all_valid(lines)
  ensures result == gross(lines, len(lines))
```

- Its body is one expression, a `bool`, and may hold `forall` and `exists`, and call other `spec fn`. It is not recursive.
- It is called in a contract, an invariant, an `assert`, a lemma or another `spec fn`. Calling it from code is an error, and
  nothing is generated for it.
- Each call is proved as if its body were written in its place: naming a rule changes nothing for the solver. An ordinary
  function under a `forall` can hide from it that a contract determines its result.
- It may have a `requires`, which is proved at each call, and a `property`; no `ensures`.
- A sealed contract records the `spec fn` it calls, as it does the other functions. `spec` is a word, not a keyword.

### Statements

```rust
let x: T = e;          // immutable binding (type optional when inferable)
let mut y = e;         // mutable local
y = e;                 // assignment to a mutable local
if c { ... } else { ... }
while c
  invariant I          // one or more
  decreases D          // required
{ ... }
assert P;              // proof hint, checked
lemma_name(a, b);      // lemma call: a proof step, erased from the generated code
return e;              // or a final expression at the end of the body
```

### Expressions

- Literals: integers, `true`, `false`, `[a, b, c]`, `[]` (typed by context), tuples `(a, b)`.
- Arithmetic: `+ - *`, and `/`, `%` with a proof that the divisor is not zero. **Division is
  Euclidean** (the remainder is always `>= 0`), as in SMT-LIB; the Python backend emits a helper,
  since Python's `//` rounds differently for negative divisors.
- Comparisons `== != < <= > >=`, which chain (`0 <= i < n`), logic `&& || !`, implications `==>`
  `<==>`, conditional `if c { a } else { b }` (an expression, `else if` allowed).
- Sequences: `s[i]` (with a proof that `0 <= i < len(s)`), `len(s)`, slices `s[a..b]`, `s[a..]`,
  `s[..b]` (from `a` included to `b` excluded, with a proof of the bounds), concatenation `s + t`,
  equality `s == t` (same length, same elements).
- Calls to other functions (with a proof of their `requires`).
- In contracts and assertions: `result`, and bounded quantifiers
  `forall i in a..b: P`, `exists i in a..b: P` (`a` included, `b` excluded). A `spec fn` gives them a name.

### Structs, enums and generics

Since 0.3, a program can name its data.

```rust
enum Decision {
  Accepted(int),
  Rejected(string),
  ToReview,
}

struct Field {
  name: string,
  confidence: i32,
}

fn decide(f: Field, threshold: i32) -> Decision
  ensures match result {
    Accepted(c) => c == f.confidence && c >= threshold && c >= 0,
    Rejected(_) => f.confidence < 0,
    ToReview => 0 <= f.confidence && f.confidence < threshold,
  }
{
  if f.confidence < 0 {
    Rejected("invalid: " + f.name)
  } else {
    if f.confidence >= threshold { Accepted(f.confidence) } else { ToReview }
  }
}
```

- A case's fields may be named, `Accepted(value: int)`, for who reads them outside Quod; in a `match`, they are given in order. A value is built like a call, in the order of its fields: `Field("total", 80)`, `Accepted(3)`. A case without fields is its name: `ToReview`. A struct's fields are read with `f.name`; an enum's with `match`.
- **`f with { name: v, ... }` is `f` with these fields changed** (since 1.0): `p with { x: p.x + 1 }` is `Point(p.x + 1, p.y)`, the other fields kept. It names at least one field, each once; the value has the type of `f`, and `f` is computed once. It works in contracts too: `ensures result == st with { count: st.count + 1 }`. `with` is a word only here: a variable may still have this name.
- **`match` covers every case:** a case forgotten is a compile error that names it. `_` covers those not named before it, and comes last. A new case then falls into it silently, so prefer naming them in a contract.
- **`match` is an expression, or a statement** (since 0.15): when the cases are blocks, `match` is a statement, in a statement function or a lemma. A block may hold `let`s, assignments, calls of lemmas and `return`s, and end with the function's value when the `match` ends the body. Once the first case is a block, every case is one; a block may be empty, `Leaf => {}`. The value matched is computed once.

  ```rust
  match t {
    Leaf => {}
    Node(l, _, r) => {
      mirror_sum(l);
      mirror_sum(r);
    }
  }
  ```
- `==` compares by value.
- **Recursive types** (since 0.14): a type may hold itself, or hold another that holds it back: `enum Tree { Leaf, Node(Tree, int, Tree) }`, `struct Rose { value: int, kids: seq<Rose> }`, an `Expr` and a `Stmt` that hold each other, a generic `enum List<T> { Nil, Cons(T, List<T>) }`. A type needs a value that ends: a case without itself, or a sequence of itself, which can be empty (`enum E { A(E) }` is refused, and says so). A generic type holds itself with the same type arguments (`Deep<seq<T>>` inside `Deep<T>` would need copies without end, and is refused).
- **A recursion on a tree decreases the tree:** `decreases t`, where `t` is a struct or an enum, measures its size; a value that `t` holds (a field reached by `match`, an element of a sequence it holds) is smaller. A value built again (`f(Node(l, v, r))` inside `f(Node(l, v, r))`) is not.

  ```rust
  fn sum(t: Tree) -> int
    decreases t
  {
    match t {
      Leaf => 0,
      Node(l, v, r) => sum(l) + v + sum(r),
    }
  }
  ```

- **A measure in parts**, `decreases a, b`, is compared in order, as words in a dictionary: a call decreases it if it makes `a` smaller, or keeps `a` and makes `b` smaller. A function with fewer parts counts as larger when the parts they share are equal. This walks a tree whose children are a sequence: `total(r)` decreases `r` and calls `forest(r, 0)`, which decreases `r, len(r.kids) - i` and calls `total(r.kids[i])` and `forest(r, i + 1)`. A loop has one measure.
- **A lemma by induction on a tree** splits the cases with a `match` statement, and calls itself on the parts each case names: `match t { Leaf => {} Node(l, _, r) => { mirror_sum(l); mirror_sum(r); } }` (see `examples/trees.quod`). The facts that a type promises (a `nat` field is `>= 0`) are known one level down, and again at each level a `match` reaches.
- **Generics:** `enum Option<T>`, `fn first<T>(xs: seq<T>) -> option.Option<T>`. Each use makes a copy for its types, which is checked and proved like any function: **a generic function is proved only for the types it is used with.** Types come from the arguments or from what is expected; if neither says, give a variable its type. There are no constraints on `T`.
- `import option` gives `Option<T>` (`None`, `Some`) and `Result<T, E>` (`Ok`, `Err`), `is_some`, `value_or`, `is_ok`.
- **Across modules:** `fields.Candidate`, `fields.Candidate("a", 1)`, `option.None`. In a `match`, the type is known, so a case is written by its short name: `Some(x)`.
- **In Python,** frozen dataclasses, which check what their fields' types promise when they are built; a copy of a generic has names of its own, such as `Option__int_Some`.
- **In C#,** immutable classes equal by value (`IEquatable<T>`, `==`, and a hash on what they hold), which copy the lists they are given and hand out views that cannot be cast back. An enum has a `Match` method with one function per case, which gives the caller the exhaustiveness of `match`. Nested in the class of the module: `Rules.Field`, and for an enum an abstract class with a sealed class per case: `Rules.Decision.Accepted`, whose fields are `Value`, or `F0`, `F1` if they have no name. Two underscores in a row are reserved for the compiler. A copy of a generic is a class of its own, `Option.Option_int`, and not a C# generic. A function whose name would be that of a type gets `Of`: `level` next to `Level` is `LevelOf`.
- **In Rust,** structs and enums that derive `Clone`, `Eq`, `Ord` and `Hash` (the order of an enum is that of Quod: by the names of its cases); a field that holds its own type is shared (an `Rc`). A parameter is borrowed (`&T`), and a value that nothing else holds is changed in place: a local that Quod rebuilds (`r = r + [x]`) is not copied.

### Interfaces

Since 1.4, an interface is a contract that several types keep.

```rust
interface Rate {
  open fn price(self, base: nat) -> nat
    property result <= base
}

struct Reduced { percent: nat }
struct Capped { off: nat, floor: nat }

implement Rate for Reduced {
  fn price(self, base: nat) -> nat {
    if self.percent >= 100 { 0 } else { base - base * self.percent / 100 }
  }
}

implement Rate for Capped {
  fn price(self, base: nat) -> nat {
    if base <= self.floor { base } else if base - self.off < self.floor { self.floor } else { base - self.off }
  }
}

fn saved(rate: Rate, base: nat) -> nat
  ensures result + rate.price(base) == base
{
  base - rate.price(base)
}
```

- **An interface promises, an implementation proves.** Each function of `implement Rate for Reduced` is proved against the clauses of the interface; it may add clauses of its own. A discount that raised a price would be refused, with the price that shows it: `Reduced.price` breaks `property #1`, promised by the interface `Rate`.
- **A caller knows the promise, and nothing else.** `saved` is proved from `result <= base`, whatever the discount: its result is a `nat` because no discount raises the price. The proof does not look at the implementations, and a `match` on an interface is refused, so a new implementation breaks no proof elsewhere.
- **Closed unless it says `open`.** The contract of a function of an interface must determine its result, as any contract does: every implementation then gives the same answer, each in its own way. `open fn` leaves the result to each implementation, within what the interface promises, which is written with `property`. `quod check` shows two results that the promise accepts, so that a person judges whether it says enough.
- `self` is the value; the functions are called `rate.price(base)`, on an interface or on a type that implements it. The functions are pure. An implementation asks no more of its callers than the interface: the `requires` are those of the interface.
- A struct or an enum that is not generic implements an interface, in its module, in that of the interface or in another. It may implement several. Where an interface is expected, its value is given as it is: `saved(Reduced(10), 100)`. An interface is a type like another: `seq<Rate>` holds discounts of several kinds, and the one that answers is chosen when the program runs.
- **Types are composed, not inherited**: a type has no parent, and what it shares with another is a promise.
- **In Python,** an interface is a class with its functions as methods, and the types that implement it inherit from it: `Reduced(10).price(100)`, `isinstance(r, Rate)`. A class written in Python that inherits from it is refused when it is used (`TypeError`): nothing proved its promises.
- **In C#,** a C# interface, `IRate`, that the classes implement: `IRate r = new Reduced(10); r.Price(100)`. A method whose name is already that of a field or of another interface is reached through the interface. A class written in C# is refused when Quod code calls it (`ArgumentException`).
- **In Rust,** an enum with a case per implementation, its functions as methods, and a `From` for each type: `Rate::from(reduced).price(100)`.

**Laws** (since 1.5). A `property` speaks of one call; a law speaks of several: a discount keeps the order of prices, a comparison is transitive. It is written in the interface as a lemma without a body:

```rust
interface Rate {
  open fn price(self, base: nat) -> nat
    property result <= base

  law ordered(self, a: nat, b: nat)
    requires a <= b
    ensures self.price(a) <= self.price(b)
}

lemma kept_order(r: Rate, xs: seq<nat>, i: nat, j: nat)
  requires (forall p in 0..len(xs): forall q in 0..len(xs): p <= q ==> xs[p] <= xs[q]) && i <= j && j < len(xs)
  ensures r.price(xs[i]) <= r.price(xs[j])
{
  r.ordered(xs[i], xs[j]);
}
```

- **Each implementation proves the law**, most often with nothing written: the solver proves `Reduced.ordered` from the definition of `Reduced.price`. When it cannot, the implementation writes the proof, as the body of a lemma: `law ordered(self, a: nat, b: nat) { ... }`, with no clause of its own. An implementation that breaks the law is refused, with the inputs that show it.
- **A caller calls the law** as a proof step, `r.ordered(x, y);`, and knows its `ensures` for these arguments. A law is not applied without a call: a fact true everywhere is what makes a solver search without end. When a proof fails for lack of a fact about an interface, the message names the laws that may give it.
- **Nobody proves a law from itself** (*since 1.13*). An implementation of an interface that has laws only names at least one of them, as `law ordered(self, a: nat, b: nat) { }`: an empty one is refused. The proof of a law does not call the law through the interface, directly or not.
- A law has `requires` and `ensures` only, and speaks of one `self`. It is a proof, so no code is generated for it. A sealed interface keeps its laws: a law is recorded in `contracts.lock` with the functions of the interface, and changing it needs a person.

### Bounded integers

Since 0.3, `i32` and `i64` hold what fits in 32 and 64 bits. `int` stays the default: it is a mathematical integer, and nothing can overflow.

```rust
fn midpoint(lo: i32, hi: i32) -> i32
  requires 0 <= lo && lo <= hi
  ensures result == lo + (hi - lo) / 2
{
  lo + (hi - lo) / 2   // lo + hi would be refused: the sum can leave i32
}
```

- **In code,** every `+ - * / %` and unary `-` on bounded operands has an obligation: the result fits. It is neither a silent overflow nor an exception, but a proof not met, with its counterexample.
- **In contracts, invariants and assertions, arithmetic is mathematical:** `ensures result == a + b` means what it says, and cannot overflow.
- **What widens is implicit and exact:** `i32` to `i64`, to `int`. What narrows is written, and must be proved: `to_i32(x)`, `to_i64(x)`. A literal takes the type its context wants, if it fits.
- Under a sequence or a tuple there is no conversion: a `seq<i32>` is not a `seq<int>`.
- An operation between a bounded integer and an `int` or a `nat` is in `int`. `len(xs)` stays a `nat`, with no bound: `to_i32(len(xs))` needs `requires len(xs) <= 2147483647`, which is checked at the public boundary.
- **For C#, prefer `i32` and `i64`.** Quod's `int` and `nat` are mathematical integers; in C# they are a `long`, computed in `checked`: beyond about 9.2e18 an operation raises `OverflowException`, never a wrong result, but the proof did not foresee it. `i32` is C#'s `int` and `i64` its `long`, and there the verifier proves that no operation leaves the bounds (`discount * net` is refused until `net` is bounded).
- **In Rust,** `int` and `nat` are an `i64` computed with checked operations (an overflow panics), or with `--int big` an exact `Int` of the generated runtime; `i32` and `i64` are native, their bounds proved (checked with `--runtime-checks` in what was not proved, since Rust wraps in release).
- `/` and `%` are Euclidean, as for `int`, in every backend.
- In Python, a parameter is checked against its bounds at the public boundary; the elements of a list only with `--check-requires all`, which the docstring says. In C#, they are `int` and `long`. A struct or a case checks all it holds when it is built, in depth.

### Characters and strings

Since 0.3, `char` is a Unicode scalar value, and `string` is `seq<char>`: `len`, indexing, slices, `+`, `==` and quantifiers work on it as on any sequence.

- A literal is `'a'` or `"text"`, with the escapes `\n \t \r \0 \\ \' \" \u{1F600}`.
- `len(s)` counts scalar values: an emoji is 1, and a letter with a combining accent is 2. Nothing is normalized, and nothing depends on a locale: normalize before the boundary.
- `char` is not an integer. `'a' + 1` is a type error. `code(c)` gives its number, and `char_of(n)` the char, with the obligation that `n` be a scalar value (0 to 10FFFF, without D800 to DFFF). Two chars compare with `<` by their scalar values.
- `import strings` gives the standard library, in Quod and proved with your program: `is_digit`, `is_space`, `is_letter` (ASCII), `starts_with`, `ends_with`, `occurs_at`, `find`, `trim`, `split`, `join`, `all_digits`, `is_int`, `parse_int`, `int_to_string`. A local file `strings.quod` hides it, with a warning.
- In Python, a string is a `str` and a char a one-character `str`. In C#, a string is a `string` and a char an `int`, its scalar value. Both refuse a lone surrogate at the boundary.
- In Rust, a string is a sequence of characters (`quod_rt::Seq<char>`) and a char a `char`. The capabilities are in Rust too (`console::Console::new()`, `files::Files::new(root)`, `clock::Clock::new()`, `rand::Rand::new()`, `net::Net::new(&["api.example.com"])`, each with a way to give it what a test needs); the network needs `ureq = "2"` in the `Cargo.toml` of the crate.

- **A long input:** a function ending by calling itself runs as a loop, whatever the length. Otherwise the depth of a recursion follows its input. For that case, `run_by`: contracts read a definition by recursion, and code runs a loop proved equal. The loop cannot require more than the function it runs for, nor call it back.

```rust
fn total(xs: seq<int>) -> int
  run_by total_loop
{
  total_upto(xs, len(xs))
}

fn total_loop(xs: seq<int>) -> int
  ensures result == total(xs)
{
  ...
}
```

### Maps and sets

`map<K, V>` and `set<T>` are finite and immutable, equal when they hold the same entries, whatever the order they were built in. **Keys and elements are of an ordered type**: `int`, `nat`, `i32`, `i64`, `char`, `bool`, `string`, and the tuples, structs and enums made of those. Values are of any type.

```rust
fn price(tariffs: map<string, i64>, code: string) -> i64
  requires code in tariffs
  ensures result == tariffs[code]
{ tariffs[code] }
```

- **Build:** `map_of([(k1, v1), (k2, v2)])` and `set_of([a, b])` take a list written in place (a later pair wins over an earlier one with the same key). The empty ones are `map_of([])` and `set_of([])`, and their type comes from where they are used (`let mut m: map<string, nat> = map_of([]);`). A bigger one is built with `put` and `add`.
- **Read:** `m[k]` needs `k in m`, an obligation like an index in bounds. `k in m` and `x in s` are booleans. `len(m)` and `len(s)` are the number of entries.
- **Change** (a new value, never an in-place change as far as a program can tell): `put(m, k, v)`, `remove(m, k)`, `add(s, x)`, `remove(s, x)`, `keys(m)` (a `set<K>`), and `union`, `inter`, `diff` and `subset` for two sets.
- **Traverse:** `sorted(s)` and `sorted_keys(m)` give a `seq` in ascending order, each element once; a loop walks it with an index. The order is by value for numbers and `char`, `false` before `true`, for strings by scalar values one after the other, and for tuples and structs field by field. An enum can be a key but is not sorted. There is no other traversal, so no result depends on the order of insertion or of a hash. For numbers and chars the solver knows the order; for strings and booleans a program cannot compare them, so a contract cannot rely on it.
- **Quantify** over the elements of a set in a contract: `forall x in s: ...`, `exists x in s: ...` (for a map, `keys(m)`).
- **Proof:** the solver knows a map by `has`, `get` and its size, as it knows a sequence by `len` and `nth`. The size of a `put` and of a `remove` is exact, and `len(union(a, b)) + len(inter(a, b)) == len(a) + len(b)` and `len(diff(a, b)) == len(a) - len(inter(a, b))` hold.
- **Completeness:** two maps are different when they differ by a key or by the value of a key; a contract on a map result is checked like any other.
- **Cost:** `m = put(m, k, v)` and `s = add(s, x)` on a local that nothing else sees change it in place, so that a loop that builds a map is linear.
- **Library:** `import maps` gives `maps.get_or(m, k, other)`, `maps.count_up(m, k)` (one more for a key, 1 if it was not there) and `maps.merge(a, b)` (the entries of both, `b` winning), written in Quod and proved with the program, like `strings` and `option`.
- **Python:** a `dict` and a `frozenset` (a local set built in a loop is a `set` meanwhile); a Python caller passes a `dict`, and any iterable for a set.
- **C#:** `IReadOnlyDictionary<K, V>` and `HashSet<T>`; a string key is a C# `string`. For now keys and elements are integers, booleans, strings, tuples of numbers and booleans, structs and enums; values are integers, booleans, strings (a C# `string` in the map, as a key is), lists of numbers or booleans, tuples of numbers and booleans, structs, enums, maps or sets. `sorted` is generated for numbers, booleans, strings and tuples of numbers and booleans, not yet for structs. Anything else (a `char`, a list of strings or of lists), and a struct or an enum holding a map or a set, is refused by Quod when it generates the C#. A caller must not change a map or a set it passed.

### Capabilities: the console

*New in 0.6 (steps 1 and 2 of [the design note](../docs/design/capacites.fr.md)): writing and reading lines.* A function is pure unless it receives a capability. `import console` gives the type `console.Console` and two operations: `console.say(c, line)` writes the line and returns the next `Console`; `console.read_line(c)` returns a pair, the next `Console` and an `option.Option<string>` (`None` when there is nothing left to read).

```
import console

fn greet(c: console.Console, name: string) -> console.Console
  ensures console.written(result) == console.written(c) + ["hello, " + name]
  ensures console.pending(result) == console.pending(c)
{
  console.say(c, "hello, " + name)
}
```

- **The model.** In a contract, `console.written(c)` is the `seq<string>` of the lines written so far and `console.pending(c)` the lines still to be read (what the one who runs the program gives is not known: it is any sequence). `console.say(c, line)` has the contract `written(result) == written(c) + [line]` and leaves `pending` as it is; `console.read_line(c)` returns `None` and leaves everything as it is when `pending(c)` is empty, and otherwise `Some(pending(c)[0])` with `pending(result) == pending(c)[1..]`. The proofs rest on this model; the real console (a stream) is not verified, as the host is not. **A contract must also say what it does to `pending`**: one that does not leaves two results possible, and the completeness check says so.
- **The error output.** *New in 1.3.* `console.say_error(c, line)` writes the line to the error output (messages for the one who runs the program: a usage, a warning) and returns the next `Console`. That output is **not in the model**: `written` and `pending` stay as they were, and a contract can say nothing of it.
- **Without waiting.** *New in 1.3.* `console.ready(c)` returns the pair of the next `Console` and a `bool`: whether `read_line` would answer at once, because a line is there or the input has ended. It does not wait and reads nothing, for a program that has something else to do meanwhile. `written` and `pending` stay as they were; the answer is not known to the proofs, so a function that returns it declares its freedom with `loose`.
- **A `Console` is used once.** `let d = console.say(c, "a")` consumes `c`; naming `c` again is an error. Each branch of an `if` or `match` may use it; a loop that uses a console must end each turn by assigning the one it went on with (`d = console.say(d, ...)`).
- **A program cannot build a `Console`, read its model (`written`, `pending`) in code, or keep one in a sequence, a map, a set, a field or a type argument.** It receives one, and passes it on or returns it (alone or in a tuple). A function with no `Console` among its parameters cannot write.
- **`quod run file.quod [--function NAME]`** checks the file, then runs `main(c: console.Console) -> console.Console` with the evaluator and prints each line as it is written (a run that stops, or that waits for the network, has shown what it wrote). Like `quod build`, it proves the whole program each time and does not read the proofs remembered by an earlier check: what runs comes from a proof made now. When the proof does not finish within the budget (300 s by default), the program is not run: give it no limit with `quod run file.quod --budget 0`. What the program reads is the standard input, taken whole before the run starts (nothing when it is a terminal). `main` may take any of the capabilities (a `Console`, `Files`, a `Clock`, a `Rand`, a `Net`), in any order, and returns the same ones in the same order, as a tuple when there are several. *New in 1.3:* `main` may take the arguments of the command line as a first parameter `args: seq<string>` (`quod run file.quod -- a b`: what follows `--` is the program's, options included), and may return an `int` last, the exit code (`fn main(args: seq<string>, c: console.Console) -> (console.Console, int)`; `fn main(args: seq<string>) -> int` too); without one the exit code is 0. `quod_run` of the MCP server takes a console as the array of lines already written (`[]`), or as `{"written": [...], "input": [...]}` to give lines to read, and returns the lines written.
- **`quod run file.quod --function NAME -- VALUES`** (*new in 1.6*) calls a function that takes no capability, with one value per parameter, and prints what it returns: `quod run delivery.quod --function delivery_fee -- 3000` prints `490`. The values are written as in Quod, which is how a counterexample shows them: `-5`, `true`, `[1, 2]`, `(1, true)`, `Gold`, `User("Ana", Gold)`, `option.Some(3)`, `map_of([(1, 2)])`, `set_of([1, 2])`. A parameter of type `string` takes the argument as it is, without quotes. The program is proved first, as for any run; values that break a `requires`, or that are not of their type, are refused with the reason (exit code 2). A value with double quotes goes between single quotes in the shell; Windows PowerShell 5 also wants each double quote as `\"`. A `main` that runs as a program is still run as one.
- **Python:** `console.Console()` uses the standard output, input and error output, `console.Console(stream, source, errors)` any text streams; `console.say`, `console.say_error`, `console.ready` and `console.read_line` return the same object (and the last two the pair). **C#:** `new ConsoleModule.Console()`, or `new ConsoleModule.Console(textWriter, textReader)`, or `new ConsoleModule.Console(textWriter, textReader, errorWriter)`; `ConsoleModule.Say`, `ConsoleModule.SayError`, `ConsoleModule.Ready` and `ConsoleModule.ReadLine` return the same object (the last two the pair, with an `Option.Option_string`). **Rust:** `console::Console::new()`, `Console::with(out, input)` or `Console::with_error(out, input, err)`.

### Capabilities: files

*New after 0.6 (step 3 of [the design note](../docs/design/capacites.fr.md)).* `import files` gives the type `files.Files` and three operations, each of which returns the `Files` that follows, like `console.say`:

```
import files
import option

fn copy(f: files.Files, from: string, to: string) -> files.Files
  requires from != to
  ensures from in files.contents(f) ==> files.contents(result) == put(files.contents(f), to, files.contents(f)[from])
  ensures !(from in files.contents(f)) ==> files.contents(result) == files.contents(f)
{
  let r = files.read_file(f, from);
  let g = r.0;
  match r.1 {
    None => g,
    Some(text) => files.write_file(g, to, text),
  }
}
```

- **The model.** In a contract, `files.contents(f)` is a `map<string, string>` from path to text. `files.read_file(f, path)` returns the next `Files` and an `option.Option<string>`: `Some(contents(f)[path])` if the path is in the map, `None` otherwise, and the files are unchanged. `files.write_file(f, path, text)` has `contents(result) == put(contents(f), path, text)`. `files.delete_file(f, path)` has `contents(result) == remove(contents(f), path)`. For a file the program can do without, like a cache, `files.try_read`, `files.try_write` and `files.try_delete` do the same but do not stop the program where the disk refuses: `try_read(f, path)` returns `None` also for a file that cannot be read, and `try_write(f, path, text)` and `try_delete(f, path)` return `(Files, bool)`: `true` and the change made, or `false` and the files as they were. `files.list_files(f, dir)` returns the names of the files directly in `dir` (`""` for the root, no `/` at the end), in ascending order: the path of each is `dir + "/" + name`. What the files hold when the program starts is not known: it is any map.
- **The same rules as for the console.** A `Files` is used once, cannot be built by a program, cannot be read in code (`files.contents` is for contracts), and cannot be kept in a sequence, a map, a set, a field or a type argument. A function with no `Files` among its parameters cannot touch a file. A contract must say what becomes of the files, or the completeness check says that two results are possible.
- **Rooted.** The real `Files` is rooted in a directory chosen by whoever runs the program (Python: `files.Files(root)`; C#: `new FilesModule.Files(root)`; `quod run --files DIR`). A path that is empty, absolute or leaves the root (`..`) is refused: a `ValueError` in Python, an `ArgumentException` in C#. A host that trusts the program with the whole disk (a compiler is given absolute paths) makes an unrooted one instead: `files.Files.unrooted()` in Python, `FilesModule.Files.Unrooted()` in C#, `files::Files::unrooted()` in Rust. That choice is the host's: a program cannot make it, and `quod run` does not. Text is UTF-8, read and written without any change of its line ends.
- **What the model leaves out.** Reading or writing a file can fail where the model cannot (permissions, a full disk, a path that is a directory, a file that is not UTF-8): the generated code then raises an error, which is outside what is proved. The model has no directories, no permissions, no other program changing the files at the same time. It also takes two spellings of a path (`a/b` and `a/./b`) for two files: a program should keep to one.
- **`quod run file.quod --files DIR`** loads the files under `DIR` (at most 1000 files of 1 MB, all UTF-8) into the model, runs `main(c: console.Console, f: files.Files) -> (console.Console, files.Files)` (any capabilities in, the same ones out, as a tuple when there are several), then writes back to `DIR` what the program changed or deleted, when it ends. `quod_run` of the MCP server takes a `Files` as an object from path to text (`{}` for none) and returns the files that result.
- **C#:** `FilesModule.ReadFile`, `WriteFile` and `DeleteFile` return the same object (`ReadFile` the pair, with an `Option.Option_string`).

### Capabilities: the clock and random numbers

*New in 0.8.* `import clock` gives the type `clock.Clock`, `import rand` the type `rand.Rand`. They are capabilities like the console: a function that has none among its parameters cannot read the time or draw a number, and each is used once, cannot be built by a program, and cannot be kept in a sequence, a map, a set, a field or a type argument.

```rust
import clock
import rand

fn roll(r: rand.Rand) -> (rand.Rand, int)
  ensures 1 <= result.1 <= 6
  loose (a, b) => true
{
  let d = rand.below(r, 6);
  (d.0, d.1 + 1)
}

fn elapsed(k: clock.Clock) -> (clock.Clock, int)
  ensures result.1 >= 0          // proved: the clock never goes back
  loose (a, b) => true
{
  let a = clock.ticks(k);
  let b = clock.ticks(a.0);
  (b.0, b.1 - a.1)
}
```

- **What a contract can rely on.** `rand.below(r, n)` needs `n > 0` and returns the same `Rand` and a whole number from `0` to `n - 1`: nothing else is known of it. `clock.ticks(c)` returns a reading of a monotonic clock, in milliseconds from an origin nobody knows, and the `Clock` that follows; in a contract, `clock.last(c)` is the last reading, and `ticks` returns a reading that is not less than it: the difference of two readings is never negative, and that is all. `clock.unix(c)` returns the date and time of the day, in seconds since 1 January 1970 (UTC), about which nothing is known (a wall clock can be set back), and leaves `clock.last` as it was. The proofs use these contracts only, not the model's bodies.
- **Each call gives its own result** (*since 1.13*). Two draws are two numbers, even from the same `Rand`: a proof never takes them as one. The same is true of a function of your own that receives a capability and whose contract is `loose`. Up to 1.12 a program could be verified on the ground that two draws, or two readings, were equal.
- **The freedom is declared.** What a draw or a reading gives is not determined by the inputs, so a function that returns it, or something that depends on it, has a contract that two results satisfy: the completeness check refuses it unless it is declared with `loose`. For a function that is given a `Clock` or a `Rand`, `loose (a, b) => true` is the right declaration, and the warning that it accepts every result is not given.
- **What the model leaves out.** The hypothesis that the clock does not go back is the one the proofs add to the host's: the generated code keeps it (a reading is never less than the one before, whatever the function given to the `Clock` returns). A draw is as random as the host's generator.
- **Python:** `clock.Clock()` and `rand.Rand()` use the host; `clock.Clock(ticks=f, unix=g)` and `rand.Rand(seed)` give a test its own readings and a fixed generator. **C#:** `new ClockModule.Clock()`, `new ClockModule.Clock(ticks, unix)` (two `Func<long>`), `new RandModule.Rand()`, `new RandModule.Rand(seed)`; `ClockModule.Ticks` and `Unix`, `RandModule.Below`, return the same object (the pair, with the long).
- **`quod run`** gives a program the host's clock and generator. `quod_run` of the MCP server takes a `Clock` and a `Rand` as a number each (the last reading, the state) and replays the model, which is the same each time: a reading is one more than the one before, a draw is `state % n`.

### Capabilities: the network

*New in 0.10.* `import net` gives the type `net.Net` and two operations, which send an HTTP request and return the `Net` that follows, the status and the body, as text:

```rust
import console
import net

fn fetch(n: net.Net, url: string) -> (net.Net, int, string)
  ensures net.sent(result.0) == net.sent(n) + [("GET", url, "")]
  loose (a, b) => true
{
  net.get(n, url, ["Accept: text/plain"])
}

fn announce(n: net.Net) -> net.Net
  ensures net.sent(result) == net.sent(n) + [("POST", "https://hooks.example.com/done", "finished")]
  loose (a, b) => true
{
  net.post(n, "https://hooks.example.com/done", ["Content-Type: text/plain"], "finished").0
}
```

- **The operations.** `net.get(n, url, headers)` and `net.post(n, url, headers, body)`; `headers` is a sequence of lines `Name: value`. The status is `0` if the request failed (no such host, a time limit, a refused certificate, a reply that is not HTTP): the body is then the reason. Otherwise it is from 100 to 599, and a 404 or a 500 is a reply like another, not a failure. Only text goes in and out (UTF-8).
- **What a contract can say.** `net.sent(n)` is, in a contract, the list of the requests sent so far, each as `(method, url, body)` (the body of a GET is `""`): `get` adds `("GET", url, "")` and `post` adds `("POST", url, body)`, and nothing else is sent. So a contract can say that a function sends exactly one request, to this address, or none. Of the reply, the proofs know the status (0, or 100 to 599) and nothing else: the body, and the status itself, are the server's. A function that returns or depends on them declares its freedom with `loose`, as for a draw; for a function given a `Net`, `loose (a, b) => true` is the right declaration, and the warning that it accepts every result is not given.
- **The same rules as for the console.** A `Net` is used once, cannot be built by a program, cannot be read in code (`net.sent` is for contracts), and cannot be kept in a sequence, a map, a set, a field or a type argument. A function with no `Net` among its parameters cannot send anything.
- **Write an address once.** The same URL written in the code and in the contract (`net.sent(result) == net.sent(n) + [("GET", "http://.../notes/" + name, "")]`) can make the solver time out where another address does not. Give it a name, in a function the code and the contracts both call: `fn url_for(name: string) -> string { "http://127.0.0.1:8765/notes/" + name }`. The same goes for any long string literal that a contract compares with one the code builds.
- **No ambient authority.** The `Net` is made by whoever runs the program, with the hosts it may contact: a request to any other host, or to an address that is not `http` or `https`, is refused (a `ValueError` in Python, an `ArgumentException` in C#). A redirect is not followed: it is a reply (status 301, say) like another, so a server cannot send the program to a host that was not allowed. A request has a time limit of 30 s, and a reply is read up to 10 MB in Python.
  - **`quod run file.quod --allow-host api.example.com`** (repeat the option for several hosts) is what lets a program run by `quod run` send requests to that host; **by default it contacts none**, and stops with the host's name when it tries. `--allow-host localhost` is for a server of the machine.
  - **The secrets stay with the host.** `quod run file.quod --allow-host api.example.com --header api.example.com "Authorization: Bearer ${API_TOKEN}"` adds that header to every request to that host, and to no other. The program never sees it: it calls `net.get(n, url, [])` and the token is neither in its text nor in the code generated from it. `${NAME}` is read from the environment when the request is sent, so the command line holds the name of the variable, not the secret; a variable that is not set stops the request, with its name. The host must be allowed. A header set by the host replaces a header of the same name that the program gave. Because it holds a secret, it goes over `https` only, or to a server of this machine (`localhost`, `127.0.0.1`, `::1`): a request over plain `http` to another host stops. **Python:** `net.Net(hosts, headers={'api.example.com': ['Authorization: Bearer ...']})`; **C#:** `new NetModule.Net(hosts, null, new Dictionary<string, IReadOnlyList<string>> { ... })`, the project putting there what it reads from its own configuration. A secret that the program receives by the console or by a `Files` is visible to it: this is for the network only. The contracts say nothing of these headers (`net.sent` is `(method, url, body)`), and need not: the program cannot forget them.
  - **Python:** `net.Net(['api.example.com'])`, or `net.Net(hosts, send=f)`, where `f(method, url, header_lines, body)` returns `(status, text)`: a test gives its own. **C#:** `new NetModule.Net(new[] { "api.example.com" })`, or `new NetModule.Net(hosts, send)` with a `Func<string, string, IReadOnlyList<string>, string, (long, string)>`; on .NET Framework the project references `System.Net.Http` (Quod.Build does). The generated code keeps what the proofs rely on: a status that is not 0 or an HTTP status is read as a failure.
- **`quod_run` of the MCP server never sends a request.** It takes a `Net` as the replies it will get, in order, `[[200, "hello"], [404, "no"]]` (`[]` for none), and returns the requests the program asked for: the model replays, so a test is the same each time and needs no network. With no reply left, a request fails with the status 0 and the reason `no reply to replay`.
- **What the model leaves out.** The proofs say nothing of what the server does with a request, of what a request costs, or of two requests that cross; and they do not know whether a request sent was received: a status 0 can follow a request that reached the server.

### Capabilities: other programs

*New in 1.3 (steps 2 and 3 of [the design note](../docs/design/process.fr.md)).* `import process` gives the type `process.Process`. `process.run` runs a program, gives it a text on its input, waits for its end, and returns the `Process` that follows, the exit code, the output and the error output:

```rust
import process

fn version(p: process.Process) -> (process.Process, string)
  ensures process.ran(result.0) == process.ran(p) + [("z3", ["-version"], "")]
  loose (a, b) => true
{
  let r = process.run(p, "z3", ["-version"], "");
  (r.0, r.2)
}
```

- **Sessions, for a dialogue** (a solver keeps what it was told from one question to the next): `process.start(p, name, args) -> (Process, int)`, the number of the session (1 or more), or -1 if the name is not allowed or the program does not start; `process.write(p, id, text) -> Process`, the text as it is (end it with `"\n"` for a line); `process.read_line(p, id, ms) -> (Process, option.Option<string>)`, the next line of the output without its end of line, `None` at its end or when no line came within `ms` milliseconds, so that a program that hangs does not stop its caller; `process.stop(p, id) -> (Process, int)` closes the input, gives the program 2 seconds to end, then stops it with the programs that it started, and returns the exit code (-1 if it was stopped). The error output of a session is not kept. A number that is not a session's: `write` does nothing, `read_line` gives `None`, `stop` -1.
- **Programs are names, not paths.** The program asks for `"z3"`; whoever runs it says which executable that name is, and **a name that was not given does not run**: the exit code is -1 and the error output says why (-1 too when the program does not start). The arguments are passed as they are, without a shell.
- **The most powerful capability.** A program allowed here can do all that it does: give only programs whose every use by the Quod program is acceptable (z3 reads a file if it is asked to; a shell runs anything). The list of the names allowed is the only barrier.
- **The model**, in contracts: `process.ran(p)`, the runs, each as `(name, arguments, input)`; `process.started(p)`, the sessions started, each as `(name, arguments)`; `process.sent(p)`, what was written to them, each as `(session, text)`. What a program answers is its own: the proofs know nothing of the exit code, the output, the error output, the number of a session or its lines, so a function that returns them declares its freedom with `loose`. Used once, not built, not read in code, like the other capabilities.
- **`quod run file.quod --allow-program z3=/usr/bin/z3`** (repeat the option for several) lets the program run that executable under that name; **by default it runs none**. `quod_run` of the MCP server never runs a program: it takes a `Process` as what it will get, in order: `{"replies": [[0, "sat\n", ""]], "answers": [[1, ""], [1, "sat"], [0, ""]]}`, both optional. The replies go to `run` (none left: -1 and "no reply to replay"); the answers go to `start` (the number), `read_line` (`[1, line]` for a line, anything else for `None`) and `stop` (the code), in the order of the calls (none left: -1, `None`, -1). It returns `{"runs": [...], "started": [...], "sent": [...]}`.
- **Python:** `process.Process({"z3": "/usr/bin/z3"})`, or `process.Process(programs, run=f, start=g)` with `f(path, args, input)` returning `(code, output, error output)` and `g(path, args)` returning a session, an object with `write(text)`, `read_line(ms)` (a `str` or `None`) and `stop()` (the code) (a test gives its own). **C#:** `new ProcessModule.Process(new Dictionary<string, string> { ["z3"] = "/usr/bin/z3" }, null)`, or with a `Func<string, IReadOnlyList<string>, string, (long, string, string)>` and a `Func<string, IReadOnlyList<string>, ProcessModule.ISession>`; `ProcessModule.Run`, `Start`, `Write`, `ReadLine`, `Stop`. **Rust:** `process::Process::new(&[("z3", "/usr/bin/z3")])`, `Process::with_run(programs, run)`, `.with_start(open)` (an `Rc<dyn Fn(&str, &[String]) -> Option<Box<dyn process::Session>>>`). In WebAssembly there is no process: `Process::new` asks the page for the program by its path, through four imports of the module `quod_process` (`start`, `write`, `read_line`, `stop`); `playground/web/process.js` gives a page the program `z3`, which is z3.wasm. Text is UTF-8; the input is written while the outputs are read, so a program that writes much before it has read all does not block.

### The standard library

Modules written in Quod and proved, embedded in the binary; `import name` finds them after the files next to the program.
Their contracts are the specification; `quod check` does not show warnings about them.

- **`option`**: `enum Option<T> { None, Some(T) }`, `enum Result<T, E> { Ok(T), Err(E) }`; `option.is_some(o) -> bool`,
  `option.value_or(o, other) -> T`, `option.is_ok(r) -> bool`.
- **`strings`** (ASCII only; nothing depends on a locale): `is_digit(c)`, `is_space(c)` (space, tab, newline and carriage return),
  `is_letter(c)`, `starts_with(s, p)`, `ends_with(s, p)`, `find(s, p) -> int` (the first position, or -1), `trim(s) -> string`
  (without spaces, as `is_space` says, at both ends), `join(xs, sep)`, `split(s, sep: char) -> seq<string>`,
  `is_int(s) -> bool` (an optional leading `-`, then digits: no `+`, no space), `parse_int(s) -> int` (for an `s` that `is_int`),
  `int_to_string(n) -> string`, `all_digits(s) -> bool`. At the edges: `all_digits("")` is true (no character that is not a
  digit), so a field that must hold a number also needs `len(s) > 0` (`is_int("")` is false); `split("a;b;", ';')` is
  `["a", "b", ""]`, with a last empty part, and `split("", ';')` is `[""]`; `trim` also removes a `
`, so the lines of a
  file written on Windows, split at `'
'`, are read once trimmed. `quod run` computes `split` and `join` with loops (their
  `run_by`), so they take a text of any length.
- **`maps`**: `get_or(m, k, other) -> V`, `count_up(m, k) -> map<K, nat>`, `merge(a, b)` (for a key in both, the value of `b`). **`console`**, **`files`**, **`clock`**, **`rand`**, **`net`**: the capabilities, above.
- **`hash`**: `hash.sha256(s) -> string`, the SHA-256 of the UTF-8 bytes of `s`, in 64 hexadecimal digits, upper case. Its Quod text is
  the definition, which the proofs read; the generated code does not run it (it computes bit by bit) but the target's own:
  `hashlib` in Python, `System.Security.Cryptography` in C#, a hand-written one in Rust, and `quod run` computes it the same way.

### Modules

Since 0.3, a file is a module, named after the file. `import name`, at the top of a file, finds `name.quod` next to it.

```rust
// planning.quod
import intervals

fn free_slot(a: (int, int), b: (int, int)) -> bool
  ensures result == intervals.disjoint(a, b)
{
  intervals.disjoint(a, b)
}
```

- A function of another module is always called by its full name, `intervals.disjoint`. A function of the same module is called by its short name. There is no alias and no partial import.
- `private fn` or `private lemma` is called from its own module only, and has no public name in the generated code. Everything else is public. A public `ensures` may mention a private function of its module. **Make a helper private** unless another module or a caller needs it: what is public is the API of the generated code, and it is the API a caller sees.
- A proof sees an imported function as it sees a local one: an expression function by its definition, a statement function by its contract only.
- `quod check` and `quod build` verify the file and all it imports. For `quod check`, an imported module whose functions were all proved by an earlier check, with nothing to report, is not proved again while neither its text nor that of a module it imports changes (nor the version of quod, nor `--require-contracts`): its proofs are remembered in `.quod-cache/proofs` next to the program, and the summary counts them as `N of them by an earlier check`. The copies of its generics made for the types of the importer are still proved. `--reverify` proves everything again. `quod build` and `quod run` always prove everything again, and do not read these proofs: what is built or run comes from a proof made now, so an entry of the cache written by hand can reach neither. The cache only saves time while working; `.quod-cache` holds a `.gitignore` and is never committed. An error in an imported module is reported in that file, and refuses the program. A cycle of imports is an error.
- `quod check FILE --function NAME` (and the `function` argument of `quod_check`) proves that function only, the others taken as proved, while working on one function of a large program: the report and the summary say so, and nothing is remembered.
- In the MCP server, a program given as `source` finds its imports in the directory of the server.

### Comments

`// ...` to the end of the line.

## Verification

- Verification conditions are generated by weakest preconditions and sent to Z3 as SMT-LIB.
- Every obligation gets a status: ✅ proved, or ❌ refuted **with a counterexample**; a solver
  `unknown` or timeout is an error too.
- Obligations: `requires` of each call, `ensures` at each return, loop `invariant` (on entry and
  preserved), `decreases` (loops and recursion), sequence bounds, non-zero divisors, `nat`
  assignments, `assert`.
- **Arithmetic obligations, apart.** An obligation about integers and booleans only is also put
  to a second z3 process that holds none of the program's axioms (those of sequences are
  quantified, and with them z3 does not use its solver for nonlinear arithmetic): first briefly
  when all its facts are arithmetic, and again when the shared solver gives up. A bug like
  `a == b * b * b` gets the same verdict whatever else the file holds.
- **Counterexamples by execution.** Before asking the solver, the compiler runs each function on
  small inputs that satisfy its `requires`: zero values, each integer constant of the program and
  its neighbours (`c - 1`, `c`, `c + 1`), then random values (ints in -6..6 or a constant,
  sequences of 0 to 5 elements, or as long as a constant of the program, up to 50). A parameter that the `requires` define from the others, such as
  a table of prefix sums, is built from them. When few random inputs satisfy the `requires` (a
  quantified one: four strictly increasing values from 10 up), the solver finds some: for each
  length 0 to 6, a sequence is that many unknowns, the quantifiers of the `requires` unfold over
  the known range, and the formula, without quantifiers, is easy for it; random bounds on the
  unknowns vary the inputs, with the edge cases of an int parameter against the elements of a
  sequence (equal to one, above all, below all). Every obligation is checked on the way, including
  that each recursive call makes the `decreases` measure smaller (a call that does not would run
  forever). A broken obligation is reported with these inputs: a confirmed counterexample, in
  milliseconds. When the solver then fails on an obligation that no run broke, the message gives
  the facts: how many runs, out of how many inputs tried, that none broke it, and which
  branches of the function no run took (`no run took the 'if' at line 4 (condition true)`). That does not
  show the property holds (a bug may need other inputs); if it does, the proof needs a hint. When
  no input tried satisfies the `requires`, the message says that the function was not run.
- `--runtime-checks`: instead of refusing to build when an obligation is not proved, check the
  contracts of the functions concerned at run time in the generated Python, and list them in the
  report (the ⚠️ status of [principle 2](kernel.md)).

### Hints and lemmas

What a proof needs beyond the contracts is written in the code, and checked like the rest:

- `assert P;` proves P, then assumes it. It is the way to name a fact the solver does not find
  alone, typically about slices: `assert xs[..k + 1] == xs[..k] + [xs[k]];`.
- A **lemma** states a fact in its `ensures` and proves it in its body. Calling it, as a
  statement, gives the fact for its arguments: `sum_split(xs, i, j);`. A recursive lemma is a
  proof by induction: the recursive call is the induction hypothesis, and `decreases` makes it
  well-founded.

  ```rust
  lemma sum_split(xs: seq<int>, i: nat, j: nat)
    requires i <= j <= len(xs)
    ensures sum(xs, 0, j) == sum(xs, 0, i) + sum(xs, i, j)
    decreases j - i
  {
    if i < j { sum_split(xs, i, j - 1); }
  }
  ```

  Lemmas and their calls are erased from the generated code: a proof costs nothing at run time.
  A lemma has no value, so it cannot appear in an expression, and nothing it proves can change
  what the code computes. It is not subject to the completeness check (it has no result to
  determine), and the summary counts lemmas apart.
- **A proof that times out**, typically a loop measure or invariant in a long body, is rarely helped by one more `assert`:
  the obligation carries everything the body unfolds (the definitions of the expression functions it calls,
  `strings` included). Move the part of the body that handles one turn into a function with a contract: a caller
  knows a statement function by its contract alone, so the loop's obligation no longer sees what is inside.
  The contract stays as strong as it was (say what is written, what is left to read, what is returned), so nothing is lost.
- **Contracts that rest on each other** (*since 1.13*). A contract may call a function whose own contract calls the first one. The proof of one then knows nothing of the other on the same arguments: only on smaller ones, by `decreases`, as in a recursion. Up to 1.12 each could be proved from the other, and both be false.
- An `exists` in an invariant or an `ensures` needs its witness: keep, in a variable, the index
  that makes it true, and state the fact for that index; the solver does not invent witnesses.
- Facts about `a % n` for an `n` the solver does not know are mostly beyond Z3 (nonlinear
  arithmetic); facts where `a` is known to lie in `0..2 * n` are within reach.

## Completeness (pillar 5), built in

- For every function with `ensures`, the compiler asks Z3 whether two different results can both
  satisfy the contract for the same valid input (or whether `loose` is violated when declared).
- `unsat`: ✅ determined. `sat`: ❌ underspecified, and **Z3's model is the witness** (the input
  and the two results), with no need to run the function. `unknown`: ⚠️ inconclusive (a warning,
  not an error).
- **A result that holds several values** (*new in 1.9*): when a struct, a tuple or an enum holds sequences, maps or sets,
  the question is asked part by part, the collections first, and each part proved is a fact for the next ones (a total
  is often said from a list). When a part stays inconclusive, the warning names it: `completeness not decided for
  result.running (the rest of the result is determined)`. Under a `loose`, the relation is the only question.
- An underspecified function does not compile, unless its freedom is declared with `loose`.
- **No result at all** (*new in 1.6*): when the code breaks an `ensures` on an input, the compiler asks Z3 whether any
  result could satisfy the contract for that input. When it is proved that none can, the contract
  is `contradictory`: this is reported instead of the failure, with the clauses that conflict, since
  the code is not at fault. Such a contract does not compile, even with `--runtime-checks`. Nothing
  is said when an input holds a map or a set, or when the contract rests on a function not proved.
- `property` clauses are not part of the contract that the check looks at: they state facts about a
  definition, which determines the result.
- A `loose` that declares every result acceptable is a **warning** (`loose-accepts-all`): a
  relation that holds for any two results (`loose (a, b) => true`), or one whose parts each
  concern one result only (`a < len(xs) && b < len(xs)`, which the ensures already give). Either
  way the completeness check proves nothing. A relation says what two acceptable results have
  in common: `xs[a] == xs[b]` for two indices of a maximum.
- Each `loose` is shown with two different results it accepts on one input, in the JSON (`"kind": "loose"`, `"status":
  "witness"`) and in the summary: a reviewer reads what the freedom allows.
- When the result is an index (`xs[result]`, `0..result`), the quantifiers of the `ensures` are
  also given to the solver at both results: "the first index of a maximum" is then recognised
  as determined.

### Contract style

A determined contract can still say little: the shortest one is `ensures result == <the body>`,
and agents write it. Every contract is therefore classified, in the summary of `quod check` and
as a `note` in the JSON (`"kind": "contract"`):

- **properties**: what the result is (bounds, order, membership...), not how to compute it;
- **model**: `result == f(...)`, with `f` a function of the program (a model, or a reference
  implementation): the proof shows that the code computes what the model computes, so the model
  is what a reviewer reads;
- **restated**: `result == e` where `e` is, word for word, a value the body returns, or a call to a
  function whose definition reads as the body once unfolded. A **warning**:
  the proof then shows little more than the absence of errors. A small formula that is its own
  specification can stay as it is.
- **none**: a statement function without `ensures`. A **warning**: nothing is proved about its
  result, and its callers, who know it by its contract only, know nothing about it. (An expression
  function without `ensures` is not classified, unless lemmas speak of it: the verifier knows its definition.) With
  `--require-contracts` (`check`, `build`, `mcp`) it is an **error**, as are an expression function
  without `ensures` that no other function calls or whose lemmas are seen to accept a wrong result, a `loose` that accepts every result, a lemma written
  as a function, a `requires` that fixes a parameter to one value or a sequence to a length of 0 or 1 (a fixed
  length of 2 or more is a record), and a `requires` that already gives the `ensures` for an argument returned unchanged,
  so `verified` means that something was proved about each result.
- **promised by lemmas only** (`by-lemmas`, *new in 1.8*): an expression function without `ensures`, when the `ensures` of
  a lemma speaks of it. Each lemma is proved, but the completeness check does not look at lemmas, so nothing says that
  together they leave no result out. The compiler looks for a result that they do: it runs the lemmas with a copy of the
  function that is wrong on one input, an input made of values that the program itself makes. When every lemma still
  holds, it is a **warning**, with the input and the two results: in a game whose rules were proved this way, the left key
  could go right, and `x` is 2 where the lemmas would hold with 4. State the result with `ensures`, or add the lemma that
  refuses the wrong one. Finding none proves nothing, and is a note: only `ensures` is proved to determine the result.
  Nothing is said of a predicate, of a function that contracts are stated with (it is listed to be reviewed), or of one
  that the body of another such function calls, unless that other one is recursive.
- **lemma written as a function** (`lemma-as-function`): a statement function returning `bool`
  that returns `true` on every path, or says `ensures result`, its other `ensures` being facts,
  and whose value the program never uses (`if feature_enabled() { ... }` uses it; a lemma could
  not). A **warning**: it verifies, but the generated code runs it at every call. Write it as a
  `lemma`, which is erased.

Lemmas are not classified: their `ensures` is what they prove.

## What changes between two versions

*New in 1.11.* `quod diff old.quod new.quod` compares the contracts of two versions of a program, and says whose result changes. Here the cap on the discounts goes from 20 % to 25 %, and an order is dearer: with two more off, it no longer has free shipping.

```
quod diff old.quod new.quod

price: the result changes when is_over(o) in the old file and cap(o.goods) is not the same, and only then (proved)
    o = Order(client: Loyal, code: Coded(Amount(66), 11), goods: 375, day: 2)
        fate      Capped  ->  Applied
        code_off  64      ->  66
        left      300     ->  298
        shipping  0       ->  15
        total     300     ->  313
    ...
    total is lower for some inputs and higher for others
```

When the condition can be found, it is said. Here shipping was free from 300, and is now free from 250:

```
price: the result changes when 250 <= left_of(o) < 300, and only then (proved)
    o = Order(client: Standard, code: NoCode, goods: 299, day: 2)
        shipping  15   ->  0
        total     314  ->  299
    shipping is 15 lower there, always (proved)
    total is 15 lower there, always (proved)
```

Each function with an `ensures` is told, then each definition that was rewritten. A function has one of these answers:

- **the result changes** (or the inputs that it accepts), with inputs, and each part of the two results that is not the same. The inputs are looked for near the comparisons of both versions, and at the thresholds of the definitions that were rewritten, even when `price` reaches them through several others. They are examples: the list of what changes is not complete.
  - `only when C`: z3 proved that the result is the same for every other input that both versions accept. The result may stay the same for some inputs where C holds.
  - `when C, and only then`: it proved too that the result always changes where C holds. An amount said `always` is proved in the same way.
  - `(examples: other inputs may change in other ways)`: no condition was found, or none was proved.

  A condition is made of up to three comparisons that the two contracts make. When no comparison tells the inputs apart, the rewritten definition itself is named: `cap(o.goods) is not the same`. `in the old file` and `in the new file` say which definition is meant when the two are not the same.
  *New in 1.12.* When the text of the function is as before, the answer says where the change comes from: `this comes from left or shipping, or several of them: price itself is as before`. These are the definitions under it that were rewritten, without those proved to give the same result; with `--json`, `comes_from`. A function whose own text changed has no such line, and there is none when a type changed too.
- **nothing changes**: the contract and the definitions that it uses are the same, or z3 proved that the two contracts give the same result for every input that both accept, and accept the same inputs. A function whose text is the same is settled by the definitions under it: when each one that was rewritten is proved to give the same result, so does the function.
- **not decided**: no input was found, and nothing is proved. *New in 1.14.* An input that z3 proposes without being sure of it is run on the two versions first: it is told as a change when their results are not the same.
- **not compared**: the signature is not the same, the contract is `loose`, or the function uses a capability.

When the code of a version does not keep its contract, the results shown are read in the clauses (`result == ...`), not in the code. It is the contracts that are compared, so a loop written in another way is no difficulty. That the code of each file keeps its contracts is for `quod check` to say: an answer holds for two files that it verifies. The two files must have no interface. The seal is not looked at: the new file may have a contract that `quod check` refuses because it is no longer the sealed one.

**When a type changes**, the two versions are compared on what they have in common. Here a `Premium` client is added, and the rate is written `Loyal => 3, _ => 12`, which takes the partners too:

```
the type Client has a new case: Premium

price: the result changes only when o.client is Partner (proved)
    o = Order(client: Partner, code: NoCode, goods: 333, day: 2)
        client_off  26   ->  39
        left        307  ->  294
        shipping    0    ->  15
        total       307  ->  309
    ...
    new: Premium has no old result to compare with
```

- **A new case** of an enum has no old result: the inputs that hold it are left out, and named under `new:`. For the others the answer reads `nothing changes for the inputs that the old version accepts (proved)`. The exit code is then 1: nobody has read the rule of the new case yet.
- **A new field** of a parameter takes any value: the old result does not depend on it. A new field of the result is not compared, and is named under `new:`.
- **Fields in another order** are compared by their names.
- **A case or a field that is gone, renamed or of another type**: the functions that use the type are `not compared`, with the reason; the others are. The same is said of a function whose answer could have another meaning with the new type: one that compares whole values (`a == b`) of a type that has a new field, or keeps them in a set or a map; one that takes a type with a new case inside a map, a set or a recursive type; one whose result holds a type with a new field inside a sequence, a map or a case.

**With Git, `quod diff --git` finds the old version by itself.** Nothing is set up, and nothing is written on the disk:

```
quod diff --git                      # what is not committed yet
quod diff --git main                 # what this branch changes
quod diff --git main rules.quod      # the same, for one program (or for a folder)
quod diff --git main..feature        # what another branch changes, without checking it out
quod diff --git v1.9.0..v1.10.0      # what changed between two versions
```

Each program that changed is compared, and so is each program that imports a module that changed, even when its own text did not move: here only `shop.quod` was edited, and `git diff` says nothing of `bill.quod`.

```
rules/bill.quod (the module shop changed)

f: the result changes
    c = shop.B
        result  2  ->  3
    (examples: other inputs may change in other ways)

rules/shop.quod

rate: the result changes when c is B, and only then (proved)
    c = B
        result  2  ->  3
    the result is 1 higher there, always (proved)

2 programs touched, 2 not; compared with b21f376, 5 minutes ago, where this branch left main
```

- **The old version of a branch is the commit where it left `main`**, not `main` as it is now: what others did since is not told as a change of this branch. `A...B` is read as `A..B`. The last line names the commit and, *new in 1.13*, says how old it is: a comparison with a copy of `main` that nobody updated shows in the first look. The age raises the question and does not settle it, since the last commit of a quiet repository is old too; `git fetch`, then `quod diff --git origin/main`, settles it.
- **The new version is the files on the disk**, with what is not committed. With `A..B` it is the commit B, and the disk is not read.
- A function is told in its own file, and those whose result does not move are only counted. A new file and a deleted one are named; a renamed one is compared with what it was.
- Without a file or a folder, the programs of the current folder and of those under it are looked at.
- A module that `.gitignore` excludes is not seen, though `quod check` reads it: a change of such a module is not told.
- A program that does not load is `not compared`, and the others are. The exit code is 0 when nothing changes, 1 when something does or is new, 2 when a program is not compared or when git does not answer.

**`quod diff rules.quod`, without an old file, compares the program with the rule that a person sealed**: the contracts and the definitions are read back from `contracts.lock` (or `--lock FILE`). It tells each sealed function, with what changed in the text:

```
price: sealed, and the result changes when is_over(o) in the sealed rule and cap(o.goods) is not the same, and only then (proved)
    the definition of `cap`, which the contract calls, changed
    ...

1 of 1 sealed contract(s) changed (lock: contracts.lock)
```

`as sealed` means that the text is the same. `sealed, and nothing changes (proved for every input)` means that the text was rewritten and that no result moves. It seals nothing and accepts nothing: `quod check` refuses the program until a person seals it again, even when nothing changes. A function whose signature is not the one that was sealed is not compared. The types are read back from the lock too; a lock written by quod 1.10 or before holds none, and those of the program are taken.

## Examples of a contract

A contract can be complete, proved, and still say the wrong rule. `quod examples file.quod` (`quod_examples` through MCP) shows what each contract says on a few inputs, for the person who approves it:

```
fn refund(paid: nat, hours: nat) -> nat
  ensures hours > 48 ==> result == paid
  ensures 24 <= hours <= 48 ==> result == paid / 2
  ensures hours < 24 ==> result == 0
    paid = 100, hours = 24  ->  50     at the edge of 24 <= hours
        rule   24 <= hours <= 48
        value  paid / 2 = 100 / 2 = 50
        near   hours = 23  ->  0    since hours < 24

    paid = 100, hours = 48  ->  50     at the edge of hours > 48
        rule   24 <= hours <= 48
        value  paid / 2 = 100 / 2 = 50
        near   hours = 49  ->  100    since hours > 48
    ...
    (other cases are not shown: --function refund shows up to 20 examples)
```

Was a refund asked 48 hours before meant to be a full one? The second example answers.

- **The inputs are at the edges** of the comparisons of the contract, where the two sides are equal (`hours == 48`, or the last day of a stay equal to the first of another), then on each side of them, then at 0 for a `nat` parameter (the first index, a price of nothing), then other combinations of what the contract tests, the rarest ways through its definitions first (*new in 1.9*): an expired code, a discount that meets its cap. The definitions of the functions of the program that the contract calls are looked at too.
- **Structs are shown with their fields** (*new in 1.7*): `Line(price: 2, count: 10)`. When they do not hold on one line, each has its own: `team[0] = Person(trainee: true, this_week: 3, last_day: 1)`. When a rule is under a quantifier of an `ensures` (`forall j in 0..len(team): !before(team[j], team[result])`), what decides in `before` is looked at too: an example for the days of the week, another for two people who are equal on them.
- **Each result says where it comes from** (*new in 1.9*), all of it computed from the contract and the definitions it calls:
  - `rule` is the condition of the clause that applies, `value` its calculation, first as written, then with the values;
  - `since` gives the comparisons that decided, in the definitions too: `since 2 != 0 && 2 < 300`;
  - a result with several fields has a line for each: its value, its calculation, its conditions;
  - for a choice in a list (`forall j in 0..result: before(team[result], team[j])`), the comparison with another item, criterion by criterion;
  - `near` is an input that differs in one place (a number by one, another case of an enum) and to which another rule applies, with what changes in the result. No such line: none was found, which is not a proof that there is none;
  - `same` (*new in 1.10*) is another choice made in one place (another case of an enum, a boolean) that moves a number on the way and not the last one of the result, its total: `same   o.client = Standard  ->  still total = 95    though client_off = 0, code_off = 20`. The discount of this partner is worth nothing here, the cap is met without it. Only for a result with several numbers; a move of one or two is taken for a rounding and not shown. When the search meets such an input, it is one of the examples.
  A contract that states properties of its result (a sorted list, a rounding) has no calculation to show. In the JSON these lines are in `from`.
- **The program is verified first**, and one that is not has no examples: they would be the results of the code, not those of the contract. A complete contract accepts no other result; under a `loose`, the page says that it accepts others.
- **At most five examples a function**, for those of the file that have an `ensures` and are not private; `--function NAME` shows up to 20 for one of them. What is left out is said: edges or cases not shown, an `ensures` whose condition no example meets (`no example for ensures #1`), a function that uses a capability.
- **The choice is a search, not a proof:** examples show what a contract says on these inputs, and a rule that nobody wrote does not appear in them.

## Sealed contracts

When an agent writes both a function and its contract, the shortest way to a green check is to weaken the contract. A contract can be **sealed**: the agent can read it, and a program whose contract differs is refused before anything is proved.

- **`quod seal file.quod`** (a person runs it) writes `contracts.lock`, next to the program, with the contract of every public function that has an `ensures`, in the file and in the modules of the program that it imports (not in the standard library). `--fn NAME` (repeated) seals those functions instead, a private one included; `--remove NAME` takes one out; `--lock FILE` names another lock. Running it again keeps the other entries.
- **Before it replaces a sealed rule, it says what changes and asks** (*new in 1.11*). The answer is that of `quod diff file.quod` (see What changes between two versions):

  ```
  comparing with the sealed rule: price

  price: sealed, and the result changes when 250 <= left_of(o) < 300, and only then (proved)
      the definition of `shipping_on`, which the contract calls, changed
      o = Order(client: Standard, code: NoCode, goods: 299, day: 2)
          shipping  15   ->  0
          total     314  ->  299
      ...

  Seal this in place of the old rule? [y/N]
  ```

  Any answer but `y` or `yes` seals nothing (exit code 1). There is one question for the whole file, after all the differences; `--fn NAME` takes one rule only. A first seal, and one that changes no rule, ask nothing. When a rule cannot be compared (its signature or a type changed, or it is `loose`), it says so before the question. When sealed answers would be others, it shows the lines that go and those that come.

  - `--yes` answers in advance. The differences are still shown. It is for a script that a person wrote.
  - `--no-diff` does not compare: the comparison can take a minute on a large contract, and you may have just read it. The question is still asked, unless `--yes` is there too.
  - With no terminal to answer (a script, a pipe) and no `--yes`, nothing is replaced, and the exit code is 1.

  The question is there to be informed; it protects nothing: who can run the command can answer it.
- **What is recorded is the contract as text**, in the form that `quod` prints (spacing and comments do not matter): the signature, each `requires`, each `ensures` and the `loose`, not the `decreases`, which is an aid to the proof. A contract means what the functions it calls mean, so **the definition of each function of the program that a contract calls**, directly or through another, is part of the entry (the standard library is not: it comes with the binary). So are **the types that the contract uses** (*new in 1.11*): `Sums(a, b)` does not name its fields, and exchanging two of them would change what is promised without changing the contract. A lock written before holds no type: it stays valid, and its types are not looked at until a person seals again. The text is in the lock so that a review and `git diff` can read it, and so that the error can say what changed.
- **`quod check`, `build`, `run` and `quod mcp` refuse a program that breaks a seal**, before the types or the proofs, with the function and what changed: `the signature changed`, `the definition of `f`, which the contract calls, changed`, or `'f' was sealed in rules.quod and is no longer there` (removing a function drops its contract). A change of the clauses (`requires`, `ensures`, `loose`) is a **proposal**, below. A function that is new, a function without a seal, a private helper that no sealed contract calls, comments and spacing do not matter. `contracts.lock` is looked for next to the file; `--lock FILE` (and `quod mcp --lock FILE`, which the person who starts the server gives, out of the agent's reach) names it. When a lock applies, the summary ends with `N sealed contract(s) unchanged (lock: PATH)`, and the proposals that wait for a seal: a program without that line is not sealed.
- **An interface is sealed by its functions**, `open fn Rate.price(...)`, with their `property` clauses, which are what a caller knows; `--fn Rate` names them all. A promise is not made weaker, and a function does not become `open`, without a person. The implementations are not in the lock, the interface binds them: adding one changes no sealed contract.
- **The answers of a person are sealed too** (*new in 1.7*). A lemma without parameters speaks of particular cases, `lemma fee_answers() ensures fee(61, true) == 500 { }`: it is where the results that a person expects are kept. `quod seal` records it with the contracts (`--fn NAME` for a lemma with parameters), and a program that changes one of its clauses, adds a `requires` to it or removes it is refused: `sealed answers changed in 'fee_answers'`. The contract is corrected, not the answer. A clause added to the lemma is a proposal, which the person accepts. The lemma is proved again at each check, so its entry does not hold the public functions with an `ensures` that it calls: their code and their contracts may change as long as the answers stay true. It holds the definition of the others, those that give the answers their meaning.
- **The lock lists files**, relative to its own folder, and a program is compared with the entries of the files it is made of: a lock does not concern a program that does not hold the sealed file. An MCP call that gives its program as `source`, not as a `path`, is a draft and is compared by the file name it gives.
- **A stronger contract is proposed in place.** An agent may write another contract in the place of a sealed one, with the same signature and the same definitions under it. The usual way is to keep the sealed clauses as they are and add to them; a sealed contract that does not determine its result is completed this way, and the completeness error on a sealed function says so. `quod check` then proves that it **refines** the sealed one: the sealed `requires` imply the new ones (callers are asked nothing more), and under them the new `ensures` imply the sealed ones (nothing that was guaranteed is lost). The code is proved against the new contract, and its completeness is checked as for any function. A proposal that is proved is a warning, `proposal: ... It is not sealed yet`, and the program is verified; one that is not is an error that names the sealed clause that no longer follows, with a counterexample: `the proposed contract of 'clamp' does not refine the sealed one: sealed ensures #2 (`x > hi ==> result == hi`) does not follow from the proposed contract`, or `the proposed requires #2 does not follow from the sealed requires`.
- **A person accepts it** with `quod seal --accept file.quod`: the program is checked, and the proposals it proves are sealed, nothing else (`--fn NAME` to accept some of them). When it replaces a sealed rule, it shows the difference and asks, as above; `--accept` chooses what is sealed, `--yes` answers the question, and one does not stand for the other. An agent that finds a sealed contract too hard makes the code meet it, or says so; it does not weaken it, and a weaker contract is refused.
- **The program is asked for by the name of its file** (*since 1.13*): `Rules.quod` for a file named `rules.quod`, which Windows and macOS accept, is an error, since the seal is found by that name.
- **How to protect a seal.** Give `contracts.lock` a CODEOWNERS rule, or keep it in a folder that the agent cannot write: whoever can write it can change it, and the change shows as one more file in a review. A seal does not cover the options of a build (the time budget, `--require-contracts`) or the standard library. The tool that checks the program must be the one that reads the lock: an agent that can run any other checker is not held by it. **A seal holds the contract, not the code**: under a sealed contract that leaves the result free, the body can change what it computes and stay verified. That freedom is what a proposal takes away, and a person who holds a loose seal reads the changes of the code as well.

## Diagnostics

Human-readable by default, JSON with `--json`. One entry per finding:

```json
{
  "file": "sums.quod", "fn": "sum_to", "line": 7, "col": 3, "endLine": 7, "endCol": 30,
  "kind": "proof | completeness | type | syntax | contract | loose | review",
  "status": "refuted | underspecified | contradictory | inconclusive | not-attempted | error | ...",
  "severity": "error | warning | note",
  "property": "invariant #2 is preserved by the loop body",
  "counterexample": { "n": "2" },
  "witness": { "x": "0", "result_a": "0", "result_b": "-1" },
  "evidence": "run | solver | unconfirmed",
  "reason": "timeout | incomplete quantifiers | ...",
  "message": "..."
}
```

- `counterexample` (a proof obligation): the inputs that break it. `witness` (completeness): the
  input and the two different results the contract accepts (the input alone when it is `contradictory`).
- `story`, or `noStory` (*new in 1.12*): how the program itself reaches such a counterexample, see below.
- `evidence`, with a counterexample: `run` (the function was run on these inputs and the
  obligation broke: certain), `unconfirmed`, `solver`. A model the solver finds is run too: if the
  obligation breaks, the evidence is `run`; if the run breaks nothing, the model is a state the code
  does not reach (an invariant too weak to prove the obligation, typically), and the diagnostic is
  `inconclusive` and `unconfirmed`; `solver` when the model cannot be run. A candidate model of an
  `unknown` is `unconfirmed` too.
- `reason`, when the solver gave no verdict: `timeout`, or what it says (`incomplete
  quantifiers`, `incomplete (theory arithmetic)`...). In text mode, shown after `solver:`.
- Notes (`severity: note`, not printed in text mode) tell a reviewer what the proofs cannot vouch
  for: the style of each contract (`contract`), each `loose` and its relation (`loose`), and each
  function the contracts are stated with, directly or through the expression functions they call
  (`review`, with `property: "used by the contracts of f, g"`): a determined contract can still
  describe the wrong function. The summary line lists them:
  `...; loose: binary_search; to review with the contracts: sum (prefix_sums, range_sum)`.
- **The counts of the summary.** `2 of 2 contract(s) determine their result (1 of them up to a declared 'loose')`: one of
  the two still allows several results, those that its `loose` accepts. `how the contracts are stated` sorts the contracts
  by what they say: `by properties` (facts about the result), `by a model` (the result is that of a simpler function),
  `restating the body` (the `ensures` repeats the code: the proof shows little), `missing (no ensures)`, `promised by
  lemmas only`. It is a guide for a review, not a verdict.
- An error of syntax or type shows its line, with a mark under the place, in text mode (*new in 1.9*).

### The story of a counterexample

*New in 1.12.* A function that takes a struct and gives one back can be refused on a value that the program may never make. `quod check` then looks for the calls that lead to a failure:

```
card.quod(31,7): error: in pay: cannot prove: postcondition (ensures #1): it fails when the function runs on the inputs below
    counterexample: s = Shop(49, -5, 51, true, false), t = B, amount = 50
    it can happen, in 4 steps:
      new_card()     Shop(balance: 50, seen_a: 0, seen_b: 0, paid_a: false, paid_b: false)
      1. look(A)     seen_a: 0 -> 50
      2. look(B)     seen_b: 0 -> 50
      3. pay(A, 1)   balance: 50 -> 49, paid_a: false -> true
      4. pay(B, 50)  balance: 49 -> -1, paid_b: false -> true
```

- **Where it starts and what may happen are read in the program.** A story starts with a function that returns the struct without receiving one (`new_card`), goes on with functions that receive one and return one (`look`, `pay`), and ends with the refused function. A single `fn step(s: Shop, e: Event) -> Shop` with an enum of events works too. Every call keeps its `requires`.
- **A story means that the code, or a `requires` along the way, is to be corrected.** It ends where the same clause breaks, maybe on other values than the counterexample above it.
- **`no story leads there` means that the contract may be too weak.** If the program never makes such a value, say so: in the `requires` of the function, and in the `ensures` of those that return one. It is not a proof that there is no story: the search tries the numbers written in the program, their neighbours and the small ones, the shortest stories first, and stops at a fixed amount of work. The verdict does not change: the function is refused until it is proved.
- **The functions that count** take no capability, are not lemmas nor `spec fn`, and return the struct itself, not an `Option` or a tuple of it. An expression function without a contract can start a story but is not one of its steps. Neither is a function that plays a whole list of events.
- **The order of events is proved, not concurrency.** Each call happens as a whole: the program around it (a transaction, a lock) has to guarantee that.
- With `--json`, `story` lists the calls: `{ "call": "new_card()", "state": "..." }`, then `{ "call": "look(A)", "change": "seen_a: 0 -> 50" }`.

## Command line

```
quod start   # write a small example in the folder quod-start, and say what to do with it
quod check file.quod [--json] [--z3 PATH] [--timeout SECONDS] [--budget SECONDS] [--require-contracts]
quod build file.quod [--target python|csharp|rust] [--int 64|big] [--namespace NAME] [--check-requires all] [-o DIR] [--runtime-checks] [--require-contracts] [--skip-proofs] [--json]
quod run file.quod [--function NAME] [--files DIR] [--allow-host HOST] [--header HOST LINE] [--allow-program NAME=PATH] [-- ARGS]   # check, then run main(c: console.Console) and print what it writes; --allow-host: a host that its requests may reach (none by default); --allow-program: a program that it may run under NAME (none by default); ARGS: given to a main that takes args: seq<string>, and an int main returns last is the exit code
quod run file.quod --function NAME -- VALUES   # check, then call NAME with one value per parameter, and print what it returns
quod seal file.quod [--fn NAME]... [--remove NAME]... [--lock FILE] [--accept] [--yes] [--no-diff]   # a person records the contracts in contracts.lock (see Sealed contracts); check, build, run and mcp then refuse a contract that is not the sealed one or a proved refinement of it; --accept seals the proved proposals only; --yes answers in advance the question asked before a sealed rule is replaced; --no-diff does not compare them first; --lock FILE names the lock
quod examples file.quod [--function NAME] [--json]   # check, then show what each contract says, on inputs at the edges of its comparisons
quod diff old.quod new.quod [--function NAME] [--json]   # say which results change between two versions of a program (see What changes between two versions); exit code 0 when nothing changes, 1 when something does, is new or is not decided, 2 when the files cannot be compared
quod diff --git [VERSION] [FILE] [--json]   # the same, for each program that changed since that version in Git (HEAD by default), or that imports a module that changed; A..B compares two versions
quod mcp [--require-contracts] [--lock FILE]  # check, build, run, examples and the reference, served to an AI agent (MCP, stdio)
quod reference [SECTION]   # the language reference, or one section of it
quod contract file.quod cases.json --function NAME   # evaluate a contract on given arguments and results
```

A program in which no function says anything of its result (no `ensures`, no `property`, the standard library aside) is not
called `verified`: `quod check` answers `nothing is promised`, with the number of obligations proved (indexes, divisions,
calls). It is not an error: the exit code is 0, and `quod build` builds it.

`z3` is looked up next to `quod`, then in `QUOD_Z3`, then on `PATH`.

`--timeout` limits each try of the solver on a proof obligation (10 s by default). The limit is a count of the solver's operations, 4000 per millisecond, not a time: a loaded or slower machine gives the same verdict, only later. Operations on large products or remainders are slower: a try can last up to 16 times the seconds given, 160 s by default, and is then cut (an obligation
gets a second try, on a fresh solver, only when the first gave up quickly, not after a timeout); `--budget` limits the whole check
(300 s by default, 0 for none), since an agent waits for the whole of it before going on.
Functions are checked in the order of the file. The obligations left when the budget is used
up are not sent to the solver: one diagnostic per function reports how many, with the status
`not-attempted` (and `reason: budget`), distinct from a solver timeout; a completeness check
left for lack of time is a warning with the same status. A termination proof left for lack
of time is not proved: the function's definition stays unknown to the solver.

## Python backend

- One Python module per Quod file. Each function is a public `def name`, which puts its arguments
  in shape once, and an implementation `_quod_f_name`, which Quod code calls (recursion included),
  type hints included. Lemmas are not generated.
- `seq<T>` is a Python `list` (accepted as any sequence on input), tuples are tuples, `int`/`nat`
  are `int`, `bool` is `bool`.
- `quod build` generates code only for a program that verifies. With `--runtime-checks`, a function
  whose proofs fail is still built, and its contracts (requires, ensures, invariants before each
  iteration and after the last one, asserts) are checked at run time, and so is what a type promises:
  an `i32` or `i64` result of an operation, the `nat` an `int` becomes, a conversion. They raise
  `AssertionError` and are not Python `assert`s, so `python -O` keeps them. So are the functions that
  rest on such a function, and those it calls. A contract found underspecified blocks the build: no
  run-time check can tell that a result is the intended one. When the solver cannot decide, it is a
  warning.
- **A Python caller proves nothing.** A public function checks its `requires` without quantifier or call, and
  that a `nat` parameter is `>= 0` (`ValueError`). A list of `nat` counts as quantified. The others stay the caller's duty, and its docstring says so, and `quod build` names these functions in a warning; `--check-requires all` checks them
  too, at their cost. Calls between Quod functions check nothing.
- In such a function, indexing and slicing check their bounds (Python would wrap a negative index
  and clamp a slice), and a division by zero raises `ZeroDivisionError`. A `nat` that would be
  negative is not checked.
- Proved `ensures` produce no runtime code, only the function's docstring.
- Quod semantics where Python differs: Euclidean `/` and `%` (`_quod_div`, `_quod_mod`), and
  sequences that never change. A list argument is not copied (the generated code never mutates
  an argument): O(1) on entry, so a binary search stays O(log n). A tuple is converted to a list;
  a sequence of tuples or of sequences is rebuilt at the public boundary (O(n)), since its elements
  may come as lists. A mutable local extended with `x = x + [e]` becomes `x.append(e)` when no
  other variable, argument, tuple or sequence can share its list: a loop that builds a sequence
  stays O(n), not O(n²). As arguments are not copied, a function that returns an argument as it
  is (`fn id(xs: seq<int>) -> seq<int> { xs }`) gives the Python caller its own list back: changing
  it afterwards changes the caller's input too, as with any Python function. Builtins are aliased (`_quod_len`...), so a
  Quod function named `len` or `list` shadows nothing the generated code needs. A name that is a
  Python keyword gets a trailing `_`.
- Known limit: recursion is Python recursion (default depth 1000). **A valid input can give a different answer by
  backend:** a recursion too deep raises in Python at about 1000 calls, in `quod run` at 10000 nested calls, in `quod_run` (which checks each contract on the way) at 400 (the message names the function), and in C# much further. A `run_by` loop has no such limit in any of them.

## C# backend

- One class per Quod file (`--namespace`, `Quod.Generated` by default), in `Name.g.cs`. The code uses
  the standard library only, and compiles with C# 7.3, so with .NET Framework 4.7.2 as with .NET Core and later.
  A project on .NET Framework needs no extra reference for integers.
- **The C# version** is `--csharp-version V` (`7.3`, `8` to `14`, or `latest`; `latest`, the newest the generator
  knows, is the default; `quod_build` has `csharp_version`). It changes how the file reads, not what it does: from 8,
  `#nullable enable`, so that a caller's compiler sees a `string` as never null (it never is); from 10, a file-scoped
  namespace (`namespace N;`). The behavior is the same in every version, which the tests check by running the same
  programs compiled with C# 7.3, 8 and 14. **Code for an older project** (.NET Framework 4.7.2) is asked for with
  `--csharp-version 7.3`. Quod.Build gives each project its own `LangVersion` (7.3 for an old-style project, which says
  none); `QuodCSharpVersion` overrides it.
- Each function is a public method in PascalCase and a private implementation `_quod_f_name`, which
  Quod code calls. Lemmas are not generated. Two functions with the same public name are refused.
- `int` and `nat` are `long`, computed in `checked` (an overflow raises `OverflowException`; use `i64` to have it proved impossible), `bool` is `bool`, `seq<T>` is `IReadOnlyList<T>` (not copied on entry),
  tuples are `ValueTuple`. Equality is structural; `/` and `%` are Euclidean.
- **A C# caller proves nothing.** A public method checks `null` for its sequences, its `requires` without
  quantifier or call, and that a `nat` parameter is `>= 0` (`ArgumentException`). A list of `nat` counts as quantified. The others stay the caller's duty, and its comment says so, and `quod build` names these functions in a warning;
  `--check-requires all` checks them too, at their cost, and so does defining `QUOD_CHECK_REQUIRES` in the calling
  project. Calls between Quod functions check nothing.
- A method with a list of integers has two more forms, for `int` and `long`: the list is seen as Quod's, not copied.
- A recursive function calls `EnsureSufficientExecutionStack`: too deep a recursion raises an exception
  instead of ending the process.
- With `--runtime-checks`, unproved contracts and what a type promises raise `QuodContractException` (an operation on `i32` or `i64` is computed without bounds, then checked), and the bounds of a list always raise.
- The generator is not proved. The generated code is tested against the evaluator on the programs of the
  repository, for both targets, and against the hidden tests of VerifBench.

## Rust backend

- One file per module (`app.rs`, `option.rs`...), to declare side by side in a crate (`mod app; mod option;`). The small
  runtime, `quod_rt`, is in the file of the root module. Only Rust's standard library is needed, except for the network:
  a program that imports `net` needs `ureq = "2"`, and `quod build` says so.
- Each function is a public `pub fn name`, which checks what it can of its `requires`, and an implementation
  `quod_f_name`, which Quod code calls. Lemmas are not generated. A name that is a Rust keyword is written `r#type`.
- `int` and `nat` are `i64`, computed with checked operations (an overflow panics; use `i64` to have it proved
  impossible); `--int big` makes them an exact `Int` of the runtime. `i32`, `i64` and `bool` are native, `/` and `%`
  are Euclidean, tuples are tuples.
- `seq<T>`, `map<K, V>` and `set<T>` are `Seq<T>`, `Map<K, V>` and `Set<T>` of the runtime, and `string` is a
  `Seq<char>` (`quod_rt::text("abc")`). They are read as a `Vec`, a `BTreeMap` and a `BTreeSet`, and are made from them
  with `into()`. They are shared until one is changed: a copy costs a pointer. The count is an `Rc`, so they do not go from one
  thread to another.
- Structs and enums derive `Clone`, `Debug`, `Eq`, `Ord` and `Hash`; a field that holds its own type is shared too. A parameter that is
  not a number is borrowed (`&T`).
- **A Rust caller proves nothing.** A public function checks its `requires` without quantifier or call, and that a `nat`
  is `>= 0`: it panics otherwise. The others stay the caller's duty: the comment of the function says so, and `quod build` names these
  functions in a warning. `--check-requires all` does not add them in Rust.
- With `--runtime-checks`, unproved contracts and what a type promises panic, with the values.
- Recursion is Rust recursion: one too deep for the stack ends the process. Give a deep one a large stack
  (`std::thread::Builder::stack_size`), or a `run_by` loop.
- A value of a recursive type is freed by recursion too: a chain of some hundreds of thousands of values needs the same large stack.
- A `requires` checked at the entry of a public function is computed on 64 bits, without `--int big`: `a + b >= 0` on two large `i64` panics
  before the function runs. C# does the same, with an `OverflowException`.
- The generator is not proved to keep the meaning of a program: it is tested against the evaluator, as the two others are.
  Its largest test is the compiler, which is generated by it.

## Example

```rust
fn binary_search(xs: seq<int>, target: int) -> int
  requires forall i in 0..len(xs): forall j in i..len(xs): xs[i] <= xs[j]   // sorted
  ensures -1 <= result && result < len(xs)
  ensures result >= 0 ==> xs[result] == target
  ensures result == -1 ==> forall i in 0..len(xs): xs[i] != target
  loose (r1, r2) => (r1 == -1) == (r2 == -1)   // any index of a duplicate will do
{
  let mut lo = 0;
  let mut hi = len(xs);
  while lo < hi
    invariant 0 <= lo && lo <= hi && hi <= len(xs)
    invariant forall i in 0..lo: xs[i] < target
    invariant forall i in hi..len(xs): xs[i] > target
    decreases hi - lo
  {
    let mid = lo + (hi - lo) / 2;
    if xs[mid] < target { lo = mid + 1; }
    else if xs[mid] > target { hi = mid; }
    else { return mid; }
  }
  return -1;
}
```
