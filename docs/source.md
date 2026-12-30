# The sources

| Folder of this repository | Content |
|---|---|
| [selfhost/](../selfhost/) | The compiler **written in Quod** and verified, which is the `quod` you download: from the lexer to the verifier, and the Python, C# and Rust generators; compiled to native code through its own Rust generator ([notes](../selfhost/NOTES.md)) |
| [src/Quod/](../src/Quod/) | The first compiler, in **F#**, kept as it was at 1.3 and still tested: parser, type checker, verifier (Z3 through SMT-LIB), completeness check, Python, C# and Rust backends, MCP server |
| [tests/](../tests/) | The compiler's tests (xUnit), among them differential tests of the generated Python and Rust against the evaluator |
| [spec/](../spec/) | The language: [reference](../spec/quodlang.md) (what exists, kept up to date), [kernel draft](../spec/kernel.md) (where it is going) |
| [examples/](../examples/) | Programs that verify, [programs that must be rejected](../examples/bugs/), [a Tetris with its rules proved](../examples/tetris/) and [a business quote](../examples/quote/), in Python, C# and Rust, and [a gift card on a database](../examples/giftcard/) that two tills use at once, and [the gate in front of an agent](../examples/refund/) that asks for refunds |
| [bench/](../bench/) | **VerifBench**: Phase 0 (Python vs Dafny, written by agents), and [the six tasks in Quod](../bench/quod/), by hand and by an agent |

## Building it

The `quod` of the releases is the compiler in [selfhost/](../selfhost/), built by the release workflow. What follows
builds the first compiler, in F#, which gives the same results. To build it from source, you need the [.NET 10 SDK](https://dotnet.microsoft.com/download) and the
native toolchain that Native AOT uses (on Windows, the C++ tools of Visual Studio), and
[Z3](https://github.com/Z3Prover/z3/releases) to verify (on the `PATH`, next to `quod`, or in
`QUOD_Z3`; the releases use 4.12.1, also on PyPI as `z3-solver`).

```bash
dotnet publish src/Quod -c Release -r win-x64 -o artifacts/aot
```

Use `linux-x64` or `osx-arm64` for another system. Then:

```bash
artifacts/aot/quod check examples/binary_search.quod
```

Without access to NuGet (offline, or a restricted network), Native AOT is out of reach: it needs
the ILCompiler package. Build a plain .NET program instead, which needs no package to download
(FSharp.Core comes with the SDK, in `sdk/<version>/FSharp/library-packs`), and run it with the
.NET 10 runtime:

```bash
dotnet build src/Quod -c Release -p:PublishAot=false
dotnet src/Quod/bin/Release/net10.0/quod.dll check examples/binary_search.quod
```
