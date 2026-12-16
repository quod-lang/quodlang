# The compiler in Quod, built to Rust

The commands are written in Quod (`selfhost/command.quod`). `src/` here holds what is not generated:
`driver.rs` (z3 behind one function of text, and a check whose progress is told), `host.rs` (the
exports of the WebAssembly module of the playground) and `bin/quod/` (what the native `quod` gives
the commands: the arguments, the environment, the capabilities, z3 as a process; and the threads of
`quod mcp`). `build.rs` puts the standard library into the binary. The rest of the crate is generated:

    quod build selfhost/quod.quod --target rust --int big --skip-proofs -o selfhost/rust/src

then a `lib.rs` declaring each module (`pub mod driver; pub mod host;` and those generated).
`cargo build --release --bin quod` for the native compiler, or
`--lib --target wasm32-unknown-unknown` for the playground (`cargo-config.toml` goes to
`.cargo/config.toml`: a stack of 64 MB in the module's memory). `../../playground/build.sh` does
the latter and gathers the playground.

    quod check FILE [--json] [--timeout S] [--budget S] [--function NAME] [--reverify] [--z3 PATH]
               [--require-contracts] [--smt-log FILE] [--format msbuild]
    quod build FILE [-o DIR | --output-file FILE] [--skip-proofs] [--budget S] [--reverify] [--target python|csharp|rust] [--int big]
               [--namespace NAME] [--csharp-version V] [--check-requires all]

The proofs of the imported modules are kept in `.quod-cache/proofs` beside the program
(`--reverify`: prove them again).

z3 is taken from `--z3`, beside the binary, `$QUOD_Z3`, then the PATH.
