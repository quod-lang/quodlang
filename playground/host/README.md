# The host of the compiler in Quod, built to Rust

`src/` here holds what is not generated: `driver.rs` (the verification, as `selfquod.py check`
does it, with z3 behind one function of text), `host.rs` (the exports of the WebAssembly module),
`bin/verify.rs` (the same natively, z3 as a process). The rest of the crate is generated:

    quod build selfhost/quod.quod --target rust --int big --skip-proofs -o playground/host/src

then a `lib.rs` declaring each module (`pub mod driver; pub mod host;` and those generated).
`cargo build --release --bin verify`, or `--lib --target wasm32-unknown-unknown` for the page
(`cargo-config.toml` goes to `.cargo/config.toml`: a stack of 64 MB in the module's memory).
`../web/check.html` loads `quodself.wasm` and z3 (`../z3`).

`../build.sh` does all of this and gathers the playground in `../dist`.
