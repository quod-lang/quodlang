#!/bin/bash
# The rules as WebAssembly, for the page of the site (site/tetris/index.html). Needs: rustup target add wasm32-unknown-unknown
set -e
cd "$(dirname "$0")"
cargo build --release --target wasm32-unknown-unknown
cp target/wasm32-unknown-unknown/release/tetris_web.wasm ../../../site/tetris/tetris.wasm
