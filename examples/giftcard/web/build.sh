#!/bin/bash
# The rule as WebAssembly, for the page of the site (site/two-payments/index.html). Needs: rustup target add wasm32-unknown-unknown
# src/card.rs is what quod generates: quod build ../card.quod --target rust -o src
set -e
cd "$(dirname "$0")"
cargo build --release --target wasm32-unknown-unknown
cp target/wasm32-unknown-unknown/release/giftcard_web.wasm ../../../site/two-payments/card.wasm
