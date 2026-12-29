#!/bin/bash
# The gate as WebAssembly, for the page of the site (site/agent/index.html). Needs: rustup target add wasm32-unknown-unknown
# src/refund.rs is what quod generates: quod build ../refund.quod --target rust -o src
set -e
cd "$(dirname "$0")"
cargo build --release --target wasm32-unknown-unknown
cp target/wasm32-unknown-unknown/release/refund_web.wasm ../../../site/agent/gate.wasm
