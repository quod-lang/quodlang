#!/bin/bash
# Builds the playground: the page and its worker (web/index.html, worker.js), the compiler in Quod as
# WebAssembly (quodself.wasm), z3.wasm (built by z3/build.sh), the standard library and the examples.
# By default into playground/dist (with the site's style.css next to it, as on the site); give
# site/playground to publish it with the site.
#
#   playground/build.sh [Z3WASM [OUT]]   Z3WASM: the folder of z3.js and z3.wasm (default C:/outils/z3wasm)
set -e
R=$(cd "$(dirname "$0")/.." && pwd)
Z3WASM=${1:-C:/outils/z3wasm}
HOST=$R/selfhost/rust
OUT=${2:-$R/playground/dist/playground}

# the compiler in Quod, built to Rust (exact integers: a run may go past 64 bits)
dotnet "$R/src/Quod/bin/Release/net10.0/quod.dll" build "$R/selfhost/quod.quod" --target rust --int big --skip-proofs -o "$HOST/src" > /dev/null
( cd "$HOST/src" && for f in *.rs; do [ "$f" = lib.rs ] || echo "pub mod ${f%.rs};"; done ) > "$HOST/src/lib.rs"
mkdir -p "$HOST/.cargo" && cp "$HOST/cargo-config.toml" "$HOST/.cargo/config.toml"
( cd "$HOST" && cargo build --release --lib --target wasm32-unknown-unknown )

mkdir -p "$OUT/lib" "$OUT/examples"
cp "$R/playground/web/index.html" "$R/playground/web/worker.js" "$R/playground/web/process.js" "$HOST/target/wasm32-unknown-unknown/release/quodself.wasm" "$OUT/"
[ -f "$OUT/../style.css" ] || cp "$R/site/style.css" "$OUT/../"
cp "$Z3WASM/z3.js" "$Z3WASM/z3.wasm" "$OUT/"
cp "$R"/stdlib/*.quod "$OUT/lib/"
( cd "$R/stdlib" && ls *.quod ) > "$OUT/lib/list.txt"
cp "$R/examples/binary_search.quod" "$R/examples/prefix_sums.quod" "$R/examples/trees.quod" \
   "$R/examples/bugs/clamp_weak.quod" "$R/examples/bugs/max_index_bug.quod" "$OUT/examples/"
echo "built $OUT"
