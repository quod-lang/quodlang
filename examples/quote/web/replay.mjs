// The answers of the WebAssembly that the page uses, an order per line: node web/replay.mjs WASM < orders (see test.py)
import { readFileSync, writeSync } from "node:fs";
import { engine } from "../../../site/quote/engine.js";
const quod = await engine(readFileSync(process.argv[2]));
const orders = readFileSync(0, "utf8").trimEnd().split(/\r?\n/);
const units = [1, 9, 10, 49, 50, 99, 100, 10000].map(quod.units).map(u => u.join(" "));
const out = Buffer.from([quod.rates().join(" "), units.join(";"), ...orders.map(quod.answer)].join("\n") + "\n");
for (let at = 0; at < out.length;) at += writeSync(1, out, at);
