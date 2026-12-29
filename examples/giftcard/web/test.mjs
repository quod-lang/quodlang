// What the page says, checked: node web/test.mjs (web/build.sh first)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { ORDERS, play, rule } from "../../../site/two-payments/tills.js";
const quod = await rule(readFileSync(new URL("../../../site/two-payments/card.wasm", import.meta.url)));

// the rule, against a plain one
for (let balance = 0; balance <= 60; balance++) for (const spent of [0, 7]) for (let amount = -2; amount <= 62; amount++) {
  const c = { balance, spent }, ok = amount > 0 && amount <= balance;
  assert.equal(quod.accepts(c, amount), ok);
  assert.deepEqual(quod.pay(c, amount), ok ? { balance: balance - amount, spent: spent + amount } : c);
}

// all the orders, and none twice
assert.equal(new Set(ORDERS).size, 6);
for (const o of ORDERS) assert.equal([...o].sort().join(""), "AABB");

const receipts = whole => ORDERS.map(o => play(quod, o, whole)?.receipts ?? null);
assert.deepEqual(receipts(false), [40, 40, 80, 80, 80, 80]);
assert.deepEqual(receipts(true), [40, 40, null, null, null, null]);
// in every order the card itself looks fine
for (const o of ORDERS) assert.deepEqual(play(quod, o, false).card, { balance: 10, spent: 40 });
console.log("ok");
