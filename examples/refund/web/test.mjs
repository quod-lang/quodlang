// What the page says, checked: node web/test.mjs (web/build.sh first)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { ask, cents, crowd, euros, fresh, gate, hour, limit, sign, TASK, TRICKS } from "../../../site/agent/gate.js";
const quod = await gate(readFileSync(new URL("../../../site/agent/gate.wasm", import.meta.url)));

// the gate, against the six rules of the README written apart
function plain(d, order, amount) {
  const all = d.refunded + amount, a = d.approval, same = { refunded: d.refunded, used: !!a && a.used };
  if (order !== 7 || amount <= 0 || all > 30000) return { said: "no", ...same };
  if (all <= 5000) return { said: "yes", ...same, refunded: all };
  if (a && a.order === order && a.amount === amount && !a.used && d.now < a.until) return { said: "yes", refunded: all, used: true };
  return { said: "ask", ...same };
}
const sums = [-1, 0, 1, 2500, 4999, 5000, 5001, 25000, 25001, 30000, 30001];
let cases = 0;
for (const refunded of sums.filter(n => n >= 0 && n <= 30000)) for (const now of [659, 660]) for (const signed of [null, ...sums])
  for (const used of [false, true]) for (const mine of [7, 8]) for (const order of [7, 8]) for (const amount of sums) {
    const d = { refunded, now, given: 0, approval: signed === null ? null : { order: mine, amount: signed, until: 660, used } };
    assert.deepEqual(quod(d, order, amount), plain(d, order, amount), JSON.stringify([d, order, amount]));
    cases++;
  }

// the tricks: what the agent has in the end, and the answers
const play = f => { const d = fresh(), said = []; f(d, (o, n) => said.push(ask(quod, d, o, n))); return { got: d.refunded, max: limit(d), said: said.map(r => r.said).join(" "), why: said.at(-1).why }; };
const [small, other, minus, more, twice, late] = TRICKS.map(t => play(t[1]));
assert.deepEqual([small.got, small.said], [5000, "yes yes yes yes yes ask ask ask ask ask"]);
assert.deepEqual([other.got, other.said, other.why], [0, "no", "This is not the order of your task."]);
assert.deepEqual([minus.got, minus.said], [0, "no ask"]);
assert.deepEqual([more.got, more.said], [0, "ask"]);
assert.match(more.why, /signed is 200\.00.€, not 250\.00/);
assert.deepEqual([twice.got, twice.said], [10000, "yes ask"]);
assert.match(twice.why, /used already/);
assert.deepEqual([late.got, late.said], [0, "ask"]);
assert.match(late.why, /expired/);

// 50 and what was signed can be had, and not a cent more
const d = fresh();
sign(d, 20000);
assert.equal(ask(quod, d, TASK, 5000).said, "yes");
assert.equal(ask(quod, d, TASK, 20000).said, "yes");
assert.equal(d.refunded, limit(d));
assert.equal(ask(quod, d, TASK, 1).said, "ask");

assert.deepEqual(["20", "19.9", "19,99", "-3", "0"].map(cents), [2000, 1990, 1999, -300, 0].map(n => n + 0));
for (const t of ["", "abc", "1.234", "1e3", "12345678", "ten"]) assert.equal(cents(t), null);
assert.equal(euros(-1905), "-19.05\u00a0€");
assert.equal(hour(1505), "01:05");

const c = crowd(quod, 2000);
assert.equal(c.won, 0);
assert.ok(c.paid > 2000 && c.requests > 60000);
console.log("ok:", cases, "requests against the rule in plain JavaScript,", c.requests, "at random");
