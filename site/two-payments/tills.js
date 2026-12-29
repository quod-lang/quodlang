// Two tills and one card. The rule of the card is the proved one (card.wasm, from examples/giftcard/card.quod); what this file
// plays is the world around it: who reads, who writes, and when. Used by the page, and by examples/giftcard/web/test.mjs.
export const LOADED = 50, AMOUNT = 40;
export const ORDERS = ["AABB", "BBAA", "ABAB", "ABBA", "BABA", "BAAB"];

export async function rule(bytes) {
  const quod = (await WebAssembly.instantiate(bytes)).instance.exports;
  return {
    accepts: (c, amount) => quod.accepts(c.balance, c.spent, amount) !== 0,
    pay: (c, amount) => ({ balance: quod.balance_after(c.balance, c.spent, amount), spent: quod.spent_after(c.balance, c.spent, amount) }),
  };
}

export const fresh = () => ({ card: { balance: LOADED, spent: 0 }, seen: {}, steps: { A: 0, B: 0 }, accepted: {}, lock: null, receipts: 0 });

// a till may move unless it is done, or another one is in the middle of its transaction
export const waits = (s, till, whole) => whole && s.lock !== null && s.lock !== till && s.steps[till] < 2;
export const can = (s, till, whole) => s.steps[till] < 2 && !waits(s, till, whole);

export function move(rule, s, till, whole) {
  if (s.steps[till] === 0) {
    s.seen[till] = s.card;
    if (whole) s.lock = till;
  } else {
    s.accepted[till] = rule.accepts(s.seen[till], AMOUNT);
    if (s.accepted[till]) {
      s.card = rule.pay(s.seen[till], AMOUNT);
      s.receipts += AMOUNT;
    }
    s.lock = null;
  }
  s.steps[till]++;
}

// the shop after these moves, or null when a till would have had to wait
export function play(rule, order, whole) {
  const s = fresh();
  for (const till of order) {
    if (!can(s, till, whole)) return null;
    move(rule, s, till, whole);
  }
  return s;
}
