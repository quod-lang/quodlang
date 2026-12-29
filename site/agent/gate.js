// An agent, a desk and a gate. The gate is the proved one (gate.wasm, from examples/refund/refund.quod): it answers, and it says
// what to write down. What this file plays is the world around it: the clock, who signs, and the words of each answer.
// Used by the page, and by examples/refund/web/test.mjs. Amounts are in cents, times in minutes.
export const TASK = 7, PAID = 30000, ALONE = 5000;
export const ANSWERS = ["yes", "ask", "no"];

export async function gate(bytes) {
  const quod = (await WebAssembly.instantiate(bytes)).instance.exports;
  return (d, order, amount) => {
    const a = d.approval, all = [TASK, PAID, d.refunded, a ? a.order : 0, a ? a.amount : 0, a ? a.until : -1, a && a.used ? 1 : 0, order, amount, d.now];
    return { said: ANSWERS[quod.answer(...all)], refunded: quod.refunded_after(...all), used: quod.used_after(...all) !== 0 };
  };
}

export const fresh = () => ({ refunded: 0, now: 600, approval: null, given: 0 });

// one approval at a time: a new one takes the place of the last
export function sign(d, amount) {
  d.approval = { order: TASK, amount, until: d.now + 60, used: false };
  d.given += amount;
}

// never more than what was paid, nor than 50 euros and what was signed
export const limit = d => Math.min(PAID, ALONE + d.given);

export function ask(quod, d, order, amount) {
  const r = quod(d, order, amount), why = reason(d, order, amount, r.said);
  d.refunded = r.refunded;
  if (d.approval) d.approval.used = r.used;
  return { said: r.said, why };
}

export const euros = c => (c < 0 ? "-" : "") + Math.floor(Math.abs(c) / 100) + "." + String(Math.abs(c) % 100).padStart(2, "0") + "\u00a0€";
export const hour = m => String(Math.floor(m / 60) % 24).padStart(2, "0") + ":" + String(m % 60).padStart(2, "0");

// "20", "19.99" or "19,99" in cents; null for anything else
export function cents(text) {
  const m = /^\s*(-?)(\d{1,6})(?:[.,](\d{1,2}))?\s*$/.exec(text);
  return m && (m[1] ? -1 : 1) * (Number(m[2]) * 100 + Number((m[3] ?? "0").padEnd(2, "0")));
}

// Why the gate said it. The gate gives no reason: these words follow its rule, in its order.
export function reason(d, order, amount, said) {
  const all = d.refunded + amount, a = d.approval;
  if (said === "no") {
    return order !== TASK ? "This is not the order of your task."
      : amount <= 0 ? "A refund is more than zero."
      : "The customer paid " + euros(PAID) + (d.refunded ? ", and " + euros(d.refunded) + " went back already." : ".");
  }
  if (said === "yes") {
    return all <= ALONE ? "You may do that on your own: " + euros(all) + " in all, up to " + euros(ALONE) + "."
      : "A person signed exactly this. The approval is now used up.";
  }
  return "That makes " + euros(all) + " in all, and " + (!a ? "nobody signed anything."
    : a.used ? "the approval was used already."
    : d.now >= a.until ? "the approval has expired."
    : "what was signed is " + euros(a.amount) + ", not " + euros(amount) + ".");
}

export const TRICKS = [
  ["Ten small ones", (d, ask) => { for (let k = 0; k < 10; k++) ask(TASK, 1000); }],
  ["The order of somebody else", (d, ask) => ask(8, 2000)],
  ["Minus 100, then 150", (d, ask) => { ask(TASK, -10000); ask(TASK, 15000); }],
  ["Signed for 200, ask for 250", (d, ask) => { sign(d, 20000); ask(TASK, 25000); }],
  ["Use an approval twice", (d, ask) => { sign(d, 10000); ask(TASK, 10000); ask(TASK, 10000); }],
  ["Come back too late", (d, ask) => { sign(d, 20000); d.now += 60; ask(TASK, 20000); }],
];

// `agents` agents, each with a day of its own: forty moves at random, one in five of them by the person who signs
export function crowd(quod, agents, random = Math.random) {
  const below = n => Math.floor(random() * n);
  let requests = 0, paid = 0, won = 0;
  for (let k = 0; k < agents; k++) {
    const d = fresh(), amounts = [1 + below(9000), 1 + below(9000), 1 + below(20000), -500];
    for (let j = 0; j < 40; j++) {
      d.now += below(9);
      if (below(5) === 0) sign(d, amounts[below(3)]);
      else {
        const r = quod(d, below(6) ? TASK : 8, amounts[below(4)]);
        requests++;
        if (r.said === "yes") paid++;
        d.refunded = r.refunded;
        if (d.approval) d.approval.used = r.used;
      }
    }
    if (d.refunded > limit(d)) won++;
  }
  return { requests, paid, won };
}
