// The playground without a browser: the same quodself.wasm and z3.wasm as web/worker.js, run by Node,
// on the examples of a built playground (playground/build.sh). Each verdict must be the expected one;
// then the examples and their verdicts are written into the page, as static HTML, for the readers and
// the crawlers that run no JavaScript.
//
//   node playground/check.mjs DIR      DIR: the built playground (with index.html, examples/, lib/)
//
// The changes that the page site/diff proposes are compared too: each must give the answer written here, and the answers go
// to DIR/diff.json, so that this page shows them without waiting.
//
// Exits with 1 when a verdict is not the expected one, or the checker stops: the page is then not
// published (the Pages workflow runs this before deploying).
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";

const dir = process.argv[2];
if (!dir) { console.error("usage: node playground/check.mjs DIR"); process.exit(2); }
const read = f => readFileSync(join(dir, f));
// a module named .js, as browsers want it: read as text, so that any Node takes it for one
const { TODAY, TRIES } = await import("data:text/javascript," + encodeURIComponent(readFileSync(new URL("../site/diff/rules.js", import.meta.url), "utf8")));

// What each example shows, and the first word of its verdict.
const EXAMPLES = [
  ["binary_search.quod", "Binary search", "A loop with its invariants; the contract says which index is returned, and 'loose' declares that any index of the target will do.", "verified"],
  ["prefix_sums.quod", "Prefix sums", "The sum of a range in constant time, from a table of prefix sums; a lemma proved by induction links it to the plain sum, and is erased from the generated code.", "verified"],
  ["trees.quod", "Trees", "A binary tree, a tree whose children are a sequence, and a proof by induction: a recursion on a tree decreases the tree.", "verified"],
  ["clamp_weak.quod", "A contract that says too little", "The code is right, but the contract only says that the result is between lo and hi: it accepts two results for the same input, so the checker refuses it and shows them.", "rejected"],
  ["max_index_bug.quod", "A bug", "A loop with a mistake: the checker refuses it and gives the inputs on which it fails.", "rejected"],
];

// z3.wasm, built for the web: its wasm given by hand, as Node has no fetch for files.
const initZ3 = new Function(read("z3.js").toString() + "\nreturn initZ3;")();
const quodProcess = new Function(read("process.js").toString() + "\nreturn quodProcess;")();
const z3bytes = read("z3.wasm");
const Z = await initZ3({
  instantiateWasm: (imports, receive) => {
    WebAssembly.instantiate(z3bytes, imports).then(r => receive(r.instance, r.module));
    return {};
  },
});
const mod = await WebAssembly.compile(read("quodself.wasm"));
let lib = "";
for (const n of read("lib/list.txt").toString().trim().split(/\s+/))
  lib += "\u0001lib/" + n.replace(/\.quod$/, "") + "\u0001" + read("lib/" + n).toString();

const enc = new TextEncoder(), dec = new TextDecoder();
async function check(source, timeout, old) {
  let inst;
  const imports = { quod_process: quodProcess(Z, () => inst), quod: {
    z3_eval: (id, ptr, len) => {
      const p = Z._z3_buffer(len);
      Z.HEAPU8.set(new Uint8Array(inst.exports.memory.buffer, ptr, len), p);
      const out = enc.encode(Z.UTF8ToString(Z._z3_eval(id, p)));
      const q = inst.exports.reply(out.length);
      new Uint8Array(inst.exports.memory.buffer, q, out.length).set(out);
      return out.length;
    },
    z3_reset: id => Z._z3_reset(id),
  } };
  inst = await WebAssembly.instantiate(mod, imports);
  Z._z3_reset(0); Z._z3_reset(1);
  const src = enc.encode(source.replaceAll("\u0001", "") + lib + (old === undefined ? "" : "\u0001old\u0001" + old));
  const at = inst.exports.input(src.length);
  new Uint8Array(inst.exports.memory.buffer, at, src.length).set(src);
  const output = () => dec.decode(new Uint8Array(inst.exports.memory.buffer, inst.exports.output(), inst.exports.output_len()));
  try { (old === undefined ? inst.exports.check : inst.exports.diff)(BigInt(timeout)); return output(); }
  catch (e) { return "The checker stopped: " + e + "\n" + output(); }
}

const esc = s => s.replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll(">", "&gt;");
let failed = 0, html = "";
for (const [file, title, what, expected] of EXAMPLES) {
  const source = read("examples/" + file).toString();
  const t = Date.now();
  const report = (await check(source, 10000)).trim();
  const last = report.split("\n").pop();
  const ok = last.startsWith(expected + ":") && !report.includes("The checker stopped");
  console.log(`${ok ? "ok  " : "FAIL"} ${file} (${((Date.now() - t) / 1000).toFixed(1)} s): ${last.slice(0, 120)}`);
  if (!ok) { failed++; console.log(report); }
  html += `<article id="${file.replace(/\.quod$/, "")}">
<h3>${esc(title)}</h3>
<p>${esc(what)}</p>
<pre><code>${esc(source.trimEnd())}</code></pre>
<p>What the checker says:</p>
<pre class="verdict">${esc(report)}</pre>
</article>
`;
}
// the changes of site/diff: what the first line of each function must be
const ANSWERS = {
  partners: ["price: the result changes only when client is Partner (proved)", "discount: the result changes when client is Partner, and only then (proved)"],
  shipping: ["price: the result changes when 50 <= left(client, amount) < 60, and only then (proved)", "shipping: the result changes when 50 <= left < 60, and only then (proved)"],
  loyal: ["price: the result changes only when client is Loyal (proved)", "discount: the result changes when client is Loyal, and only then (proved)"],
  same: ["price: nothing changes (proved for every input)", "shipping: nothing changes (proved for every input)"],
};
const answers = {};
for (const t of TRIES) {
  const source = TODAY.replace(t.from, t.to), at = Date.now();
  const report = await check(source, 10000, TODAY), ms = Date.now() - at, verdict = (await check(source, 10000)).trim();
  let heads = [];
  try { heads = JSON.parse(report).lines.map(l => l[0]); } catch { }
  const ok = source !== TODAY && JSON.stringify(heads) === JSON.stringify(ANSWERS[t.id]) && verdict.split("\n").pop().startsWith("verified:");
  console.log(`${ok ? "ok  " : "FAIL"} site/diff, ${t.id} (${(ms / 1000).toFixed(1)} s)`);
  if (!ok) { failed++; console.log(report + "\n" + verdict); }
  answers[t.id] = { source, report, verdict };
}
writeFileSync(join(dir, "diff.json"), JSON.stringify({ today: TODAY, answers }));
if (failed) { console.error(`${failed} example(s) without the expected verdict: the playground is broken`); process.exit(1); }

const page = read("index.html").toString();
const mark = "<!-- the examples and their verdicts, written by playground/check.mjs -->";
if (!page.includes(mark)) { console.error("index.html has no place for the examples"); process.exit(1); }
writeFileSync(join(dir, "index.html"), page.replace(mark, html.trimEnd()));
console.log("examples and verdicts written into " + join(dir, "index.html"));
