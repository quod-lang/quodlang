// What the extension makes of the answers of quod, without VS Code: tested by test/lib.test.js.
"use strict";

// The JSON array that quod writes with --json, or null when it wrote something else (an error of usage, a stop).
function answer(text) {
  try {
    const x = JSON.parse(text);
    return Array.isArray(x) ? x : null;
  } catch { return null; }
}

const values = o => Object.entries(o).map(([k, v]) => k + " = " + (typeof v === "string" ? v : JSON.stringify(v))).join(", ");
const matters = d => d.severity === "error" || d.severity === "warning";

// The errors and warnings to show. The notes are for someone who reviews the contracts: an editor leaves them out.
function problems(items) {
  return items.filter(matters).map(d => {
    let message = d.message;
    if (d.counterexample && Object.keys(d.counterexample).length) message += "\n" + values(d.counterexample);
    if (d.story) message += "\nit can happen:" + d.story.map((s, i) => "\n" + (i ? i + ". " : "") + s.call + "  " + (s.change || s.state || "")).join("");
    if (d.noStory) message += "\n" + d.noStory;
    if (d.witness) {
      const { result_a, result_b, ...args } = d.witness, given = values(args);
      message += "\n" + given + (result_a === undefined ? "" : (given ? ": " : "") + result_a + " or " + result_b);
    }
    const line = Math.max(0, (d.line || 1) - 1), col = Math.max(0, (d.col || 1) - 1);
    // on one line: a finding about a whole function underlines the first one, to its end (endCol null)
    const long = d.endLine === undefined || d.endLine > d.line;
    return { file: d.file, fn: d.fn, severity: d.severity, message, line, col, endCol: long ? null : Math.max(col + 1, d.endCol - 1) };
  });
}

// The functions of a program that promise something: name, line, and the kinds of clauses. Comments and strings are blanked
// first, so that a word in them does not count. A function inside an interface has no body: nothing is proved of it there.
function contracts(text) {
  const lines = text.replace(/\/\/.*|"(?:\\.|[^"\\\n])*"/g, m => " ".repeat(m.length)).split(/\r?\n/);
  const out = [];
  let depth = 0, inside = "", fn = null;
  lines.forEach((l, line) => {
    if (depth === 0 && /^\s*\w/.test(l)) {
      const block = /^\s*implement\s+\w+\s+for\s+(\w+)/.exec(l);
      if (block) inside = block[1] + ".";
      else if (/^\s*interface\b/.test(l)) inside = "interface";
      else if (/^\s*(fn|open|spec|lemma|law|struct|enum|import)\b/.test(l)) inside = "";
    }
    const m = /^\s*(?:open\s+)?fn\s+(\w+)/.exec(l);
    if (m && inside !== "interface") out.push(fn = { name: inside + m[1], line, ensures: false, property: false, loose: false });
    else if (m || /^\s*(spec|lemma|law|struct|enum|interface|implement)\b/.test(l)) fn = null;
    if (fn) for (const k of ["ensures", "property", "loose"]) if (new RegExp("\\b" + k + "\\b").test(l)) fn[k] = true;
    for (const c of l) depth += c === "{" ? 1 : c === "}" ? -1 : 0;
  });
  return out.filter(f => f.ensures || f.property);
}

// What to say above a function of the file, from the last check. An error of syntax or of types stops quod before it proves
// anything: nothing is said to be proved then, even if the error is in another function or another file.
const PROOFS = ["proof", "completeness", "loose", "contract", "review"];
function lens(f, items, file) {
  const found = items.filter(matters);
  if (found.some(d => d.severity === "error" && !PROOFS.includes(d.kind))) return "not proved: the program has an error";
  const mine = found.filter(d => d.fn === f.name && d.file === file && d.kind !== "contract" && d.kind !== "loose");
  const failed = mine.find(d => d.kind !== "completeness"), open = mine.find(d => d.kind === "completeness");
  if (failed) return failed.status === "refuted" ? "$(error) the code breaks its contract" : "$(question) not proved";
  if (open && open.status === "underspecified") return "$(error) the contract accepts two results for the same input";
  if (open) return "$(warning) proved, but the contract may leave the result open";
  return "$(check) proved for every input" + (f.loose ? " · several results allowed (loose)" : f.ensures ? " · one result for each" : "");
}

// --- quod diff ---------------------------------------------------------------------------------

const esc = s => String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
const isWord = v => Array.isArray(v) && v.length === 1 && typeof v[0] === "string";
const isPlain = v => typeof v !== "object" || isWord(v);
const whole = s => /^-?\d+$/.test(s);

// The lines that quod diff writes about each function: they start with "name: " and end at an empty line.
function blocks(text, names) {
  const all = text.replace(/\r/g, "").split("\n\n").map(b => b.split("\n").filter(l => l !== ""));
  return names.map(n => all.find(b => b.length > 0 && b[0].startsWith(n + ": ")) || null);
}

function card(f, lines) {
  const said = lines[0].slice(f.function.length + 2), proved = / ?\((proved[^)]*)\)$/.exec(said);
  let h = `<section class="${f.status === "same" ? "same" : "changes"}"><p><b>${esc(f.function)}</b>: ${esc(proved ? said.slice(0, proved.index) : said)}`;
  h += (proved ? ` <span class="proved">${esc(proved[1])}</span>` : "") + "</p>";
  const xs = f.examples || [];
  // a table when it can hold everything: simple values and one result; otherwise the lines as they are
  const simple = !f.new && !f.now_accepted && !f.no_longer_accepted
    && xs.every(x => x.changes.length === 1 && x.changes[0].part === "" && Object.values(x.args).every(isPlain));
  if (!simple) return h + `<pre>${esc(lines.slice(1).map(l => l.replace(/^ {4}/, "")).join("\n"))}</pre></section>`;
  if (xs.length > 0) {
    const names = Object.keys(xs[0].args), side = v => isWord(v) ? ' class="w"' : "";
    h += "<table><tr>" + names.map(n => `<th${side(xs[0].args[n])}>${esc(n)}</th>`).join("") + "<th>before</th><th>now</th><th></th></tr>";
    for (const x of xs) {
      const c = x.changes[0], by = whole(c.old) && whole(c.new) ? BigInt(c.new) - BigInt(c.old) : 0n;
      h += "<tr>" + names.map(n => `<td${side(x.args[n])}>${esc(isWord(x.args[n]) ? x.args[n][0] : x.args[n])}</td>`).join("");
      h += `<td>${esc(c.old)}</td><td><b>${esc(c.new)}</b></td><td>${by > 0n ? "+" + by : by < 0n ? "−" + -by : ""}</td></tr>`;
    }
    h += "</table>";
  }
  for (const l of lines.slice(1)) {
    const s = l.trim().replace(/^\((examples: .*)\)$/, "$1");
    if (/^ {4}\S/.test(l) && !/^\w+ = /.test(s)) h += `<p>${esc(s[0].toUpperCase() + s.slice(1))}.</p>`;
  }
  return h + "</section>";
}

// The panel for a program, from `quod diff --git V FILE` with --json (items) and without (text): its HTML, and the names of
// the functions that change.
const nothing = said => ({ names: [], html: `<p>${esc(said)}</p>` });
function changes(items, text) {
  const p = items[0];
  if (!p) return nothing("No result changes.");
  if (p.status === "new") return nothing("This program is not in that version: there is nothing to compare it with.");
  const fs = p.functions || [], said = blocks(text, fs.map(f => f.function));
  if (fs.length === 0 || said.includes(null)) return { names: [], html: `<pre>${esc(text.trim())}</pre>` };
  const types = (p.types || []).length > 0 ? `<pre>${esc(p.types.join("\n"))}</pre>` : "";
  return { names: fs.filter(f => f.status !== "same").map(f => f.function), html: types + fs.map((f, k) => card(f, said[k])).join("") };
}

// A version for quod diff: a name of Git, never something that Git or quod would read as an option or a range.
const isVersion = v => typeof v === "string" && /^\w[\w./~^@{}+-]*$/.test(v) && !v.includes("..");

module.exports = { answer, problems, contracts, lens, changes, nothing, isVersion, esc };
