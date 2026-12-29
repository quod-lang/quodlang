// node test/lib.test.js QUOD     the parts without VS Code, on the real answers of this quod
"use strict";
const assert = require("node:assert"), fs = require("node:fs"), os = require("node:os"), path = require("node:path");
const { spawnSync } = require("node:child_process");
const lib = require("../lib");

const quod = path.resolve(process.argv[2] || "bin/quod"), dir = fs.mkdtempSync(path.join(os.tmpdir(), "quod-vscode-"));
const run = (exe, ...args) => spawnSync(exe, args, { cwd: dir, encoding: "utf8" }).stdout;
const write = (f, text) => fs.writeFileSync(path.join(dir, f), text);
const check = text => { write("a.quod", text); return lib.answer(run(quod, "check", "a.quod", "--json")); };
const BASE = /```\n(enum[^`]*)```/.exec(fs.readFileSync(path.join(__dirname, "../README.md"), "utf8").replace(/\r/g, ""))[1];
const lenses = text => { const items = check(text); return lib.contracts(text).map(f => f.name + ": " + lib.lens(f, items, "a.quod")); };

// the example of the README holds
assert.deepEqual(lib.problems(check(BASE)), []);
assert.deepEqual(lenses(BASE), ["price: $(check) proved for every input · one result for each"]);

// code that breaks its contract
const wrong = BASE.replace("return rest + shipping(rest);", "return rest;");
let [p] = lib.problems(check(wrong));
assert.deepEqual([p.line, p.col, p.endCol, p.severity], [21 + wrong.split("\n").findIndex(l => /^enum/.test(l)), 2, 14, "error"]);
assert.match(p.message, /\nclient = \w+, amount = \d+$/);
assert.match(lenses(wrong)[0], /breaks its contract/);

// a contract that says too little
const weak = BASE.replace(/ensures result == left[^{]*/, "ensures result >= left(client, amount)\n");
[p] = lib.problems(check(weak));
assert.match(p.message, /\nclient = \w+, amount = \d+: -?\d+ or -?\d+$/);
assert.equal(p.endCol, null);
assert.match(lenses(weak)[0], /accepts two results/);

// an error of syntax or of types: nothing is said to be proved
assert.match(lenses(BASE + "fn f(x: int) -> int { y }\n")[0], /^price: not proved/);
assert.match(lenses(BASE + "fn f(x: int) -> int { x + }\n")[0], /^price: not proved/);

// how the program reaches the values that break it, one call on each line: told once for a clause, on one of its two errors
[p] = lib.problems(check(fs.readFileSync(path.join(__dirname, "../../../tests/story/card.quod"), "utf8"))).filter(d => /it can happen/.test(d.message));
assert.match(p.message, /\nit can happen:\nnew_card\(\)  Shop\(.*\n1\. look\(.*\n(.*\n)*4\. pay\(/);

// the functions that promise something; not in a comment, a string, a lemma or an interface
const names = t => lib.contracts(t).map(f => f.name + "@" + f.line);
assert.deepEqual(names("// fn a() ensures\nfn b(x: int) -> int { x }\nfn c(x: int) -> int\n  ensures result == x\n{ x }\nlemma d(x: int)\n  ensures x == x\n{ }"), ["c@2"]);
assert.deepEqual(names("interface R {\n  fn a(x: int) -> int\n    property result == x\n}\nimplement R for S {\n  fn a(x: int) -> int\n    ensures result == x\n  { x }\n}\nfn z() -> int\n  ensures result == 1\n{ 1 }"), ["S.a@5", "z@9"]);

// Git
write("a.quod", BASE);
run("git", "init", "-q"); run("git", "add", "a.quod"); run("git", "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "a");
const diff = text => { write("a.quod", text); return lib.changes(lib.answer(run(quod, "diff", "--git", "HEAD", "a.quod", "--json")), run(quod, "diff", "--git", "HEAD", "a.quod")); };
assert.deepEqual(diff(BASE).names, []);
let d = diff(BASE.replace("Partner => 10", "Partner => 15"));
assert.deepEqual(d.names, ["price", "discount"]);
assert.match(d.html, /<td class="w">Partner<\/td><td>55<\/td><td>50<\/td><td><b>53<\/b><\/td><td>\+3<\/td>/);
assert.match(d.html, /This comes from discount: price itself is as before\./);
assert.match(d.html, /only when client is Partner <span class="proved">proved<\/span>/);
d = diff(BASE.replace("if left >= 50 { 0 } else { 6 }", "if left < 50 { 6 } else { 0 }"));
assert.deepEqual(d.names, []);
assert.match(d.html, /nothing changes/);
assert.match(diff("fn f(").html, /<pre>/);
write("b.quod", BASE);
assert.match(lib.changes(lib.answer(run(quod, "diff", "--git", "HEAD", "b.quod", "--json")), "").html, /not in that version/);

for (const v of ["HEAD", "main", "v1.2", "origin/main", "HEAD~3"]) assert(lib.isVersion(v), v);
for (const v of ["", "--output=x", "a..b", "a b", "$(x)", undefined]) assert(!lib.isVersion(v), String(v));
assert(!lib.changes([{ status: "changes", functions: [] }], "<script>").html.includes("<script>"));

fs.rmSync(dir, { recursive: true, force: true });
console.log("ok");
