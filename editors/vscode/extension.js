// Quodlang in VS Code: shows what quod says of a program, and of its last version in Git. It decides nothing by itself, and
// approving a contract stays a command that a person runs in a terminal.
"use strict";
const vscode = require("vscode");
const { spawn } = require("node:child_process");
const fs = require("node:fs");
const path = require("node:path");
const lib = require("./lib");

// What is known of each open program, by path: run, the check under way ({ since, proving, process, stopped }); items, what
// the last check found, and version, the text that it read; failed, why quod gave no answer; stopped, by the person;
// changes, what differs from Git.
const programs = new Map();
const state = file => { if (!programs.has(file)) programs.set(file, {}); return programs.get(file); };
const shown = new Map(); // path of a program -> Map(path of a file -> its problems found from this program)
const examples = new Map();
const lensChanged = new vscode.EventEmitter(), examplesChanged = new vscode.EventEmitter();
let context, diagnostics, status, panel = null, panelFor = "", tick = 0;

const setting = k => vscode.workspace.getConfiguration("quod").get(k);
const isQuod = d => !!d && d.languageId === "quod" && d.uri.scheme === "file";
const active = () => vscode.window.activeTextEditor && vscode.window.activeTextEditor.document;
const isFresh = (s, doc) => !!s.items && !doc.isDirty && s.version === doc.version;
const since = file => isExample(file) ? "the old rule" : setting("compareWith") === "HEAD" ? "the last commit" : setting("compareWith");
// The example is a copy, in the folder that VS Code gives to the extension, with the old version of its rule beside it.
const exampleFile = () => path.join(context.globalStorageUri.fsPath, "example", "price.quod");
const isExample = file => file === vscode.Uri.file(exampleFile()).fsPath;

function quodPath() {
  return setting("path") || path.join(context.extensionPath, "bin", process.platform === "win32" ? "quod.exe" : "quod");
}

// Runs quod in the folder of the file, so that it names the files from there.
function quod(args, file, run) {
  return new Promise(done => {
    let out = "", err = "";
    const p = spawn(quodPath(), args, { cwd: path.dirname(file), windowsHide: true });
    if (run) run.process = p;
    p.stdout.setEncoding("utf8").on("data", d => { out += d; });
    p.stderr.setEncoding("utf8").on("data", d => { err += d; });
    p.on("error", e => done({ out, err: `${quodPath()} did not start: ${e.message}` }));
    p.on("close", code => done({ out, err: (err || (out ? "" : `quod gave no answer (exit code ${code})`)).trim() }));
  });
}

function stop(s) {
  if (s.run && s.run.process) s.run.process.kill();
  s.run = null;
}

// Proves the program, then compares it with Git. A new check of the same program stops this one: its answers are dropped.
async function check(doc) {
  if (!isQuod(doc) || doc.isDirty) return;
  const file = doc.uri.fsPath, base = path.basename(file), version = doc.version;
  const s = state(file), run = { since: Date.now(), proving: true };
  stop(s);
  Object.assign(s, { run, items: undefined, failed: "", stopped: false, changes: null });
  refresh();
  const r = await quod(["check", base, "--json"], file, run);
  if (s.run !== run) return;
  const items = lib.answer(r.out);
  run.proving = false;
  Object.assign(s, { version, items: items || undefined, failed: items ? "" : r.err || r.out.trim() });
  show(file, items || []);
  refresh();
  const changes = await compared(base, file, run);
  if (s.run !== run) return;
  Object.assign(s, { run: null, changes });
  refresh();
}

async function compared(base, file, run) {
  if (isExample(file)) {
    const old = "before/" + base, j = await quod(["diff", old, base, "--json"], file, run), items = lib.answer(j.out);
    if (!items) return lib.nothing(j.err || "quod gave no answer");
    if (state(file).run !== run) return lib.changes([], "");
    if (items.every(f => f.status === "same")) return lib.nothing("No result changes. The command “Quod: Reset the Example” brings back the change that it opened on.");
    return lib.changes([{ status: "changes", functions: items }], (await quod(["diff", old, base], file, run)).out);
  }
  const V = setting("compareWith");
  if (!vscode.workspace.isTrusted) return lib.nothing("Trust this folder to compare its programs with their versions in Git.");
  if (!lib.isVersion(V)) return lib.nothing("The setting quod.compareWith is not the name of a version.");
  const j = await quod(["diff", "--git", V, base, "--json"], file, run), items = lib.answer(j.out);
  if (!items) return lib.nothing(j.err || "quod gave no answer");
  if (items.length === 0 || state(file).run !== run) return lib.changes([], "");
  return lib.changes(items, (await quod(["diff", "--git", V, base], file, run)).out);
}

// A problem of a program can be in a module that it imports, and two programs can report the same one: each program keeps
// its own list, and a file shows them all, once each.
function show(program, items) {
  const before = shown.get(program) || new Map(), now = new Map();
  for (const p of lib.problems(items)) {
    const file = path.resolve(path.dirname(program), p.file);
    const d = new vscode.Diagnostic(new vscode.Range(p.line, p.col, p.line, p.endCol === null ? 10000 : p.endCol), (p.fn ? p.fn + ": " : "") + p.message,
      p.severity === "error" ? vscode.DiagnosticSeverity.Error : vscode.DiagnosticSeverity.Warning);
    d.source = "quod";
    now.set(file, [...(now.get(file) || []), d]);
  }
  shown.set(program, now);
  for (const file of new Set([...before.keys(), ...now.keys()])) {
    const all = new Map();
    for (const m of shown.values()) for (const d of m.get(file) || []) all.set(JSON.stringify([d.range, d.message]), d);
    diagnostics.set(vscode.Uri.file(file), [...all.values()]);
  }
}

// --- on the screen -----------------------------------------------------------------------------

function refresh() {
  clearTimeout(tick);
  lensChanged.fire();
  paint();
  const doc = active();
  if (!isQuod(doc)) return status.hide();
  const s = state(doc.uri.fsPath), count = (n, one) => n + " " + one + (n === 1 ? "" : "s");
  let text, command = "quod.check", tooltip = "Check this file";
  if (s.run && s.run.proving) {
    const t = Math.round((Date.now() - s.run.since) / 1000);
    text = "$(sync~spin) Quod: proving" + (t > 1 ? ` ${t} s` : "");
    command = "quod.stop";
    tooltip = "Stop the check";
    tick = setTimeout(refresh, 1000);
  } else if (s.stopped) text = "$(circle-slash) Quod: stopped";
  else if (s.failed) { text = "$(error) Quod: no answer"; tooltip = s.failed; }
  else if (!isFresh(s, doc)) text = "$(circle-outline) Quod: not checked";
  else {
    const bad = s.items.filter(d => d.severity === "error").length, moved = s.changes ? s.changes.names.length : 0;
    text = bad ? `$(error) Quod: ${count(bad, "error")}` : "$(check) Quod: verified";
    if (moved) { text += ` · results change in ${count(moved, "function")}`; command = "quod.showChanges"; tooltip = "Show which results change"; }
  }
  Object.assign(status, { text, command, tooltip });
  status.show();
}

const lenses = {
  onDidChangeCodeLenses: lensChanged.event,
  provideCodeLenses(doc) {
    const file = doc.uri.fsPath, s = state(file), out = [];
    for (const f of lib.contracts(doc.getText())) {
      const say = (title, command = "", args = []) => out.push(new vscode.CodeLens(new vscode.Range(f.line, 0, f.line, 0), { title: title.replace(/^(\$\(\w+\)) /, "$1\u00a0"), command, arguments: args }));
      if (s.run && s.run.proving) say("proving…");
      else if (s.stopped) say("not proved: the check was stopped", "quod.check");
      else if (s.failed) say("not proved: quod gave no answer", "quod.check");
      else if (!isFresh(s, doc)) say(s.items ? "not proved since the last change: save to check" : "not checked", "quod.check");
      else {
        say(lib.lens(f, s.items, path.basename(file)));
        say("Show examples", "quod.showExamples", [file, f.name]);
        if (s.changes && s.changes.names.includes(f.name)) say("Results change since " + since(file), "quod.showChanges");
      }
    }
    return out;
  },
};

function showChanges() {
  if (!isQuod(active())) return;
  if (!panel) {
    panel = vscode.window.createWebviewPanel("quod.changes", "Quod: what changes", { viewColumn: vscode.ViewColumn.Beside, preserveFocus: true }, { enableScripts: false, localResourceRoots: [] });
    panel.onDidDispose(() => { panel = null; });
  }
  paint();
}

const STYLE = `body{color:var(--vscode-foreground);font:var(--vscode-font-size) var(--vscode-font-family);padding:4px 16px}h1{font-size:1.15em}
section{border-left:3px solid var(--vscode-gitDecoration-modifiedResourceForeground);padding-left:12px;margin:14px 0}
section.same{border-color:var(--vscode-testing-iconPassed)}p{margin:4px 0}.muted{color:var(--vscode-descriptionForeground)}.old{opacity:.5}
.proved{font-size:.85em;color:var(--vscode-testing-iconPassed);border:1px solid;border-radius:3px;padding:0 5px;white-space:nowrap}
table{border-collapse:collapse;margin:6px 0;font-variant-numeric:tabular-nums}td,th{text-align:right;font-weight:normal;padding:2px 16px 2px 0}
th{color:var(--vscode-descriptionForeground)}.w{text-align:left}pre{white-space:pre-wrap;font-family:var(--vscode-editor-font-family)}`;

// The panel follows the program that is being edited. It has no script: only text from quod, escaped.
function paint() {
  if (!panel) return;
  if (isQuod(active())) panelFor = active().uri.fsPath;
  const s = state(panelFor), doc = vscode.workspace.textDocuments.find(d => d.uri.fsPath === panelFor);
  const old = !!doc && !!s.changes && !isFresh(s, doc);
  const body = s.changes ? s.changes.html : s.run ? "<p>Comparing…</p>" : "<p>Save the program to compare it.</p>";
  const html = `<!doctype html><html><head><meta charset="utf-8"><meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'"><style>${STYLE}</style></head><body>
<h1>${lib.esc(path.basename(panelFor))}: what changes since ${lib.esc(since(panelFor))}</h1>
${old ? '<p class="muted">The text changed: save it to compare again.</p>' : ""}<div${old ? ' class="old"' : ""}>${body}</div>
<p class="muted">The contracts are compared; the check says whether the code keeps them.</p></body></html>`;
  if (panel.webview.html !== html) panel.webview.html = html;
}

async function showExamples(file, name) {
  const r = await quod(["examples", path.basename(file), "--function", name], file);
  const uri = vscode.Uri.from({ scheme: "quod-examples", path: "/" + name + ".txt", query: file });
  examples.set(uri.toString(), (r.out.trim() || r.err) + "\n");
  examplesChanged.fire(uri);
  await vscode.window.showTextDocument(await vscode.workspace.openTextDocument(uri), { viewColumn: vscode.ViewColumn.Beside, preview: true, preserveFocus: true });
}

// An example that needs neither Git nor a folder: what is written in it stays from one time to the next.
async function openExample(reset = false) {
  const file = exampleFile(), from = path.join(context.extensionPath, "example");
  fs.mkdirSync(path.join(path.dirname(file), "before"), { recursive: true });
  for (const f of ["price.quod", "before/price.quod"]) {
    const to = path.join(path.dirname(file), f);
    if (reset || !fs.existsSync(to)) fs.copyFileSync(path.join(from, f), to);
  }
  await vscode.window.showTextDocument(vscode.Uri.file(file), { viewColumn: vscode.ViewColumn.One, preview: false });
  if (reset) {
    await vscode.commands.executeCommand("workbench.action.files.revert"); // what is on the screen, by what was just written
    await check(active());
  }
  showChanges();
}

// The tools of quod for the agent of the editor: the same program, as an MCP server. A contracts.lock beside a program is
// read by it, and it has no tool to write one.
function agentTools() {
  const args = ["mcp"], cursor = vscode.cursor && vscode.cursor.mcp;
  if (cursor && cursor.registerServer) {
    let on = false;
    const set = want => {
      if (on) cursor.unregisterServer("quod");
      if (want) cursor.registerServer({ name: "quod", server: { command: quodPath(), args, env: {} } });
      on = want;
    };
    const follow = () => set(setting("agentTools") && vscode.workspace.isTrusted);
    follow();
    return [vscode.workspace.onDidChangeConfiguration(e => { if (e.affectsConfiguration("quod.agentTools") || e.affectsConfiguration("quod.path")) follow(); }),
      vscode.workspace.onDidGrantWorkspaceTrust(follow), { dispose: () => set(false) }];
  }
  if (!vscode.lm || !vscode.lm.registerMcpServerDefinitionProvider) return []; // an editor that is too old for it
  const changed = new vscode.EventEmitter();
  return [changed, vscode.lm.registerMcpServerDefinitionProvider("quod", {
    onDidChangeMcpServerDefinitions: changed.event,
    provideMcpServerDefinitions() {
      if (!setting("agentTools") || !vscode.workspace.isTrusted) return [];
      const d = new vscode.McpStdioServerDefinition("Quodlang", quodPath(), args, {}, context.extension.packageJSON.version);
      const folder = (vscode.workspace.workspaceFolders || []).find(f => f.uri.scheme === "file");
      if (folder) d.cwd = folder.uri;
      return [d];
    },
  }), vscode.workspace.onDidChangeConfiguration(e => { if (e.affectsConfiguration("quod")) changed.fire(); }),
  vscode.workspace.onDidGrantWorkspaceTrust(() => changed.fire())];
}

// --- start -------------------------------------------------------------------------------------

function activate(c) {
  context = c;
  // a package made on Windows does not keep the right to run the programs
  if (process.platform !== "win32" && !setting("path")) {
    for (const f of ["quod", "z3"]) try { fs.chmodSync(path.join(c.extensionPath, "bin", f), 0o755); } catch { /* said when it does not start */ }
  }
  diagnostics = vscode.languages.createDiagnosticCollection("quod");
  status = vscode.window.createStatusBarItem("quod.status", vscode.StatusBarAlignment.Left, 0);
  status.name = "Quod";
  const auto = doc => { if (setting("checkOnSave")) check(doc); };
  const commands = {
    "quod.check": async () => {
      const doc = active();
      if (isQuod(doc) && doc.isDirty) await doc.save();
      return check(doc);
    },
    "quod.stop": () => {
      const s = isQuod(active()) && state(active().uri.fsPath);
      if (s && s.run) { stop(s); s.stopped = true; refresh(); }
    },
    "quod.showChanges": showChanges,
    "quod.showExamples": showExamples,
    "quod.openExample": () => openExample(),
    "quod.resetExample": () => openExample(true),
  };
  c.subscriptions.push(...agentTools(),
    // vscode://quod-lang.quodlang/example, the button of the site: it opens the example, and nothing else
    vscode.window.registerUriHandler({ handleUri: u => { if (u.path === "/example") return openExample(); } }), diagnostics, status, lensChanged, examplesChanged,
    ...Object.entries(commands).map(([k, f]) => vscode.commands.registerCommand(k, f)),
    vscode.languages.registerCodeLensProvider({ language: "quod", scheme: "file" }, lenses),
    vscode.workspace.registerTextDocumentContentProvider("quod-examples", { onDidChange: examplesChanged.event, provideTextDocumentContent: u => examples.get(u.toString()) || "" }),
    vscode.workspace.onDidSaveTextDocument(doc => {
      // and the other programs on the screen, which may import this one
      if (isQuod(doc)) for (const d of new Set([doc, ...vscode.window.visibleTextEditors.map(e => e.document)])) auto(d);
    }),
    vscode.workspace.onDidChangeTextDocument(e => { if (isQuod(e.document) && e.contentChanges.length > 0) refresh(); }),
    vscode.workspace.onDidCloseTextDocument(doc => {
      if (!isQuod(doc)) return;
      stop(state(doc.uri.fsPath));
      show(doc.uri.fsPath, []);
      programs.delete(doc.uri.fsPath);
      shown.delete(doc.uri.fsPath);
    }),
    vscode.workspace.onDidGrantWorkspaceTrust(() => auto(active())),
    vscode.workspace.onDidChangeConfiguration(e => { if (e.affectsConfiguration("quod")) auto(active()); }),
    vscode.window.onDidChangeActiveTextEditor(e => {
      if (e && isQuod(e.document) && !programs.has(e.document.uri.fsPath)) auto(e.document);
      refresh();
    }));
  auto(active());
  refresh();
  return { state, panel: () => panel && panel.webview.html }; // for the test in test/suite.js
}

function deactivate() { for (const s of programs.values()) stop(s); }

module.exports = { activate, deactivate, agentTools }; // agentTools for test/cursor.test.js
