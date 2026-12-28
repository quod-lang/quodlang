// The extension inside VS Code: see run.mjs. Writes what it saw in the file QUOD_REPORT.
"use strict";
const assert = require("node:assert"), fs = require("node:fs"), path = require("node:path");
const vscode = require("vscode");

exports.run = async () => {
  const seen = [], note = s => { seen.push(s); fs.writeFileSync(process.env.QUOD_REPORT, seen.join("\n") + "\n"); };
  const until = async (what, f) => { for (let k = 0; k < 600; k++) { if (await f()) return; await new Promise(r => setTimeout(r, 100)); } note("TIMEOUT " + what); throw new Error("timeout: " + what); };
  try {
    const uri = vscode.Uri.file(path.join(vscode.workspace.workspaceFolders[0].uri.fsPath, "price.quod"));
    const doc = await vscode.workspace.openTextDocument(uri), editor = await vscode.window.showTextDocument(doc);
    assert.equal(doc.languageId, "quod");
    const x = vscode.extensions.getExtension("quod-lang.quodlang");
    await until("activation", () => x.isActive);
    const { state, panel } = x.exports, s = () => state(uri.fsPath), done = () => s().changes && !s().run && s().version === doc.version;
    const lenses = async () => (await vscode.commands.executeCommand("vscode.executeCodeLensProvider", uri)).map(l => l.command.title);
    const set = async (from, to) => { const at = doc.getText().indexOf(from); assert(at >= 0, from); await editor.edit(e => e.replace(new vscode.Range(doc.positionAt(at), doc.positionAt(at + from.length)), to)); };
    const save = async () => { await doc.save(); await until("check", done); };

    await until("first check", done);
    assert.deepEqual(vscode.languages.getDiagnostics(uri), []);
    note("proved: " + (await lenses()).join(" | "));

    await set("return rest + shipping(rest);", "return rest;");
    note("edited: " + (await lenses()).join(" | "));
    await save();
    let [d] = vscode.languages.getDiagnostics(uri);
    note(`wrong: ${doc.getText(d.range)} -> ${d.message.replace("\n", " // ")}`);
    note("lens: " + (await lenses())[0]);
    if (process.env.QUOD_PAUSE) await new Promise(r => setTimeout(r, +process.env.QUOD_PAUSE));

    await set("return rest;", "return rest + shipping(rest);");
    await set("Partner => 10", "Partner => 15");
    await save();
    assert.deepEqual(vscode.languages.getDiagnostics(uri), []);
    note("rule: " + (await lenses()).join(" | "));
    await vscode.commands.executeCommand("quod.showChanges");
    note("panel: " + /<section.*?<\/section>/s.exec(panel())[0].replace(/<[^>]+>/g, " ").replace(/\s+/g, " "));
    if (process.env.QUOD_PAUSE) await new Promise(r => setTimeout(r, +process.env.QUOD_PAUSE));
    await vscode.commands.executeCommand("quod.showExamples", uri.fsPath, "price");
    const ex = vscode.workspace.textDocuments.find(t => t.uri.scheme === "quod-examples");
    note("examples: " + ex.getText().split("\n").length + " lines");

    // a long check, stopped
    const long = vscode.Uri.file(path.join(vscode.workspace.workspaceFolders[0].uri.fsPath, "quote.quod"));
    await vscode.window.showTextDocument(await vscode.workspace.openTextDocument(long), vscode.ViewColumn.One);
    await until("long check", () => state(long.fsPath).run && state(long.fsPath).run.process);
    await new Promise(r => setTimeout(r, 3000));
    const pid = state(long.fsPath).run.process.pid;
    await vscode.commands.executeCommand("quod.stop");
    await until("stop", () => { try { process.kill(pid, 0); return false; } catch { return true; } });
    assert(state(long.fsPath).stopped);
    note("stopped");

    // the example, without Git, and its link
    await vscode.commands.executeCommand("quod.openExample");
    const eg = vscode.window.activeTextEditor.document, e = () => state(eg.uri.fsPath);
    await until("example", () => e().changes && !e().run);
    note("example: " + (await vscode.commands.executeCommand("vscode.executeCodeLensProvider", eg.uri)).map(l => l.command.title).join(" | "));
    note("panel: " + panel().replace(/<style.*?<\/style>/s, "").replace(/<[^>]+>/g, " ").replace(/\s+/g, " "));
    const at = eg.getText().indexOf("=> 15");
    await vscode.window.activeTextEditor.edit(b => b.replace(new vscode.Range(eg.positionAt(at), eg.positionAt(at + 5)), "=> 10"));
    await eg.save();
    await until("example again", () => e().changes && !e().run && e().version === eg.version);
    assert(panel().includes("No result changes"), panel());

    await vscode.commands.executeCommand("quod.resetExample");
    assert(vscode.window.activeTextEditor.document.getText().includes("=> 15"));
    await until("example reset", () => panel().includes("−5"));

    // the tools for the agent
    const tools = () => vscode.lm.tools.filter(t => /quod/i.test(t.name)).map(t => t.name);
    await vscode.commands.executeCommand("workbench.mcp.startServer", "*", { autoTrustChanges: true });
    await until("tools", () => tools().length > 0);
    note("tools: " + tools().join(" "));
    const check = tools().find(n => /check/.test(n)), said = await vscode.lm.invokeTool(check, { input: { path: "price.quod" }, toolInvocationToken: undefined });
    note("agent: " + said.content.map(c => c.value).join(" ").slice(0, 200));
    note("OK");
  } catch (e) { note("FAILED " + e.stack); throw e; }
};
