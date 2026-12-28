// The tools for the agent of Cursor, with an imitation of what Cursor gives to an extension: node test/cursor.test.js
"use strict";
const assert = require("node:assert"), Module = require("node:module");
const on = { config: [], trust: [] }, servers = new Map(), settings = { agentTools: true, path: "/a/quod" };
const listen = l => f => { l.push(f); return { dispose() { l.splice(l.indexOf(f), 1); } }; };
class EventEmitter { fire() {} dispose() {} }
const vscode = {
  EventEmitter,
  workspace: { isTrusted: false, getConfiguration: () => ({ get: k => settings[k] }), onDidChangeConfiguration: listen(on.config), onDidGrantWorkspaceTrust: listen(on.trust) },
  cursor: { mcp: { registerServer: s => { assert(!servers.has(s.name)); servers.set(s.name, s.server); }, unregisterServer: n => assert(servers.delete(n)) } },
};
const load = Module._load;
Module._load = (name, ...rest) => name === "vscode" ? vscode : load(name, ...rest);
const all = require("../extension").agentTools(), changed = k => on.config.forEach(f => f({ affectsConfiguration: n => n === "quod." + k }));

assert.equal(servers.size, 0); // not in a folder that is not trusted
vscode.workspace.isTrusted = true;
on.trust.forEach(f => f());
assert.deepEqual(servers.get("quod"), { command: "/a/quod", args: ["mcp"], env: {} });
settings.agentTools = false; changed("agentTools");
assert.equal(servers.size, 0);
settings.agentTools = true; changed("agentTools");
settings.path = "/b/quod"; changed("path");
assert.equal(servers.get("quod").command, "/b/quod");
all.forEach(d => d.dispose());
assert.equal(servers.size, 0);
console.log("ok");
