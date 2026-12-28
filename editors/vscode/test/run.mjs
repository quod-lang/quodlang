// The extension in a real VS Code, with a profile of its own: nothing of the settings of the person is read or changed.
//
//   node test/run.mjs CODE      CODE: the program of VS Code (Code.exe); what follows it is given to it. bin/ must hold quod and z3 (package.mjs).
//                              QUOD_EXTENSION: the folder of an unpacked package, to try it instead of these sources.
import { cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const here = dirname(fileURLToPath(import.meta.url)), top = mkdtempSync(join(realpathSync(process.platform === "win32" ? tmpdir() : "/tmp"), "qv-")) /* short: the path of a socket is limited */, shop = join(top, "shop");
mkdirSync(shop);
const text = /```\n(enum[^`]*)```/.exec(readFileSync(join(here, "../README.md"), "utf8").replace(/\r/g, ""))[1];
writeFileSync(join(shop, "price.quod"), text);
cpSync(join(here, "../../../examples/quote/quote.quod"), join(shop, "quote.quod"));
for (const a of [["init", "-q"], ["add", "."], ["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "first"]]) spawnSync("git", a, { cwd: shop });
const report = join(top, "report.txt"), env = { ...process.env, QUOD_REPORT: report };
delete env.ELECTRON_RUN_AS_NODE;
for (const k of Object.keys(env)) if (k.startsWith("VSCODE_")) delete env[k];
const r = spawnSync(process.argv[2], [shop, "--user-data-dir", join(top, "user"), "--extensions-dir", join(top, "ext"), "--extensionDevelopmentPath=" + resolve(process.env.QUOD_EXTENSION || join(here, "..")),
  "--extensionTestsPath=" + join(here, "suite.js"), "--disable-workspace-trust", "--skip-welcome", "--skip-release-notes", "--disable-telemetry", ...process.argv.slice(3)], { env, timeout: 240000 });
const said = existsSync(report) ? readFileSync(report, "utf8") : `no report: ${r.error || ""} exit ${r.status} ${r.signal || ""}\n${r.stdout}${r.stderr}`;
console.log(said);
try { rmSync(top, { recursive: true, force: true, maxRetries: 5, retryDelay: 300 }); } catch { console.log("left: " + top); }
const ok = /\nOK\n$/.test(said);
// on GitHub, said on the page of the run too: its log is only for those who signed in
if (!ok && process.env.GITHUB_ACTIONS) console.log("::error::" + said.slice(-3000).replace(/%/g, "%25").replace(/\r/g, "").replace(/\n/g, "%0A"));
process.exit(ok ? 0 : 1);
