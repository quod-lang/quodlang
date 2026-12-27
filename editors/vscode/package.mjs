// Makes the package of the extension for one system, with quod and z3 inside.
//
//   node package.mjs TARGET FOLDER     TARGET: win32-x64, linux-x64 or darwin-arm64
//                                      FOLDER: the unpacked archive of a release of quod for this system
import { cpSync, mkdirSync, readdirSync, rmSync } from "node:fs";
import { execSync } from "node:child_process";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const [target, folder] = process.argv.slice(2);
const here = dirname(fileURLToPath(import.meta.url)), bin = join(here, "bin");
if (!["win32-x64", "linux-x64", "darwin-arm64"].includes(target) || !folder) { console.error("usage: node package.mjs win32-x64|linux-x64|darwin-arm64 FOLDER"); process.exit(2); }
const files = readdirSync(folder).filter(f => /^(quod|z3)(\.exe)?$|\.dll$|^LICENSE|^NOTICE$/.test(f));
const exe = target.startsWith("win32") ? ".exe" : "";
for (const f of ["quod" + exe, "z3" + exe]) if (!files.includes(f)) { console.error(`${f} is not in ${folder}`); process.exit(1); }
rmSync(bin, { recursive: true, force: true });
mkdirSync(bin);
for (const f of files) cpSync(join(folder, f), join(bin, f));
execSync(`npx --yes @vscode/vsce@3 package --target ${target}`, { cwd: here, stdio: "inherit" });
