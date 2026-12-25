// The screens of recorded games, from the WebAssembly that the page uses: node web/replay.mjs WASM games.txt (see test.py)
import { readFileSync } from "node:fs";
import { createWriteStream } from "node:fs";
const { exports: quod } = (await WebAssembly.instantiate(readFileSync(process.argv[2]))).instance;
const sounds = ["Silent", "Line", "End", "Begin"], out = createWriteStream(null, { fd: 1 });
for (const line of readFileSync(process.argv[3], "utf8").trim().split("\n")) {
  const [seed, keys] = line.split(" ");
  quod.begin(Number(seed));
  let lines = "";
  for (const k of keys) {
    const sound = quod.step("LRTDSPN".indexOf(k)), n = quod.view();
    const b = new Uint8Array(quod.memory.buffer, quod.address(), n);
    const cells = Array.from(b.slice(0, 200), c => String.fromCharCode(97 + c)).join("");
    lines += [cells, b.slice(200, 208).join(""), b[208], ...new TextDecoder().decode(b.slice(209)).split("\n"), sounds[sound]].join("|") + "\n";
  }
  out.write(lines);
}
