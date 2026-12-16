// The compiler in Quod, built to WebAssembly (quodself.wasm), checks a program; z3.wasm answers its
// queries. This runs in a worker: a check takes from a moment to a minute, and the page stays usable.
importScripts("z3.js", "process.js");

const enc = new TextEncoder(), dec = new TextDecoder();
let Z, mod, lib = "";

const ready = (async () => {
  Z = await initZ3();
  mod = await WebAssembly.compile(await (await fetch("quodself.wasm")).arrayBuffer());
  // the standard library goes with each program: lib/<name>, then its text, after \u0001
  const names = (await (await fetch("lib/list.txt")).text()).trim().split(/\s+/);
  for (const n of names)
    lib += "\u0001lib/" + n.replace(/\.quod$/, "") + "\u0001" + await (await fetch("lib/" + n)).text();
})();

onmessage = async ({ data }) => {
  try { await ready; }
  catch (e) { postMessage({ report: "The playground could not load: " + e, ms: 0 }); return; }
  let inst;
  const imports = { quod_process: quodProcess(Z, () => inst), quod: {
    // z3_eval(session, commands): the commands are in the module's memory; z3's answer goes back
    // into the buffer `reply` gives.
    z3_eval: (id, ptr, len) => {
      const p = Z._z3_buffer(len);
      Z.HEAPU8.set(new Uint8Array(inst.exports.memory.buffer, ptr, len), p);
      const out = enc.encode(Z.UTF8ToString(Z._z3_eval(id, p)));
      const q = inst.exports.reply(out.length);
      new Uint8Array(inst.exports.memory.buffer, q, out.length).set(out);
      return out.length;
    },
    // a new context for a session: once a resource limit stops z3.wasm, its context stays canceled
    z3_reset: id => Z._z3_reset(id),
  } };
  inst = await WebAssembly.instantiate(mod, imports);
  Z._z3_reset(0); Z._z3_reset(1);
  const src = enc.encode(data.source.replaceAll("\u0001", "") + lib);
  const at = inst.exports.input(src.length); // may grow the memory: take its buffer after
  new Uint8Array(inst.exports.memory.buffer, at, src.length).set(src);
  const output = () => dec.decode(new Uint8Array(inst.exports.memory.buffer, inst.exports.output(), inst.exports.output_len()));
  const t = performance.now();
  let report;
  try { inst.exports.check(BigInt(data.timeout)); report = output(); }
  catch (e) { report = "The checker stopped: " + e + "\n" + output(); }
  postMessage({ report, ms: Math.round(performance.now() - t) });
};
