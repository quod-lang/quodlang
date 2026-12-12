// The programs of a page, for a program built to Rust and WebAssembly that imports `process`: its runtime asks the
// page through four imports of the module "quod_process" (see the Rust runtime, `page`). The only program here is
// "z3", which is z3.wasm: what a session writes is kept, and evaluated at its next read_line; the answer is then
// given line by line. A session is one of the two contexts of z3.wasm (z3_text.c), so two can run at once.
//
//   const programs = quodProcess(Z, () => inst);   // Z: z3.wasm (initZ3), inst: the instance, once made
//   WebAssembly.instantiate(mod, { quod_process: programs, ... })
function quodProcess(Z, instance) {
  const enc = new TextEncoder(), dec = new TextDecoder();
  const free = [0, 1], sessions = new Map();
  let count = 0;
  const text = (ptr, len) => dec.decode(new Uint8Array(instance().exports.memory.buffer, ptr, len));
  return {
    start: (ptr, len) => {
      if (text(ptr, len) !== "z3" || free.length === 0) return -1;
      const ctx = free.shift();
      Z._z3_reset(ctx);
      sessions.set(++count, { ctx, pending: "", lines: [] });
      return count;
    },
    write: (id, ptr, len) => {
      const s = sessions.get(id);
      if (s) s.pending += text(ptr, len);
    },
    read_line: (id, ms) => {
      const s = sessions.get(id);
      if (!s) return -1;
      if (s.lines.length === 0 && s.pending !== "") {
        const commands = enc.encode(s.pending);
        s.pending = "";
        const p = Z._z3_buffer(commands.length);
        Z.HEAPU8.set(commands, p);
        s.lines = Z.UTF8ToString(Z._z3_eval(s.ctx, p)).split("\n");
        if (s.lines[s.lines.length - 1] === "") s.lines.pop();
      }
      if (s.lines.length === 0) return -1;
      const line = enc.encode(s.lines.shift());
      const q = instance().exports.quod_process_line(line.length);
      new Uint8Array(instance().exports.memory.buffer, q, line.length).set(line);
      return line.length;
    },
    stop: id => {
      const s = sessions.get(id);
      if (!s) return -1;
      sessions.delete(id);
      Z._z3_reset(s.ctx);
      free.push(s.ctx);
      return 0;
    },
  };
}
