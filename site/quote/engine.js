// The proved rules, as functions that take and give text. Used by the page, and by examples/quote/test.py.
export async function engine(bytes) {
  const { exports: quod } = (await WebAssembly.instantiate(bytes)).instance;
  const read = length => new TextDecoder().decode(new Uint8Array(quod.memory.buffer, quod.address(), length));
  return {
    answer(order) {
      const text = new TextEncoder().encode(order), at = quod.room(text.length);
      new Uint8Array(quod.memory.buffer, at, text.length).set(text);
      return read(quod.answer());
    },
    units: quantity => read(quod.units(quantity)).split(" ").map(Number),
    rates: () => read(quod.rates()).split(" ").map(Number),
  };
}
