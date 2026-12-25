// The language reference (Mcp.reference): the spec from "The language" to the Python backend, in
// the binary (its sections are found by selfhost/mcp.quod), without the vocabulary of the design documents, which an agent does not read.
use super::VERSION;

const SPEC: &str = include_str!("../../../../../spec/quodlang.md");

pub fn whole() -> String {
    let spec = SPEC.replace("\r\n", "\n");
    let a = spec.find("## The language").unwrap();
    let b = spec.find("## Python backend").unwrap();
    let body = spec[a..b].replace(" (pillar 5)", "").replace(" (the ⚠️ status of [principle 2](kernel.md))", "")
        .replace("](kernel.md)", "](https://github.com/quod-lang/quodlang/blob/main/spec/kernel.md)");
    format!("# Quod {} reference\n\n{}\n", VERSION, body.trim_end())
}
