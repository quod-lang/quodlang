// The language reference (Mcp.reference): the spec from "The language" to the Python backend, in
// the binary, without the vocabulary of the design documents, which an agent does not read.
use super::VERSION;

const SPEC: &str = include_str!("../../../../../spec/quod-0.1.md");

pub fn whole() -> String {
    let spec = SPEC.replace("\r\n", "\n");
    let a = spec.find("## The language").unwrap();
    let b = spec.find("## Python backend").unwrap();
    let body = spec[a..b].replace(" (pillar 5)", "").replace(" (the ⚠️ status of [principle 2](kernel.md))", "")
        .replace("](kernel.md)", "](https://github.com/quod-lang/quodlang/blob/main/spec/kernel.md)");
    format!("# Quod {} reference\n\n{}\n", VERSION, body.trim_end())
}

fn level(l: &str) -> usize { if l.starts_with("### ") { 3 } else if l.starts_with("## ") { 2 } else { 0 } }

/// One section: the first heading (## or ###) that contains `title`, up to the next heading of the same level or above
fn section(title: &str) -> Option<String> {
    let all = whole();
    let lines: Vec<&str> = all.split('\n').collect();
    let t = title.to_lowercase();
    let start = lines.iter().position(|l| level(l) > 0 && l.to_lowercase().contains(&t))?;
    let lv = level(lines[start]);
    let stop = (start + 1..lines.len()).find(|&i| level(lines[i]) > 0 && level(lines[i]) <= lv).unwrap_or(lines.len());
    Some(format!("{}\n", lines[start..stop].join("\n").trim_end()))
}

fn headings() -> Vec<String> {
    whole().split('\n').filter(|l| l.starts_with("## ") || l.starts_with("### ")).map(|l| l.to_string()).collect()
}

/// The reference, or one section of it; Err: no such section, with the list of sections
pub fn text(title: Option<String>) -> Result<String, String> {
    match title.as_deref() {
        None | Some("") => Ok(whole()),
        Some(t) => section(t).ok_or_else(|| format!("no section '{}'; the sections are:\n{}", t, headings().join("\n"))),
    }
}
