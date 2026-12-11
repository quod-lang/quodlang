// The standard library goes into the binary: `quod` needs no folder beside it but z3.
use std::io::Write;

fn main() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../stdlib");
    println!("cargo:rerun-if-changed={}", dir.display());
    let mut names: Vec<String> = std::fs::read_dir(&dir).unwrap().filter_map(|e| e.ok())
        .map(|e| e.file_name().to_string_lossy().into_owned()).filter(|n| n.ends_with(".quod")).collect();
    names.sort();
    let out = std::path::Path::new(&std::env::var("OUT_DIR").unwrap()).join("stdlib.rs");
    let mut f = std::fs::File::create(out).unwrap();
    writeln!(f, "pub const STDLIB: &[(&str, &str)] = &[").unwrap();
    for n in &names {
        let p = dir.join(n).canonicalize().unwrap();
        writeln!(f, "    ({:?}, include_str!({:?})),", n.trim_end_matches(".quod"), p.display().to_string()).unwrap();
    }
    writeln!(f, "];").unwrap();
}
