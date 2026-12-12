// The standard library goes into the binary: `quod` needs no folder beside it but z3.
use std::io::Write;

fn main() {
    // the version is the compiler's, as the F# compiler says it: one number for both
    let fs = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../src/Quod/Diagnostics.fs");
    println!("cargo:rerun-if-changed={}", fs.display());
    let text = std::fs::read_to_string(&fs).unwrap();
    let line = text.lines().find(|l| l.starts_with("let quodVersion = \"")).expect("quodVersion in Diagnostics.fs");
    println!("cargo:rustc-env=QUOD_VERSION={}", line.trim_start_matches("let quodVersion = \"").trim_end().trim_end_matches('"'));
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
