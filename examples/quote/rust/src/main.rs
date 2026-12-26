//! Reads an order per line and writes its answer, for test.py. The price comes from quote.rs, generated from quote.quod.
#[allow(dead_code)]
mod option;
#[allow(dead_code)]
mod quote;

mod text;

use std::io::{BufWriter, Write};

fn main() -> std::io::Result<()> {
    let mut out = BufWriter::new(std::io::stdout());
    for line in std::io::stdin().lines() {
        writeln!(out, "{}", text::written(quote::answer(&text::order(&line?))))?;
    }
    out.flush()
}
