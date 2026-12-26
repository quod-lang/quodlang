//! The rules of the quote as WebAssembly: the Rust that quod generated for `../rust`, and a few calls for the page.
//! Text goes in at `room`, and comes out at `address`.
#[allow(warnings)] #[path = "../../rust/src/option.rs"] mod option;
#[allow(warnings)] #[path = "../../rust/src/quote.rs"] mod quote;
#[path = "../../rust/src/text.rs"] mod text;

use quote::{Client, Vat};
use std::cell::RefCell;

thread_local! {
    static IN: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    static OUT: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

fn say(text: String) -> usize {
    OUT.with_borrow_mut(|b| { *b = text.into_bytes(); b.len() })
}

/// Where to write the order: `length` bytes
#[unsafe(no_mangle)]
pub extern "C" fn room(length: usize) -> *mut u8 {
    IN.with_borrow_mut(|b| { *b = vec![0; length]; b.as_mut_ptr() })
}

/// The answer to the order written at `room`; returns its length
#[unsafe(no_mangle)]
pub extern "C" fn answer() -> usize {
    let line = IN.with_borrow(|b| String::from_utf8_lossy(b).into_owned());
    say(text::written(quote::answer(&text::order(&line))))
}

/// How many units of a line are at each of the four rates
#[unsafe(no_mangle)]
pub extern "C" fn units(quantity: u32) -> usize {
    let u = quote::units_of(quantity as i64);
    say(format!("{} {} {} {}", u.full, u.five, u.ten, u.fifteen))
}

/// What the page writes in its labels, in thousandths: VAT (normal, middle, reduced), clients (standard, loyal, partner), units
/// (the four rates); then from how many cents shipping is free
#[unsafe(no_mangle)]
pub extern "C" fn rates() -> usize {
    let mut all: Vec<i64> = [Vat::Normal, Vat::Middle, Vat::Reduced].iter().map(quote::vat_rate).collect();
    all.extend([Client::Standard, Client::Loyal, Client::Partner].iter().map(quote::client_rate));
    all.extend([1, 10, 50, 100].map(quote::unit_rate));
    all.push(quote::free_from());
    say(all.iter().map(i64::to_string).collect::<Vec<_>>().join(" "))
}

#[unsafe(no_mangle)]
pub extern "C" fn address() -> *const u8 { OUT.with_borrow(|b| b.as_ptr()) }
