//! The rule of the card as WebAssembly: the Rust that quod generated from ../card.quod, and calls that take and give numbers.
#[allow(warnings)] mod card;
use card::Card;

fn read(balance: i32, spent: i32) -> Card {
    let c = Card { balance: balance as i64, spent: spent as i64 };
    assert!(card::is_card(&c));   // what pay requires
    c
}

#[unsafe(no_mangle)]
pub extern "C" fn accepts(balance: i32, spent: i32, amount: i32) -> bool { card::accepts(&read(balance, spent), amount as i64) }

#[unsafe(no_mangle)]
pub extern "C" fn balance_after(balance: i32, spent: i32, amount: i32) -> i32 { card::pay(&read(balance, spent), amount as i64).balance as i32 }

#[unsafe(no_mangle)]
pub extern "C" fn spent_after(balance: i32, spent: i32, amount: i32) -> i32 { card::pay(&read(balance, spent), amount as i64).spent as i32 }
