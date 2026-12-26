//! An order read from a line of text, and its answer written as one: the format of test.py, and of the page.
use crate::option::Option__Promo;
use crate::quote::{Answer, Client, Gift, Line, Order, Promo, Refusal, Vat};

fn number(text: &str) -> i64 {
    text.parse().expect("a number")
}

pub fn order(text: &str) -> Order {
    let mut parts = text.split(';');
    let head: Vec<&str> = parts.next().expect("a client").split(' ').collect();
    let lines = parts.map(|p| {
        let p: Vec<&str> = p.split(' ').collect();
        let vat = match p[2] { "Normal" => Vat::Normal, "Middle" => Vat::Middle, _ => Vat::Reduced };
        Line { quantity: number(p[0]), price: number(p[1]), vat }
    });
    let client = match head[0] { "Standard" => Client::Standard, "Loyal" => Client::Loyal, _ => Client::Partner };
    let promo = if head[2] == "-" {
        Option__Promo::None
    } else {
        let f0 = number(head[3]);
        let gift = if head[2] == "Percent" { Gift::Percent { f0 } } else { Gift::Amount { f0 } };
        Option__Promo::Some { f0: Promo { gift, minimum: number(head[4]), last_day: number(head[5]) } }
    };
    Order { lines: lines.collect(), client, promo, day: number(head[1]) }
}

pub fn written(answer: Answer) -> String {
    match answer {
        Answer::Refused { f0: Refusal::WrongLine { f0 } } => format!("WrongLine {f0}"),
        Answer::Refused { f0 } => format!("{f0:?}"),
        Answer::Priced { f0: q } => {
            let s = &q.sums;
            let mut out = format!("{} {} {:?} {} {} {} {} {} {} {} {} {}", s.subtotal, s.client_off, s.fate, s.promo_asked, s.cap, s.promo_off,
                s.goods, s.shipping, s.vat_normal, s.vat_middle, s.vat_reduced, s.total);
            for r in &q.rows {
                out += &format!(";{} {} {}", r.amount, r.share, r.net);
            }
            out
        }
    }
}
