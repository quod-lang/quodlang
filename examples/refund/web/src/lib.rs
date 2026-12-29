//! The gate as WebAssembly: the Rust that quod generated from ../refund.quod, and calls that take and give numbers.
//! The order of the task is number `id`. An approval is its order, its amount, its end and whether it was used; `until` below 0: nobody signed.
#[allow(warnings)] mod refund;
use refund::{Answer, Approval, Order, Request};

struct Asked { order: Order, approval: Approval, request: Request, now: i64 }

#[allow(clippy::too_many_arguments)]
fn read(id: i32, paid: i32, refunded: i32, order: i32, amount: i32, until: i32, used: i32, asked: i32, wanted: i32, now: i32) -> Asked {
    let o = Order { id: id as i64, paid: paid as i64, refunded: refunded as i64 };
    assert!(refund::is_order(&o));   // what order_after requires
    let approval = if until < 0 { Approval::Unsigned } else { Approval::Signed { order: order as i64, amount: amount as i64, until: until as i64, used: used != 0 } };
    Asked { order: o, approval, request: Request { order: asked as i64, amount: wanted as i64 }, now: now as i64 }
}

macro_rules! call {
    ($name:ident, $x:ident => $body:expr) => {
        #[unsafe(no_mangle)]
        pub extern "C" fn $name(id: i32, paid: i32, refunded: i32, order: i32, amount: i32, until: i32, used: i32, asked: i32, wanted: i32, now: i32) -> i32 {
            let $x = read(id, paid, refunded, order, amount, until, used, asked, wanted, now);
            $body
        }
    };
}

call!(answer, x => match refund::answer(&x.order, &x.approval, &x.request, x.now) { Answer::Allow => 0, Answer::AskAPerson => 1, Answer::Deny => 2 });
call!(refunded_after, x => refund::order_after(&x.order, &x.approval, &x.request, x.now).refunded as i32);
call!(used_after, x => matches!(refund::approval_after(&x.order, &x.approval, &x.request, x.now), Approval::Signed { used: true, .. }) as i32);
