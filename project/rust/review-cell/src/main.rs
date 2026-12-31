#![forbid(unsafe_code)]
use std::io::{self, BufRead};

#[derive(Clone, Copy)]
struct Account {
    status: u32,
    balance: u32,
    spent: u32,
    effects: u32,
    audit: u32,
}

struct Request<'a> {
    command: &'a str,
    scope: &'a str,
    tenant: &'a str,
    worker: &'a str,
    writer: &'a str,
    epoch: u32,
    current: u32,
    tick: u32,
    expiry: u32,
    authorized: bool,
    correlated: bool,
    cost: u32,
}

const AVAILABLE: u32 = 0;
const UNCERTAIN: u32 = 1;
const RECEIVED: u32 = 2;
const ABSENT: u32 = 3;
const CREDITED: u32 = 4;

/// The adapter bounds all numeric inputs to 16 bits. One invocation handles one cell.
fn transition(mut a: Account, r: Request<'_>) -> Account {
    if r.scope != r.tenant || r.worker != r.writer || r.epoch != r.current
        || r.tick >= r.expiry || !r.authorized
    {
        return a;
    }
    match (a.status, r.command) {
        (AVAILABLE, "commit") if r.cost > 0 && r.cost <= a.balance => {
            a.status = UNCERTAIN;
            a.balance -= r.cost;
            a.spent += r.cost;
            a.effects += 1;
            a.audit += 1;
        }
        (UNCERTAIN, "confirm") if r.correlated => a.status = RECEIVED,
        (UNCERTAIN, "reject") if r.correlated => a.status = ABSENT,
        (ABSENT, "compensate") if r.correlated => {
            a.status = CREDITED;
            a.balance += a.spent;
            a.spent = 0;
            a.audit += 1;
        }
        _ => {}
    }
    a
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let v: Vec<_> = line.split_ascii_whitespace().collect();
        assert_eq!(v.len(), 17);
        let n = |i: usize| u32::from(v[i].parse::<u16>().unwrap());
        assert!(n(0) <= CREDITED && n(14) <= 1 && n(15) <= 1);
        let a = Account { status: n(0), balance: n(1), spent: n(2), effects: n(3), audit: n(4) };
        let r = Request {
            command: v[5], scope: v[6], tenant: v[7], worker: v[8], writer: v[9],
            epoch: n(10), current: n(11), tick: n(12), expiry: n(13),
            authorized: n(14) == 1, correlated: n(15) == 1, cost: n(16),
        };
        let b = transition(a, r);
        println!("{} {} {} {} {}", b.status, b.balance, b.spent, b.effects, b.audit);
    }
}
