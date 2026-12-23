//! Run random storage programs with and without whole-function optimization.
//! Results, errors, events, storage and lifetimes must agree after every call.
//!
//! The programs name one entry through several keys, write and fail while
//! computing keys, and delete, recreate and extend entries. Set `SORO_FUZZ`
//! to the number of programs and `SORO_FUZZ_SEED` to the first one.
//!
//! Run with `--release`. With overflow checks, the SDK's cost estimate panics
//! when a call replaces an entry with one that expires sooner.
use soroban_sdk::{
    Address, Env, Error, IntoVal, Symbol, Val, Vec,
    testutils::{Address as _, EnvTestConfig, Events, Ledger},
    xdr::{LedgerEntryData, ScVal},
};
use std::{
    fmt::Write,
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering},
    },
};

const PARAMS: &str = "a: Address, b: Address, k: u32";

struct Random(u64);

impl Random {
    fn new(seed: u64) -> Self {
        // SplitMix64, so that neighboring seeds are unrelated.
        let mut z = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        Self((z ^ (z >> 31)) | 1)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
    fn chance(&mut self, percent: u64) -> bool {
        self.below(100) < percent
    }
    fn pick<'a>(&mut self, items: &[&'a str]) -> &'a str {
        items[self.below(items.len() as u64) as usize]
    }
}

/// Writes one contract. Functions only call those written before them.
struct Program {
    random: Random,
    text: String,
    /// Helpers that return one of their addresses, or a number.
    addresses: std::vec::Vec<String>,
    numbers: std::vec::Vec<String>,
    bindings: usize,
}

impl Program {
    fn helper(&mut self, address: bool) -> Option<String> {
        let names = if address {
            &self.addresses
        } else {
            &self.numbers
        };
        let count = names.len() as u64;
        let name = (count > 0).then(|| names[self.random.below(count) as usize].clone())?;
        let (a, b) = (self.random.pick(&["a", "b"]), self.random.pick(&["a", "b"]));
        Some(format!(
            "{name}({a}, {b}, {})",
            self.random.pick(&["k", "0", "1"])
        ))
    }
    fn account(&mut self, depth: usize) -> String {
        if depth < 2
            && self.random.chance(25)
            && let Some(call) = self.helper(true)
        {
            return call;
        }
        self.random.pick(&["a", "b"]).into()
    }
    fn entry(&mut self, depth: usize) -> String {
        let store = self
            .random
            .pick(&["p", "q", "t", "i", "m", "long_storage_name"]);
        let index = if depth < 2 && self.random.chance(20) {
            self.number(depth + 1)
        } else {
            self.random.pick(&["k", "k", "0", "1"]).into()
        };
        match store {
            "i" => "i".into(),
            "t" | "m" => format!("{store}[{index} % 3]"),
            "q" => format!("q[{}, {index} % 3]", self.account(depth)),
            _ => format!("{store}[{}]", self.account(depth)),
        }
    }
    fn number(&mut self, depth: usize) -> String {
        let choice = if depth > 2 { 0 } else { self.random.below(100) };
        match choice {
            0..25 => self.random.pick(&["k", "1", "2", "7"]).into(),
            25..55 => format!(
                "(read {} ?? {})",
                self.entry(depth + 1),
                self.random.below(9)
            ),
            55..62 => {
                let error = self.random.pick(&["Low", "High", "trap"]);
                format!("(read {} else {error})", self.entry(depth + 1))
            }
            62..75 => self.helper(false).unwrap_or_else(|| "3".into()),
            75..85 => {
                let condition = self.condition(depth + 1);
                let (yes, no) = (self.number(depth + 1), self.number(depth + 1));
                format!("(if {condition} {{ {yes} }} else {{ {no} }})")
            }
            _ => format!(
                "(({} + {}) % 1000)",
                self.number(depth + 1),
                self.number(depth + 1)
            ),
        }
    }
    fn condition(&mut self, depth: usize) -> String {
        if self.random.chance(50) {
            return format!("exists {}", self.entry(depth + 1));
        }
        let (left, right) = (self.number(depth + 1), self.number(depth + 1));
        format!(
            "{left} {} {right}",
            self.random.pick(&["==", "<", ">", "!="])
        )
    }
    fn binding(&mut self) -> String {
        self.bindings += 1;
        format!("v{}", self.bindings)
    }
    fn statements(&mut self, count: u64, depth: usize) {
        for _ in 0..count {
            let line = match self.random.below(100) {
                0..30 => format!("write {} = {}", self.entry(0), self.number(0)),
                30..38 => format!("delete {}", self.entry(0)),
                38..50 => {
                    let key = match self.random.below(4) {
                        0 => format!("p[{}]", self.account(2)),
                        1 => format!("q[{}, k % 3]", self.account(2)),
                        2 => "t[k % 3]".into(),
                        _ => format!("long_storage_name[{}]", self.account(2)),
                    };
                    let target = self.random.pick(&["200", "200", "300"]);
                    let renew =
                        format!("if exists {key} {{ extend {key} to {target} threshold 100 }}");
                    let mut line = renew.clone();
                    if self.random.chance(40) {
                        // Renew again after the entry may have been replaced.
                        // Once written, it can also be extended without a test.
                        let direct = format!("extend {key} to {target} threshold 100");
                        let again = if self.random.chance(50) {
                            &direct
                        } else {
                            &renew
                        };
                        write!(line, "\nwrite {key} = k\n{again}").unwrap();
                        if self.random.chance(50) {
                            write!(line, "\ndelete {key}\nwrite {key} = k\n{again}").unwrap();
                        }
                    }
                    if self.random.chance(60) {
                        let name = self.binding();
                        write!(line, "\nlet {name} = read {key} ?? 0\nwrite i = {name}").unwrap();
                    }
                    line
                }
                50..55 => "extend instance to 200 threshold 100".into(),
                55..65 => {
                    let condition = self.condition(0);
                    format!(
                        "check {condition} else {}",
                        self.random.pick(&["Low", "High"])
                    )
                }
                65..75 if depth < 2 => {
                    let condition = self.condition(0);
                    writeln!(self.text, "if {condition} {{").unwrap();
                    let count = 1 + self.random.below(2);
                    self.statements(count, depth + 1);
                    "}".into()
                }
                75..90 => match self.helper(false) {
                    Some(call) => {
                        let name = self.binding();
                        format!("let {name} = {call}\nemit(topics: ['n'], data: {name})")
                    }
                    None => "write i = k".into(),
                },
                _ => format!("emit(topics: ['e', a], data: {})", self.number(0)),
            };
            writeln!(self.text, "{line}").unwrap();
        }
    }
    fn write(seed: u64) -> String {
        let mut p = Program {
            random: Random::new(seed),
            text: "contract Fuzz {
errors { Low = 1, High = 2 }
persistent p[x: Address]: u32 key ['p', x]
persistent q[x: Address, n: u32]: u32 key ['q', x, n]
persistent long_storage_name[x: Address]: u32 key ['long_storage_name', x]
temporary t[n: u32]: u32 key ['t', n]
instance i: u32
instance m[n: u32]: u32 key ['m', n]
"
            .into(),
            addresses: vec![],
            numbers: vec![],
            bindings: 0,
        };
        for j in 0..3 + p.random.below(4) {
            let name = format!("h{j}");
            let kind = p.random.below(100);
            if (30..50).contains(&kind) {
                writeln!(
                    p.text,
                    "fn s{j}(acc: u32, x: u32) -> u32 {{\nwrite m[x] = acc"
                )
                .unwrap();
                if p.random.chance(60) {
                    let n = p.random.below(4);
                    writeln!(p.text, "check (read i ?? 0) != {n} else High").unwrap();
                }
                if p.random.chance(50) {
                    p.text += "if exists t[x] { extend t[x] to 200 threshold 100 }\n";
                }
                p.text += "return (acc + (read t[x] ?? 4)) % 1000\n}\n";
            }
            let output = if kind < 30 { "Address" } else { "u32" };
            writeln!(p.text, "fn {name}({PARAMS}) -> {output} {{").unwrap();
            let count = p.random.below(4);
            p.statements(count, 0);
            let result = match kind {
                0..30 => p.random.pick(&["a", "b"]).into(),
                30..50 => format!("repeat({}, k, s{j})", 1 + p.random.below(3)),
                _ => p.number(0),
            };
            writeln!(p.text, "return {result}\n}}").unwrap();
            if kind < 30 {
                &mut p.addresses
            } else {
                &mut p.numbers
            }
            .push(name);
        }
        for j in 0..4 {
            writeln!(p.text, "pub fn f{j}({PARAMS}) -> u32 {{").unwrap();
            let count = 1 + p.random.below(5);
            p.statements(count, 0);
            let result = p.number(0);
            writeln!(p.text, "return {result}\n}}").unwrap();
        }
        p.text + "}"
    }
}

/// What a caller can observe after each of a fixed series of calls, and how
/// many calls succeeded.
fn run(wasm: &[u8], seed: u64) -> (std::vec::Vec<String>, usize) {
    let mut e = Env::default();
    e.set_config(EnvTestConfig {
        capture_snapshot_at_drop: false,
    });
    e.ledger().with_mut(|l| {
        l.sequence_number = 1_000;
        // New entries start below the threshold, so extending them matters.
        l.min_persistent_entry_ttl = 60;
        l.min_temp_entry_ttl = 40;
        l.max_entry_ttl = 10_000;
    });
    let accounts = [Address::generate(&e), Address::generate(&e)];
    let id = e.register(wasm, ());
    let mut random = Random::new(!seed);
    let mut seen = vec![];
    let mut succeeded = 0;
    for _ in 0..14 {
        let name = format!("f{}", random.below(4));
        let [a, b] = [(); 2].map(|()| accounts[random.below(2) as usize].clone());
        let k = random.below(4) as u32;
        let args: Vec<Val> = (a, b, k).into_val(&e);
        let result = e.try_invoke_contract::<u32, Error>(&id, &Symbol::new(&e, &name), args);
        succeeded += usize::from(result.is_ok());
        let mut entries = vec![];
        for (_, (entry, live)) in e.to_ledger_snapshot().ledger_entries {
            match &entry.data {
                LedgerEntryData::ContractData(d) => {
                    // The instance also names the code, which differs.
                    let value = match &d.val {
                        ScVal::ContractInstance(i) => format!("{:?}", i.storage),
                        value => format!("{value:?}"),
                    };
                    entries.push(format!(
                        "{:?} {:?} = {value} until {live:?}",
                        d.durability, d.key
                    ));
                }
                LedgerEntryData::ContractCode(_) => entries.push(format!("code until {live:?}")),
                _ => {}
            }
        }
        entries.sort();
        seen.push(format!(
            "{name} {k}: {result:?}\n{:?}\n{}",
            e.events().all(),
            entries.join("\n")
        ));
        if random.chance(33) {
            e.ledger().with_mut(|l| l.sequence_number += 20);
        }
    }
    (seen, succeeded)
}

#[test]
#[ignore = "requires a release build"]
fn optimization_preserves_random_storage_programs() {
    let setting = |name, default| {
        std::env::var(name).map_or(default, |v: String| v.parse::<usize>().expect(name))
    };
    let (first, count) = (setting("SORO_FUZZ_SEED", 0), setting("SORO_FUZZ", 200));
    let next = AtomicUsize::new(first);
    let (succeeded, changed) = (AtomicUsize::new(0), AtomicUsize::new(0));
    let failure = Mutex::new(None);
    std::thread::scope(|scope| {
        for _ in 0..std::thread::available_parallelism().map_or(4, |n| n.get()) {
            scope.spawn(|| {
                loop {
                    let seed = next.fetch_add(1, Ordering::Relaxed);
                    if seed >= first + count || failure.lock().unwrap().is_some() {
                        break;
                    }
                    let source = Program::write(seed as u64);
                    let optimized = soro::compile(&source)
                        .unwrap_or_else(|e| panic!("program {seed}: {e}\n{source}"));
                    let plain = soro::compile_plain(&source).unwrap();
                    changed.fetch_add(usize::from(plain != optimized), Ordering::Relaxed);
                    for calls in 0..3 {
                        let (want, n) = run(&plain, calls);
                        let (got, _) = run(&optimized, calls);
                        succeeded.fetch_add(n, Ordering::Relaxed);
                        if let Some(i) = (0..want.len()).find(|&i| want[i] != got[i]) {
                            *failure.lock().unwrap() = Some(format!(
                                "program {seed}, calls {calls}, step {i}\n\
                                 -- plain\n{}\n-- optimized\n{}\n{source}",
                                want[i], got[i]
                            ));
                            break;
                        }
                    }
                }
            });
        }
    });
    if let Some(failure) = failure.into_inner().unwrap() {
        panic!("{failure}");
    }
    // Guard against a generator that stopped exercising anything.
    let (succeeded, changed) = (succeeded.into_inner(), changed.into_inner());
    println!(
        "{count} programs, {succeeded} of {} calls succeeded",
        count * 42
    );
    assert!(succeeded * 5 > count * 42 && changed * 10 > count * 9);
}
