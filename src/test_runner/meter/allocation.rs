//! Discover both stock CPU cliffs independently. The Python inventory checks
//! every visited count, including the successful boundary and all recoveries.
use super::*;

const CPU: i64 = 100_000_000;
const CLIFFS: [u32; 2] = [533_037, 489_023];
const BUDGET: ScVal = ScVal::Error(ScError::Budget(ScErrorCode::ExceededLimit));
const OVERFLOW: ScVal = ScVal::Error(ScError::WasmVm(ScErrorCode::InvalidAction));

fn probe(wasm: &[u8], root: &Path, schema: &crate::ir::Contract, count: u32) -> Vec<Call> {
    let mut test = Test::new(wasm, schema, root, 30).unwrap();
    test.paired_meter = true;
    let id = test.current.clone();
    test.invoke(&id, None, &[], CallMode::Try).unwrap();
    for n in [count, 5] {
        test.invoke(&id, Some("sum"), &[ScVal::U32(n)], CallMode::Try)
            .unwrap();
    }
    test.calls
}

fn expected(count: u32, cliff: u32) -> ScVal {
    let n = u64::from(count);
    match u32::try_from(n * n.saturating_sub(1) / 2) {
        Ok(sum) => ScVal::U32(sum),
        Err(_) if count < cliff => OVERFLOW,
        Err(_) => BUDGET,
    }
}

#[test]
#[ignore = "requires pinned Stellar alloc WASM; run via conformance/allocation.py"]
fn paired_allocation_limits() {
    let mut file = stock::journal("alloc");
    let root = Path::new("examples/soroban-examples/alloc");
    let src = std::fs::read_to_string(root.join("alloc.soro")).unwrap();
    let sdk = std::fs::read("target/reference/matched/alloc/reference.wasm").unwrap();
    let (contract, _) = syntax::parse_suite(&src, root).unwrap();
    let program = compile_contract(contract, 30).unwrap();
    for wasm in [&program.wasm, &sdk] {
        assert_eq!(wasm_protocol(wasm), Ok(30));
    }
    abi::check("alloc", &program, &sdk, &abi::sha256(&sdk), root, 30).unwrap();
    let mut probes = BTreeMap::new();
    let mut observe = |count| {
        let pair = probes.entry(count).or_insert_with(|| {
            [&program.wasm, &sdk].map(|wasm| probe(wasm, root, &program.schema, count))
        });
        pair.each_ref().map(|calls| calls[1].outcome == BUDGET)
    };
    // Retain the earlier growth and failure boundaries even if codegen moves.
    for count in [
        0,
        1,
        2,
        3,
        4,
        5,
        8191,
        8192,
        8193,
        16385,
        32767,
        32768,
        32769,
        65535,
        65536,
        65537,
        92681,
        92682,
        92683,
        92684,
        131071,
        131072,
        131073,
        262143,
        262144,
        262145,
        489022,
        489023,
        489024,
        500000,
        524288,
        524289,
        524290,
        533035,
        533036,
        533037,
        1_000_000,
        u32::MAX,
    ] {
        observe(count);
    }
    let mut found = [0; 2];
    for (side, cliff) in found.iter_mut().enumerate() {
        let (mut lo, mut hi) = (92683, u32::MAX);
        while hi - lo > 1 {
            let mid = lo + (hi - lo) / 2;
            if observe(mid)[side] {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        observe(hi - 1);
        observe(hi);
        observe(hi.saturating_add(1));
        *cliff = hi;
    }
    println!("FIRST_BUDGET Soro {} SDK {}", found[0], found[1]);
    let mut gaps = vec![];
    for (count, [a, b]) in probes {
        let case = format!("sum({count})");
        assert_eq!([a.len(), b.len()], [3, 3]);
        for (i, (x, y)) in a.iter().zip(&b).enumerate() {
            stock::emit(&mut file, "alloc", &case, i, x, y);
            assert_call_state("alloc", &case, i, x, y);
            assert_ne!(x.implementation, y.implementation);
            let left = costs(x.resources.as_ref().unwrap());
            let right = costs(y.resources.as_ref().unwrap());
            if left.iter().zip(right).any(|(&s, r)| s > r) {
                gaps.push(format!("{case} #{i} costs: {left:?} vs {right:?}"));
            }
            for (call, cliff) in [(x, CLIFFS[0]), (y, CLIFFS[1])] {
                let want = match i {
                    0 => ScVal::Void,
                    1 => expected(count, cliff),
                    _ => ScVal::U32(10),
                };
                if call.outcome != want
                    || call.success == matches!(want, ScVal::Error(_))
                    || (call.cpu > CPU) != (want == BUDGET)
                {
                    gaps.push(format!(
                        "{case} #{i}: expected {want:?}, got {:?} CPU {}",
                        call.outcome, call.cpu
                    ));
                }
                if i > 0 {
                    assert!(call.auth.is_empty());
                    assert_eq!(call.before, call.storage);
                }
            }
        }
    }
    assert_eq!(found, CLIFFS);
    assert!(gaps.is_empty(), "{}", gaps.join("\n"));
}
