//! The memory-region metadata (`safe check --mem-regions`, docs/typed/mem-disambig.md).

use nocompiler_typed::{rv64::asm, rv64::check, rv64::export};
use serde_json::Value;
use std::path::PathBuf;

fn regions(file: &str) -> Value {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/corpus/typed")
        .join(file);
    let prog = asm::parse(&std::fs::read_to_string(path).unwrap()).unwrap();
    let (_, rep) = check::check_program(&prog, false);
    export::mem_regions(&prog, &rep, None)
}

fn function<'a>(j: &'a Value, name: &str) -> &'a Value {
    j["functions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["name"] == name)
        .unwrap()
}

/// musl memcpy: every load is in the source, every store in the destination, and the two
/// are disjoint (the destination is exclusive).
#[test]
fn memcpy_loads_and_stores_apart() {
    let j = regions("musl/memcpy.s");
    let f = function(&j, "memcpy");
    let regions = f["regions"].as_array().unwrap();
    assert_eq!(regions.len(), 2);
    let tag = |text: &str| {
        regions
            .iter()
            .find(|r| r["capability"].as_str().unwrap().starts_with(text))
            .unwrap()["region"]
            .as_u64()
            .unwrap()
    };
    let (s, d) = (tag("s |->"), tag("d |->"));
    let accesses = f["accesses"].as_array().unwrap();
    assert!(!accesses.is_empty());
    for a in accesses {
        let (want, other) = if a["operation"] == "load" {
            (s, d)
        } else {
            (d, s)
        };
        assert_eq!(a["region"].as_u64(), Some(want), "{a}");
        assert_eq!(a["disjoint_regions"], serde_json::json!([other]), "{a}");
    }
}

/// A capability a callee gives is created afresh on every call: an access to it has no
/// region. The save slots are a region of their own.
#[test]
fn given_capability_has_no_region() {
    let j = regions("note_malloc.s");
    let f = function(&j, "use_heap");
    let accesses = f["accesses"].as_array().unwrap();
    let by_off = |off: u64| accesses.iter().find(|a| a["offset"] == off).unwrap();
    // sd zero, 0(s1) and sd zero, 24(s1): into the block malloc gave
    for off in [28, 32] {
        assert_eq!(by_off(off)["region"], Value::Null, "{off}");
        assert_eq!(by_off(off)["disjoint_regions"], serde_json::json!([]));
    }
    // sd ra, 8(sp) and sd s1, 0(sp): save slots
    let slot = by_off(4)["region"].as_u64().unwrap();
    assert_eq!(by_off(8)["region"].as_u64(), Some(slot));
    let regions = f["regions"].as_array().unwrap();
    assert_eq!(regions[slot as usize - 1]["origin"], "slots");
}
