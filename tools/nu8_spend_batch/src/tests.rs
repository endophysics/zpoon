use std::io::{BufReader, Cursor};

use rand_core::TryRng;
use serde_json::{json, Value};

use super::*;

// Genuine action receipts from exact-a/older-native-serial/2.json; this test
// envelope does not claim their source identity or replace the source reader.
fn request(mode: &str, width: usize, quota: usize) -> Value {
    json!({
        "group": {
            "session": "1", "generation": 2, "occurrence": 3,
            "source": "ab".repeat(32), "context": "cd".repeat(32),
            "pool": "ironwood", "revision": "PostNu6_3", "role": "actionSignature",
        },
        "members": [
            {
                "index": 0,
                "key": "c41d9984e29085892ba582b0c97c2da235ebe322f8d1c6868dc43f4bda2cbab0",
                "message": "4f5ca5d8e953fe6a97386e09e512d22e00d613d91301054126f93e3e9565ef96",
                "signature": "bbb296020960ccfaa6389d5c252aa32548db870c15c060ef61511e52967727a3c837087bb3451eadcc58f22f0942c3543f347ccfc97a437f4b2f2af873c14311",
            }, {
                "index": 1,
                "key": "d81216fece019f3f26e3094be245ea51ad15493b170a04683e2408ca2e13402f",
                "message": "b704476434788aa3397446ac1cc6292eabd7705813a09b672e16170d19e141c2",
                "signature": "6a3df955170007e8bb740bb490625ab59b06a9fbe7f562fb9e5405dbcc097823699a69858d1ae156b784c0e4b78a93f883a3ad0f3d8387598d2d261e575e8428",
            }
        ],
        "mode": mode, "width": width, "quota": quota,
    })
}

// This source is reachable only from unit tests. The wire has no entropy input.
fn test_fill() -> impl FnMut(&mut [u8]) -> Result<(), ()> {
    let mut counter = 0;
    move |dst| {
        for draw in dst.chunks_exact_mut(16) {
            counter += 1;
            draw.fill(counter);
        }
        Ok(())
    }
}

#[test]
fn genuine_certificate_and_strict_receipts_are_distinct() {
    for (mode, quota) in [("serial", 2), ("audit", 2), ("conditional", 0)] {
        let request = request(mode, 2, quota);
        let line = serde_json::to_vec(&request).unwrap();
        let result = FrozenRequest::parse(&line).unwrap().evaluate(test_fill());
        assert_eq!(result.status, Status::Accepted);
        assert_eq!(result.reason, None);
        let [chunk] = result.chunks.as_slice() else {
            panic!("expected one whole chunk")
        };
        assert_eq!((chunk.start, chunk.count), (0, 2));
        assert_eq!(chunk.aggregate, (mode != "serial").then_some(true));
        assert_eq!(chunk.random_bytes, if mode == "serial" { 0 } else { 32 });
        assert_eq!(
            chunk.individual.as_slice(),
            if mode == "conditional" {
                &[][..]
            } else {
                &[true, true][..]
            }
        );
        assert!(!chunk.fallback && !chunk.discrepancy);
        let reply = serde_json::to_value(Reply::Evaluated(result)).unwrap();
        assert_eq!(reply["request"], request);
    }
}

#[test]
fn rejection_checks_every_member_and_accounts_fallback_once() {
    for invalid_position in 0..2 {
        for mode in ["audit", "conditional"] {
            let mut request = request(mode, 2, 2);
            request["members"][invalid_position]["message"] = json!("00".repeat(32));
            let line = serde_json::to_vec(&request).unwrap();
            let result = FrozenRequest::parse(&line).unwrap().evaluate(test_fill());
            assert_eq!(result.status, Status::Rejected);
            let [chunk] = result.chunks.as_slice() else {
                panic!("expected one whole chunk")
            };
            let mut verdicts = [true, true];
            verdicts[invalid_position] = false;
            assert_eq!(chunk.individual, verdicts);
            assert_eq!(chunk.aggregate, Some(false));
            assert_eq!(chunk.fallback, mode == "conditional");
            assert!(!chunk.discrepancy);
        }
    }
}

#[test]
fn a_later_failed_chunk_retains_aggregate_when_quota_is_exhausted() {
    let mut request = request("conditional", 1, 1);
    for member in request["members"].as_array_mut().unwrap() {
        member["message"] = json!("00".repeat(32));
    }
    let line = serde_json::to_vec(&request).unwrap();
    let result = FrozenRequest::parse(&line).unwrap().evaluate(test_fill());
    assert_eq!(result.status, Status::Operational);
    assert_eq!(result.reason, Some(OperationalReason::Quota));
    let [first, second] = result.chunks.as_slice() else {
        panic!("expected both chunks")
    };
    assert_eq!(first.aggregate, Some(false));
    assert!(first.fallback);
    assert_eq!(first.individual, [false]);
    assert_eq!(second.aggregate, Some(false));
    assert_eq!(
        (second.start, second.count, second.random_bytes),
        (1, 1, 16)
    );
    assert!(!second.fallback);
    assert!(second.individual.is_empty());
}

#[test]
fn audit_and_serial_do_not_start_when_group_quota_is_insufficient() {
    for mode in ["serial", "audit"] {
        let line = serde_json::to_vec(&request(mode, 1, 1)).unwrap();
        let result = FrozenRequest::parse(&line)
            .unwrap()
            .evaluate(|_| panic!("quota must refuse before drawing"));
        assert_eq!(result.status, Status::Operational);
        assert_eq!(result.reason, Some(OperationalReason::Quota));
        assert!(result.chunks.is_empty());
    }
}

#[test]
fn malformed_signature_encodings_are_semantic_rejections() {
    for malformed in 0..2 {
        let mut request = request("audit", 2, 2);
        let signature = request["members"][malformed]["signature"].as_str().unwrap();
        request["members"][malformed]["signature"] =
            json!(format!("{}{}", &signature[..64], "ff".repeat(32)));
        let line = serde_json::to_vec(&request).unwrap();
        let result = FrozenRequest::parse(&line).unwrap().evaluate(test_fill());
        assert_eq!(result.status, Status::Rejected);
        let chunk = &result.chunks[0];
        assert_eq!(
            (chunk.aggregate, chunk.random_bytes),
            (Some(false), malformed * 16)
        );
        assert!(!chunk.individual[malformed]);
        assert!(chunk.individual[1 - malformed]);
        assert!(!chunk.discrepancy);
    }
}

#[test]
fn entropy_failure_is_operational_before_individual_verification() {
    for (width, fill, bytes) in [(2, None, 0), (1, Some(0), 16), (2, Some(1), 32)] {
        let line = serde_json::to_vec(&request("audit", width, 2)).unwrap();
        let mut fills = 0;
        let result = FrozenRequest::parse(&line).unwrap().evaluate(|dst| {
            fills += 1;
            assert_eq!(dst.len(), width * 16);
            let byte = fill.ok_or(())?;
            dst.fill(byte);
            Ok(())
        });
        assert_eq!(fills, 1);
        assert_eq!(result.status, Status::Operational);
        assert_eq!(result.reason, Some(OperationalReason::Entropy));
        let [chunk] = result.chunks.as_slice() else {
            panic!("expected only the first attempted chunk")
        };
        assert_eq!((chunk.start, chunk.count), (0, width));
        assert_eq!(chunk.aggregate, None);
        assert_eq!(chunk.random_bytes, bytes);
        assert!(chunk.individual.is_empty());
        assert!(!chunk.fallback && !chunk.discrepancy);
    }
}

#[test]
fn a_draw_cannot_be_reused_in_a_later_chunk() {
    let line = serde_json::to_vec(&request("conditional", 1, 0)).unwrap();
    let result = FrozenRequest::parse(&line).unwrap().evaluate(|dst| {
        dst.fill(1);
        Ok(())
    });
    assert_eq!(result.status, Status::Operational);
    assert_eq!(result.reason, Some(OperationalReason::Entropy));
    let [first, second] = result.chunks.as_slice() else {
        panic!("expected both chunks")
    };
    assert_eq!(first.aggregate, Some(true));
    assert_eq!(second.aggregate, None);
    assert_eq!(second.random_bytes, 16);
}

// Manual evidence lane: production has no switch for injecting coins. The
// exercise uses the same frozen request and evaluator with a test-only source.
#[test]
#[ignore = "requires source-bound requests from the focused batch reader"]
fn focused_entropy_replay() {
    let dir = std::path::PathBuf::from(std::env::var_os("NU8_SPEND_BATCH_TEST_EVIDENCE").unwrap());
    let input = BufReader::new(std::fs::File::open(dir.join("test.requests")).unwrap());
    let mut replies = std::fs::File::create_new(dir.join("test.replies")).unwrap();
    let mut calls = std::fs::File::create_new(dir.join("test.fills")).unwrap();
    let mut requests = input.lines();
    // Two chunks reuse the same nonzero draw; the next request receives zero;
    // the last fill reports failure without returning usable bytes.
    for byte in [Some(1), Some(0), None] {
        let line = requests.next().unwrap().unwrap();
        let frozen = FrozenRequest::parse(line.as_bytes()).unwrap();
        let mut fills = Vec::new();
        let mut result = frozen.evaluate(|dst| {
            let fill_hex = byte.map(|value| {
                dst.fill(value);
                hex::encode(&*dst)
            });
            fills.push(json!({"requestedBytes": dst.len(), "provided": fill_hex}));
            byte.ok_or(()).map(|_| ())
        });
        result.randomness = "test-injected-after-freeze";
        serde_json::to_writer(&mut replies, &Reply::Evaluated(result)).unwrap();
        writeln!(replies).unwrap();
        serde_json::to_writer(&mut calls, &fills).unwrap();
        writeln!(calls).unwrap();
    }
    assert!(requests.next().is_none());
}

#[test]
fn comparison_rejects_unowned_steps_and_caller_allocations() {
    let opening = json!({
        "session": "01".repeat(16), "epoch": 1, "plan": "ab".repeat(32),
        "request": request("conditional", 2, 0)
    });
    let step = json!({
        "session": "01".repeat(16), "epoch": 1, "plan": "ab".repeat(32),
        "serial": 0, "start": 0, "count": 2
    });
    for (field, value) in [("epoch", json!(2)), ("start", json!(1)), ("allocation", json!("11".repeat(32)))] {
        let mut invalid_step = step.clone();
        invalid_step[field] = value;
        let mut input = Cursor::new(format!("{opening}\n{invalid_step}\n").into_bytes());
        let mut output = Vec::new();
        assert_eq!(compare::serve(&mut input, &mut output).unwrap_err().kind(), io::ErrorKind::InvalidData);
        assert_eq!(serde_json::from_slice::<Value>(&output).unwrap(), opening);
    }
}

#[test]
fn one_use_adapter_requires_exact_word_consumption() {
    let mut history = DrawHistory::default();
    let mut fill = test_fill();
    let mut short = history.allocate(1, &mut fill).unwrap();
    let _ = short.try_next_u64().unwrap();
    assert!(!short.finish());
    let mut exact = history.allocate(1, &mut fill).unwrap();
    let _ = exact.try_next_u64().unwrap();
    let _ = exact.try_next_u64().unwrap();
    assert!(exact.finish());
}

#[test]
fn strict_disagreement_uses_individual_verdict() {
    for aggregate in [false, true] {
        let mut chunk = Chunk {
            start: 0,
            count: 2,
            aggregate: Some(aggregate),
            individual: vec![true, !aggregate],
            fallback: false,
            discrepancy: false,
            random_bytes: 32,
            rng_bytes: 32,
            aggregate_ns: 0,
            individual_ns: 0,
        };
        assert_eq!(chunk.accepted(), !aggregate);
        assert!(chunk.discrepancy);
    }
}

#[test]
fn incompatible_or_noncanonical_inputs_never_yield_a_certificate() {
    let mut input = Vec::new();
    for (path, value) in [
        ("/group/role", json!("bindingSignature")),
        ("/group/revision", json!("PostNu6_2")),
        ("/group/session", json!("01")),
        ("/group/generation", json!(-1)),
        ("/members/0/key", json!("00".repeat(32))),
        ("/members/0/key", json!("ff".repeat(32))),
        ("/members/0/message", json!("AB".repeat(32))),
        ("/members/1/index", json!(0)),
        ("/width", json!(17)),
    ] {
        let mut request = request("serial", 1, 2);
        *request.pointer_mut(path).unwrap() = value;
        serde_json::to_writer(&mut input, &request).unwrap();
        input.push(b'\n');
    }
    let mut supplied_seed = request("serial", 1, 2);
    supplied_seed["seed"] = json!(1);
    serde_json::to_writer(&mut input, &supplied_seed).unwrap();
    input.push(b'\n');

    let original = request("serial", 1, 2);
    let positional = json!([original["group"], original["members"], "serial", 1, 2]);
    serde_json::to_writer(&mut input, &positional).unwrap();
    input.push(b'\n');
    let mut nested = original.clone();
    let group = &original["group"];
    nested["group"] = json!([
        group["session"],
        group["generation"],
        group["occurrence"],
        group["source"],
        group["context"],
        group["pool"],
        group["revision"],
        group["role"],
    ]);
    serde_json::to_writer(&mut input, &nested).unwrap();
    input.push(b'\n');
    let mut nested = original.clone();
    let member = &original["members"][0];
    nested["members"][0] = json!([
        member["index"],
        member["key"],
        member["message"],
        member["signature"]
    ]);
    serde_json::to_writer(&mut input, &nested).unwrap();
    input.push(b'\n');

    let mut output = Vec::new();
    serve(&mut Cursor::new(input), &mut output).unwrap();
    let rows = String::from_utf8(output).unwrap();
    assert_eq!(rows.lines().count(), 13);
    for row in rows.lines() {
        let value: Value = serde_json::from_str(row).unwrap();
        assert_eq!(value["status"], "unsupported");
        assert_eq!(value.as_object().unwrap().len(), 2);
    }
}

#[test]
fn framing_stays_bounded_and_recovers_for_the_next_row() {
    let request = request("serial", 1, 2);
    let wire = serde_json::to_vec(&request).unwrap();
    let mut input = vec![b' '; MAX_LINE + 1];
    input.push(b'\n');
    input.extend_from_slice(&wire);
    input.resize(input.len() + MAX_LINE - wire.len(), b' ');
    input.push(b'\n');
    input.extend_from_slice(&wire); // Missing the final NDJSON delimiter.
    let mut output = Vec::new();
    serve(
        &mut BufReader::with_capacity(257, Cursor::new(input)),
        &mut output,
    )
    .unwrap();
    let output = String::from_utf8(output).unwrap();
    let mut rows = output
        .lines()
        .map(|line| serde_json::from_str::<Value>(line).unwrap());
    assert_eq!(
        rows.next().unwrap(),
        json!({"status":"unsupported","reason":"line-too-long"})
    );
    let valid = rows.next().unwrap();
    assert_eq!(valid["status"], "accepted");
    assert_eq!(valid["request"], request);
    assert_eq!(
        rows.next().unwrap(),
        json!({"status":"unsupported","reason":"missing-newline"})
    );
    assert!(rows.next().is_none());
}
