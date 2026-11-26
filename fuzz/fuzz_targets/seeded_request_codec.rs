#![no_main]

use libfuzzer_sys::fuzz_target;
use validation_core::{context_wire, seeded_wire};

macro_rules! canonical_field {
    ($bytes:expr, $decode:path, $encode:path) => {
        if let Ok(value) = $decode($bytes) {
            let encoded = $encode(&value).expect("decoded seeded field must re-encode within its cap");
            assert_eq!(encoded, $bytes, "seeded decoder accepted a noncanonical field");
        }
    };
}

// Selector zero covers complete frames; the other selectors remove the outer
// magic barrier so libFuzzer also reaches every seeded structured field decoder.
fuzz_target!(|data: &[u8]| {
    let Some((&selector, payload)) = data.split_first() else {
        return;
    };
    match selector % 13 {
        0 => {
            if let Ok(frame) = context_wire::decode(payload, seeded_wire::REQUEST_MAGIC) {
                let encoded = context_wire::encode(seeded_wire::REQUEST_MAGIC, &frame.digest, &frame.records)
                    .expect("decoded seeded frame must re-encode within its cap");
                assert_eq!(encoded, payload, "seeded framing changed supplied bytes");
                for record in frame.records {
                    if record.tag == seeded_wire::PREPARE {
                        canonical_field!(
                            record.payload,
                            seeded_wire::decode_preparation,
                            seeded_wire::encode_preparation
                        );
                    }
                }
            }
        }
        1 => canonical_field!(payload, seeded_wire::decode_preparation, seeded_wire::encode_preparation),
        2 => canonical_field!(payload, seeded_wire::decode_plan, seeded_wire::encode_plan),
        3 => canonical_field!(payload, seeded_wire::decode_transition, seeded_wire::encode_transition),
        4 => canonical_field!(payload, seeded_wire::decode_commit, seeded_wire::encode_commit),
        5 => canonical_field!(payload, seeded_wire::decode_undo, seeded_wire::encode_undo),
        6 => canonical_field!(payload, seeded_wire::decode_results, seeded_wire::encode_results),
        7 => canonical_field!(payload, seeded_wire::decode_entries, seeded_wire::encode_entries),
        8 => canonical_field!(payload, seeded_wire::decode_changes, seeded_wire::encode_changes),
        9 => canonical_field!(payload, seeded_wire::decode_parent, seeded_wire::encode_parent),
        10 => canonical_field!(payload, seeded_wire::decode_output, seeded_wire::encode_output),
        11 => canonical_field!(payload, seeded_wire::decode_utxo, seeded_wire::encode_utxo),
        12 => canonical_field!(payload, seeded_wire::decode_point, seeded_wire::encode_point),
        _ => unreachable!(),
    }
});
