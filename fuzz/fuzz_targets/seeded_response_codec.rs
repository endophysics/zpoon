#![no_main]

use libfuzzer_sys::fuzz_target;
use std::sync::LazyLock;
use validation_core::{context_wire, seeded_wire};

static REQUESTS: LazyLock<[Vec<u8>; 8]> = LazyLock::new(|| {
    std::array::from_fn(|index| {
        seeded_wire::request(&seeded_wire::BASE_PROFILE_DIGEST, index as u32 + 1, &[])
            .expect("fixed seeded association request fits its envelope")
    })
});

macro_rules! canonical_field {
    ($bytes:expr, $decode:path, $encode:path) => {
        if let Ok(value) = $decode($bytes) {
            let encoded = $encode(&value).expect("decoded seeded output must re-encode within its cap");
            assert_eq!(
                encoded, $bytes,
                "seeded output decoder accepted noncanonical bytes"
            );
        }
    };
}

fuzz_target!(|data: &[u8]| {
    let Some((&selector, bytes)) = data.split_first() else {
        return;
    };
    let operation = u32::from(selector % 8) + 1;
    let request = context_wire::decode(&REQUESTS[operation as usize - 1], seeded_wire::REQUEST_MAGIC)
        .expect("fixed seeded association request is decodable");
    let Ok(frame) = seeded_wire::validate_response(bytes, &request) else {
        return;
    };
    let encoded = context_wire::encode(seeded_wire::RESPONSE_MAGIC, &frame.digest, &frame.records)
        .expect("accepted seeded response must fit its envelope");
    assert_eq!(
        encoded, bytes,
        "seeded response changed association, order or error bytes"
    );
    for record in frame.records {
        if record.tag != 0 {
            let code =
                u32::from_le_bytes(record.payload.try_into().expect("validated error width"));
            assert_eq!(
                seeded_wire::KernelError::try_from(code)
                    .expect("validated error code")
                    .outcome(),
                record.tag,
                "seeded error classification changed"
            );
            continue;
        }
        match operation {
            seeded_wire::PREPARE => canonical_field!(record.payload, seeded_wire::decode_plan, seeded_wire::encode_plan),
            seeded_wire::FINALIZE => {
                canonical_field!(record.payload, seeded_wire::decode_transition, seeded_wire::encode_transition)
            }
            seeded_wire::COMMIT => canonical_field!(record.payload, seeded_wire::decode_commit, seeded_wire::encode_commit),
            seeded_wire::UNDO => canonical_field!(record.payload, seeded_wire::decode_undo, seeded_wire::encode_undo),
            seeded_wire::APPLY_JOURNAL | seeded_wire::REVERSE_JOURNAL => {
                canonical_field!(record.payload, seeded_wire::decode_entries, seeded_wire::encode_entries)
            }
            // These scalar operations have no structured decoder. Their exact
            // success meaning is exercised by the independent native campaign.
            seeded_wire::COINBASE_SPEND | seeded_wire::SUBSIDY => {}
            _ => unreachable!(),
        }
    }
});
