use std::{collections::BTreeSet, path::PathBuf};

use crate::{
    codec_fixtures, core_cases, decode_block, decode_request, decode_response, encode_block,
    encode_request, encode_response, exhaustive_cases, generated_cases, is_null_prevout,
    load_golden, sentinel_cases, specification, BlockView, Limits, Prevout, ProtocolError,
    RequestRecord, RuleResult, TransactionView, CODEC_FIXTURE_COUNT, DEFAULT_CORE_CASE_COUNT,
    DEFAULT_GENERATED_CASE_COUNT, DEFAULT_GENERATED_PER_SEED, EXHAUSTIVE_CASE_COUNT,
    EXTENDED_GENERATED_CASE_COUNT, GENERATOR_SEEDS, HEADER_BYTES, MAX_CASES, MAX_FILE_BYTES,
    OPERATION_COINBASE_LAYOUT, OPERATION_ECHO, SENTINEL_CASE_COUNT,
};

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn null_prevout() -> Prevout {
    Prevout {
        hash_bytes: [0; 32],
        output_index: u32::MAX,
    }
}

fn non_null_prevout() -> Prevout {
    Prevout {
        hash_bytes: [1; 32],
        output_index: u32::MAX,
    }
}

fn result_counts(cases: impl IntoIterator<Item = RuleResult>) -> [usize; 4] {
    let mut counts = [0; 4];
    for result in cases {
        counts[usize::try_from(result.as_u32()).expect("rule code fits usize")] += 1;
    }
    counts
}

#[test]
fn literal_golden_cases_follow_the_declarative_contract() {
    let cases = load_golden(&workspace_root()).expect("checked-in golden fixture loads");
    assert_eq!(cases.len(), 18);
    assert_eq!(
        result_counts(cases.iter().map(|case| case.expected)),
        [5, 1, 8, 4]
    );
    assert!(cases
        .iter()
        .all(|case| specification(&case.block) == case.expected));
}

#[test]
fn exhaustive_shape_domain_has_the_required_independent_totals() {
    let cases = exhaustive_cases();
    assert_eq!(cases.len(), EXHAUSTIVE_CASE_COUNT);
    assert_eq!(
        result_counts(cases.iter().map(|case| case.expected)),
        [21, 1, 3_374, 220]
    );
    assert!(cases
        .iter()
        .all(|case| specification(&case.block) == case.expected));
}

#[test]
fn sentinel_boundaries_change_only_the_exact_null_classification() {
    let cases = sentinel_cases();
    assert_eq!(cases.len(), SENTINEL_CASE_COUNT);

    for pair in cases.chunks_exact(2) {
        let first = &pair[0];
        let later = &pair[1];
        let value = &first.block.transactions[0].transparent_inputs[0];
        assert_eq!(specification(&first.block), first.expected);
        assert_eq!(specification(&later.block), later.expected);
        if is_null_prevout(value) {
            assert_eq!(first.expected, RuleResult::Pass);
            assert_eq!(later.expected, RuleResult::LaterNullPrevout);
        } else {
            assert_eq!(first.expected, RuleResult::FirstNotCoinbase);
            assert_eq!(later.expected, RuleResult::Pass);
        }
    }
}

#[test]
fn default_generated_cases_are_seeded_balanced_and_semantically_consistent() {
    let cases = generated_cases(DEFAULT_GENERATED_PER_SEED);
    assert_eq!(cases.len(), DEFAULT_GENERATED_CASE_COUNT);
    assert_eq!(
        result_counts(cases.iter().map(|case| case.expected)),
        [1_024, 1_024, 1_024, 1_024]
    );

    for (seed, cases_for_seed) in GENERATOR_SEEDS.iter().zip(cases.chunks_exact(512)) {
        assert!(cases_for_seed.iter().all(|case| case.seed == Some(*seed)));
        assert_eq!(
            result_counts(cases_for_seed.iter().map(|case| case.expected)),
            [128, 128, 128, 128]
        );
        assert!(cases_for_seed
            .iter()
            .all(|case| specification(&case.block) == case.expected));
    }
}

#[test]
fn default_and_extended_core_corpora_have_required_counts_and_unique_ids() {
    let root = workspace_root();
    let default_cases = core_cases(&root, false).expect("default core corpus loads");
    assert_eq!(default_cases.len(), DEFAULT_CORE_CASE_COUNT);
    assert_eq!(
        default_cases
            .iter()
            .map(|case| case.id)
            .collect::<BTreeSet<_>>()
            .len(),
        DEFAULT_CORE_CASE_COUNT
    );

    let extended_cases = core_cases(&root, true).expect("extended core corpus loads");
    assert_eq!(
        extended_cases.len(),
        18 + EXHAUSTIVE_CASE_COUNT + SENTINEL_CASE_COUNT + EXTENDED_GENERATED_CASE_COUNT
    );
    assert_eq!(
        extended_cases
            .iter()
            .map(|case| case.id)
            .collect::<BTreeSet<_>>()
            .len(),
        extended_cases.len()
    );
    assert_eq!(
        result_counts(
            extended_cases
                .iter()
                .filter(|case| case.suite == "generated-balanced")
                .map(|case| case.expected),
        ),
        [25_000, 25_000, 25_000, 25_000]
    );
    assert_eq!(
        extended_cases
            .iter()
            .filter(|case| case.suite == "generated-balanced")
            .count(),
        EXTENDED_GENERATED_CASE_COUNT
    );
}

#[test]
fn reviewed_codec_bytes_match_the_manual_request_and_response_examples() {
    let fixtures = codec_fixtures(&workspace_root()).expect("checked-in codec fixture loads");
    assert_eq!(fixtures.len(), CODEC_FIXTURE_COUNT);

    for fixture in fixtures {
        let request = decode_request(&fixture.request, &Limits::default())
            .expect("reviewed request bytes decode");
        assert_eq!(
            encode_request(request.operation, &request.records, &Limits::default())
                .expect("reviewed request can be re-encoded"),
            fixture.request,
            "{} request",
            fixture.name
        );
        let response = decode_response(&fixture.response, &request, &Limits::default())
            .expect("reviewed response bytes decode");
        assert_eq!(
            encode_response(&request, &response.records, &Limits::default())
                .expect("reviewed response can be re-encoded"),
            fixture.response,
            "{} response",
            fixture.name
        );
    }
}

#[test]
fn worker_digest_is_opaque_but_responses_must_echo_it_exactly() {
    let fixture = codec_fixtures(&workspace_root())
        .expect("codec fixtures")
        .remove(0);
    let mut wire = fixture.request;
    wire[12] ^= 1;
    let request = decode_request(&wire, &Limits::default())
        .expect("workers carry the supplied digest without recomputing SHA-256");
    let mut response = fixture.response;
    assert!(matches!(
        decode_response(&response, &request, &Limits::default()),
        Err(ProtocolError::ResponseMismatch { field: "digest" })
    ));
    response[12] ^= 1;
    decode_response(&response, &request, &Limits::default())
        .expect("the exact supplied correlation digest is accepted");
}

#[test]
fn request_ids_are_unique_without_reordering_or_monotonicity_requirements() {
    let records = [
        RequestRecord {
            id: u32::MAX,
            payload: vec![0xff],
        },
        RequestRecord {
            id: 0,
            payload: vec![0x80],
        },
        RequestRecord {
            id: 17,
            payload: Vec::new(),
        },
    ];
    let wire = encode_request(OPERATION_ECHO, &records, &Limits::default())
        .expect("distinct IDs may appear in any order");
    let request = decode_request(&wire, &Limits::default()).expect("unordered distinct IDs decode");
    assert_eq!(request.records, records);
    let mut duplicated = wire;
    duplicated[66..70].copy_from_slice(&u32::MAX.to_le_bytes());
    assert!(
        matches!(
            decode_request(&duplicated, &Limits::default()),
            Err(ProtocolError::DuplicateRecordId(u32::MAX))
        ),
        "non-adjacent duplicate IDs must still be rejected as duplicates"
    );
}

#[test]
fn block_codec_preserves_hash_bytes_indices_and_transaction_boundaries() {
    let block = BlockView {
        transactions: vec![
            TransactionView {
                transparent_inputs: vec![null_prevout()],
            },
            TransactionView {
                transparent_inputs: vec![Prevout {
                    hash_bytes: [0xA5; 32],
                    output_index: 0x0102_0304,
                }],
            },
            TransactionView {
                transparent_inputs: Vec::new(),
            },
        ],
    };
    let encoded = encode_block(&block, &Limits::default()).expect("block encodes");
    assert_eq!(&encoded[..8], &[3, 0, 0, 0, 1, 0, 0, 0]);
    assert_eq!(&encoded[8..40], &[0; 32]);
    assert_eq!(&encoded[40..44], &u32::MAX.to_le_bytes());
    assert_eq!(&encoded[44..48], &[1, 0, 0, 0]);
    assert_eq!(&encoded[48..80], &[0xA5; 32]);
    assert_eq!(&encoded[80..84], &[4, 3, 2, 1]);
    assert_eq!(&encoded[84..88], &[0, 0, 0, 0]);
    assert_eq!(decode_block(&encoded, &Limits::default()), Ok(block));
}

#[test]
fn echo_response_space_is_checked_at_the_exact_boundary() {
    let limits = Limits::default();
    let payload_bytes = MAX_FILE_BYTES - HEADER_BYTES - 8 - 4;
    let records = [RequestRecord {
        id: 1,
        payload: vec![0xA5; payload_bytes],
    }];
    let encoded = encode_request(OPERATION_ECHO, &records, &limits)
        .expect("echo request whose response exactly fits encodes");
    assert_eq!(encoded.len() + 4, MAX_FILE_BYTES);

    let oversized = [RequestRecord {
        id: 1,
        payload: vec![0xA5; payload_bytes + 1],
    }];
    assert!(matches!(
        encode_request(OPERATION_ECHO, &oversized, &limits),
        Err(ProtocolError::FileTooLarge { .. })
    ));
}

#[test]
fn aggregate_input_limit_is_enforced_across_request_records() {
    let transaction = TransactionView {
        transparent_inputs: vec![non_null_prevout(); 1_024],
    };
    let block = BlockView {
        transactions: vec![transaction; 10],
    };
    let payload = encode_block(&block, &Limits::default()).expect("individually bounded block");
    let records = [
        RequestRecord {
            id: 1,
            payload: payload.clone(),
        },
        RequestRecord { id: 2, payload },
    ];
    assert!(matches!(
        encode_request(OPERATION_COINBASE_LAYOUT, &records, &Limits::default()),
        Err(ProtocolError::LimitExceeded { .. })
    ));
}

#[test]
fn malformed_envelopes_and_responses_are_rejected_without_reinterpretation() {
    let fixtures = codec_fixtures(&workspace_root()).expect("codec fixture loads");
    let echo = fixtures
        .iter()
        .find(|fixture| fixture.name == "echo-two-opaque-records")
        .expect("echo fixture");
    let semantic = fixtures
        .iter()
        .find(|fixture| fixture.name == "coinbase-null-prevout")
        .expect("semantic fixture");
    let request = decode_request(&echo.request, &Limits::default()).expect("echo request");

    let mut unknown_version = echo.request.clone();
    unknown_version[4] = 2;
    assert!(matches!(
        decode_request(&unknown_version, &Limits::default()),
        Err(ProtocolError::UnsupportedVersion(2))
    ));

    let mut unknown_operation = echo.request.clone();
    unknown_operation[8] = 2;
    assert!(matches!(
        decode_request(&unknown_operation, &Limits::default()),
        Err(ProtocolError::UnsupportedOperation(2))
    ));

    assert!(matches!(
        decode_request(&echo.request[..47], &Limits::default()),
        Err(ProtocolError::Truncated { .. })
    ));

    let mut oversized_count = echo.request.clone();
    oversized_count[44..48].copy_from_slice(&257u32.to_le_bytes());
    assert!(matches!(
        decode_request(&oversized_count, &Limits::default()),
        Err(ProtocolError::InvalidCount { .. })
    ));

    let mut duplicate_id = echo.request.clone();
    duplicate_id[60..64].copy_from_slice(&7u32.to_le_bytes());
    assert!(matches!(
        decode_request(&duplicate_id, &Limits::default()),
        Err(ProtocolError::DuplicateRecordId(7))
    ));

    let mut trailing = echo.request.clone();
    trailing.push(0);
    assert!(matches!(
        decode_request(&trailing, &Limits::default()),
        Err(ProtocolError::TrailingBytes)
    ));

    let mut wrong_digest = echo.response.clone();
    wrong_digest[12] ^= 1;
    assert!(matches!(
        decode_response(&wrong_digest, &request, &Limits::default()),
        Err(ProtocolError::ResponseMismatch { field: "digest" })
    ));

    let mut missing_response = echo.response.clone();
    missing_response[44..48].copy_from_slice(&1u32.to_le_bytes());
    assert!(matches!(
        decode_response(&missing_response, &request, &Limits::default()),
        Err(ProtocolError::ResponseMismatch {
            field: "record count"
        })
    ));

    let mut wrong_id = echo.response.clone();
    wrong_id[48..52].copy_from_slice(&8u32.to_le_bytes());
    assert!(matches!(
        decode_response(&wrong_id, &request, &Limits::default()),
        Err(ProtocolError::ResponseMismatch { field: "record ID" })
    ));

    let mut invalid_echo_code = echo.response.clone();
    invalid_echo_code[52..56].copy_from_slice(&1u32.to_le_bytes());
    assert!(matches!(
        decode_response(&invalid_echo_code, &request, &Limits::default()),
        Err(ProtocolError::InvalidRecord { .. })
    ));

    let semantic_request =
        decode_request(&semantic.request, &Limits::default()).expect("semantic request");

    let mut invalid_semantic_code = semantic.response.clone();
    invalid_semantic_code[52..56].copy_from_slice(&4u32.to_le_bytes());
    assert!(matches!(
        decode_response(
            &invalid_semantic_code,
            &semantic_request,
            &Limits::default()
        ),
        Err(ProtocolError::InvalidResultCode(4))
    ));
    let mut semantic_output = semantic.response.clone();
    semantic_output[56..60].copy_from_slice(&1u32.to_le_bytes());
    semantic_output.push(0);
    assert!(matches!(
        decode_response(&semantic_output, &semantic_request, &Limits::default()),
        Err(ProtocolError::InvalidRecord { .. })
    ));
}

#[test]
fn tightened_limits_are_allowed_but_hard_caps_cannot_be_relaxed() {
    let too_large = Limits {
        max_cases: MAX_CASES + 1,
        ..Limits::default()
    };
    assert!(matches!(
        encode_request(
            OPERATION_ECHO,
            &[RequestRecord {
                id: 1,
                payload: Vec::new(),
            }],
            &too_large,
        ),
        Err(ProtocolError::InvalidLimit {
            field: "max_cases",
            ..
        })
    ));

    let tight = Limits {
        max_transactions: 1,
        max_inputs: 1,
        max_total_inputs: 1,
        ..Limits::default()
    };
    let valid = BlockView {
        transactions: vec![TransactionView {
            transparent_inputs: vec![null_prevout()],
        }],
    };
    let payload = encode_block(&valid, &tight).expect("tight valid block encodes");
    assert!(decode_block(&payload, &tight).is_ok());
}
