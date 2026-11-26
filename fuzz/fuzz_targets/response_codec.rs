#![no_main]

use libfuzzer_sys::fuzz_target;
use std::sync::LazyLock;
use validation_core::{
    decode_request, decode_response, encode_request, encode_response, Limits, Request,
    RequestRecord, OPERATION_COINBASE_LAYOUT, OPERATION_ECHO,
};

static LIMITS: LazyLock<Limits> = LazyLock::new(Limits::default);
static ECHO_REQUEST: LazyLock<Request> = LazyLock::new(|| {
    let wire = encode_request(
        OPERATION_ECHO,
        &[RequestRecord {
            id: 7,
            payload: vec![0x00, 0x7f, 0x80, 0xff],
        }],
        &LIMITS,
    )
    .expect("fixed echo request is within protocol limits");
    decode_request(&wire, &LIMITS).expect("fixed echo request is decodable")
});
static RULE_REQUEST: LazyLock<Request> = LazyLock::new(|| {
    let wire = encode_request(
        OPERATION_COINBASE_LAYOUT,
        &[RequestRecord {
            id: 11,
            payload: vec![0, 0, 0, 0],
        }],
        &LIMITS,
    )
    .expect("fixed rule request is within protocol limits");
    decode_request(&wire, &LIMITS).expect("fixed rule request is decodable")
});

fn expected_request(selector: u8) -> &'static Request {
    if selector & 1 == 0 {
        &ECHO_REQUEST
    } else {
        &RULE_REQUEST
    }
}

fuzz_target!(|data: &[u8]| {
    let (selector, response) = data
        .split_first()
        .map_or((0, data), |(first, rest)| (*first, rest));
    let request = expected_request(selector);
    let Ok(decoded) = decode_response(response, request, &LIMITS) else {
        return;
    };

    let canonical = encode_response(request, &decoded.records, &LIMITS)
        .expect("a decoded response satisfies the response encoder's invariants");
    assert_eq!(
        canonical, response,
        "accepted response has a non-canonical encoding"
    );

    let decoded_again = decode_response(&canonical, request, &LIMITS)
        .expect("the response encoder emitted bytes rejected by the response decoder");
    assert_eq!(
        decoded_again, decoded,
        "response codec round trip changed a response"
    );
});
