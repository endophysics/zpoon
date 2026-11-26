#![no_main]

use libfuzzer_sys::fuzz_target;
use std::sync::LazyLock;
use validation_core::{decode_request, encode_request, Limits};

static LIMITS: LazyLock<Limits> = LazyLock::new(Limits::default);

fuzz_target!(|data: &[u8]| {
    let Ok(request) = decode_request(data, &LIMITS) else {
        return;
    };

    let mut canonical = encode_request(request.operation, &request.records, &LIMITS)
        .expect("a decoded request satisfies the request encoder's invariants");
    // A producer computes SHA-256; workers preserve the supplied opaque bytes.
    canonical[12..44].copy_from_slice(&request.digest);
    assert_eq!(
        canonical, data,
        "request codec changed supplied framing or digest"
    );

    let decoded_again = decode_request(&canonical, &LIMITS)
        .expect("the request encoder emitted bytes rejected by the request decoder");
    assert_eq!(
        decoded_again, request,
        "request codec round trip changed a request"
    );
});
