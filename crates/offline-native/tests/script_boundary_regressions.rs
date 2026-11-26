use offline_native::primitives::classify_script_verifier_error;
use validation_core::offline::types::OfflinePrimitiveErrorCode;

#[test]
fn genuine_script_invalid_is_a_typed_consensus_primitive_error() {
    assert_eq!(
        classify_script_verifier_error(&zebra_script::Error::ScriptInvalid),
        OfflinePrimitiveErrorCode::Script,
    );
}

#[test]
fn typed_ffi_script_failure_is_a_typed_consensus_primitive_error() {
    assert_eq!(
        classify_script_verifier_error(&zebra_script::Error::Unknown(
            libzcash_script::Error::Script(zcash_script::script::Error::CleanStack),
        )),
        OfflinePrimitiveErrorCode::Script,
    );
}

#[test]
fn unknown_ffi_failure_is_a_typed_backend_error() {
    assert_eq!(
        classify_script_verifier_error(&zebra_script::Error::Unknown(
            libzcash_script::Error::CaughtException,
        )),
        OfflinePrimitiveErrorCode::Backend,
    );
}
