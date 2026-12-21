use sha2::{Digest, Sha256};
use validation_core::historical::HistoricalProfile;

#[test]
fn configured_economics_profiles_validate_with_exact_identities() {
    for (bytes, expected) in [
        (include_bytes!("../../../fixtures/nu8-economics/configured-regtest-nu8-expiry-activation.json").as_slice(),
         "f8776b16c65fa375360f9b10f1e080839b17ac839149baec6325f02415fdb242"),
        (include_bytes!("../../../fixtures/nu8-economics/configured-regtest-nu8-small-subsidy.json").as_slice(),
         "a2d46b3c4a4edfe38eb757d3a3d1d6b23e199dca3e043f9ae9441476e36a16ab"),
        (include_bytes!("../../../fixtures/nu8-economics/configured-regtest-nu8-history.json").as_slice(),
         "f141fbf0cd34475fb7a7a960f18d3964a564ea55f36f885d06a8d8f800e93bc7"),
    ] {
        assert_eq!(hex::encode(Sha256::digest(bytes)), expected);
        let profile: HistoricalProfile = serde_json::from_slice(bytes).unwrap();
        profile.validate().unwrap_or_else(|e| panic!("{}: {e:#}", profile.profile_id));
    }
}
