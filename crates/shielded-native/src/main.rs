//! V7 primitive exchange. There is deliberately no transaction or epoch coercion.
//! Each reply is scoped to the complete, typed request that reached verification.
mod protocol;
mod recovery;
mod sapling;
mod strict_json;
mod types;

#[cfg(feature = "fixture-factory")]
mod protocol_fixture;
#[cfg(feature = "fixture-factory")]
mod sapling_fixture;

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::io::{self, BufRead, Write};
use types::*;

#[derive(Deserialize, Serialize)]
#[serde(tag = "pool", rename_all = "lowercase")]
enum Request {
    Sapling(Input<Sapling>),
    Orchard(Input<Protocol>),
    Ironwood(Input<Protocol>),
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Input<T> {
    #[serde(deserialize_with = "strict_json::deserialize")]
    scope: Value,
    revision: String,
    bundle: T,
}

fn verify(request: Request) -> Result<Value> {
    let result = match &request {
        Request::Sapling(q) if q.revision == "Sapling" => sapling::verify(&q.bundle),
        Request::Orchard(q) if q.revision == "PostNu6_3" => protocol::verify(&q.bundle, false),
        Request::Ironwood(q) if q.revision == "PostNu6_3" => protocol::verify(&q.bundle, true),
        _ => Err(VerifyError::Unsupported("revision")),
    };
    match result {
        Ok((derived, calls)) => {
            Ok(json!({"request":request, "derived":hex::encode(derived), "calls":calls}))
        }
        Err(error) => {
            let failure = match error {
                VerifyError::Invalid { code, site, index } =>
                    json!({"kind":"invalid","code":code,"site":site,"index":index,"detail":""}),
                VerifyError::Unsupported(detail) =>
                    json!({"kind":"unsupported","code":"capability","site":null,"index":null,"detail":detail}),
                VerifyError::Operational(detail) =>
                    json!({"kind":"operational","code":"unavailable","site":null,"index":null,"detail":detail}),
                VerifyError::Provider(detail) =>
                    json!({"kind":"provider","code":"malformed","site":null,"index":null,"detail":detail}),
            };
            Ok(json!({"request":request, "failure":failure}))
        }
    }
}

#[cfg(feature = "fixture-factory")]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Fixture {
    fixture: String,
    messages: Vec<String>,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum DispatchRequest {
    Recovery(recovery::Request),
    Verification(Request),
}

fn dispatch(line: &str) -> Result<Value> {
    #[cfg(feature = "fixture-factory")]
    if let Ok(q) = serde_json::from_str::<Fixture>(line) {
        return match q.fixture.as_str() {
            "sapling" | "output" | "sapling-positive-balance" => {
                sapling_fixture::fixture(&q.fixture, &q.messages)
            }
            "orchard"
            | "ironwood"
            | "coinbase"
            | "recoverable-coinbase"
            | "nu8-v6-valid"
            | "nu8-v6-invalid-note"
            | "orchard-positive-balance"
            | "orchard-negative-balance"
            | "ironwood-positive-balance"
            | "ironwood-negative-balance"
            | "nu8-ironwood-transfer" => protocol_fixture::fixture(&q.fixture, &q.messages),
            _ => Err("unrecognized fixture".into()),
        };
    }
    match serde_json::from_str(line).map_err(|e| e.to_string())? {
        DispatchRequest::Recovery(request) => recovery::recover(request),
        DispatchRequest::Verification(request) => verify(request),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn action_request() -> Value {
        json!({"pool":"orchard","scope":{"job":7},"revision":"PostNu6_3",
            "bundle":{"balance":0,"anchor":"00".repeat(32),"flags":255,
                "actions":[{"cv":"00".repeat(32),"nf":"00".repeat(32),
                    "rk":"00".repeat(32),"cmx":"00".repeat(32),"epk":"00".repeat(32),
                    "auth":{"message":"00".repeat(32),"signature":"00".repeat(64)}}],
                "proof":"","binding":{"message":"00".repeat(32),"signature":"00".repeat(64)}}})
    }

    #[test]
    fn refusal_categories_are_closed_and_bound_to_the_request() {
        let request = action_request();
        let reply = dispatch(&request.to_string()).unwrap();
        assert_eq!(reply["request"], request);
        assert_eq!(reply["failure"], json!({"kind":"invalid","code":"flags",
            "site":"flags","index":null,"detail":""}));

        let mut unsupported = request.clone();
        unsupported["revision"] = json!("unknown");
        let reply = dispatch(&unsupported.to_string()).unwrap();
        assert_eq!(reply["request"], unsupported);
        assert_eq!(reply["failure"]["kind"], "unsupported");
        assert_eq!(reply["failure"]["code"], "capability");

        let mut malformed = request.clone();
        malformed["bundle"]["actions"] = json!([]);
        let reply = dispatch(&malformed.to_string()).unwrap();
        assert_eq!(reply["failure"]["kind"], "provider");
        assert_eq!(reply["failure"]["code"], "malformed");

        let mut bad_anchor = request;
        bad_anchor["bundle"]["flags"] = json!(0);
        bad_anchor["bundle"]["anchor"] = json!("ff".repeat(32));
        let reply = dispatch(&bad_anchor.to_string()).unwrap();
        assert_eq!(reply["failure"]["kind"], "invalid");
        assert_eq!(reply["failure"]["code"], "field-encoding");
        assert_eq!(reply["failure"]["site"], "anchor");
        assert!(reply["failure"]["index"].is_null());

        let mut bad_point = action_request();
        bad_point["bundle"]["flags"] = json!(0);
        bad_point["bundle"]["actions"][0]["cv"] = json!("ff".repeat(32));
        let reply = dispatch(&bad_point.to_string()).unwrap();
        assert_eq!(reply["failure"]["code"], "point-encoding");
        assert_eq!(reply["failure"]["site"], "actions.cv");
        assert_eq!(reply["failure"]["index"], 0);
    }

    #[test]
    fn duplicate_fields_are_rejected_before_dispatch() {
        let recovery = r#"{"recovery":"ironwood-v3","rawSha256":"0000000000000000000000000000000000000000000000000000000000000000","branchId":1,"actions":[]}"#;
        assert!(serde_json::from_str::<DispatchRequest>(recovery).is_ok());
        let duplicate = recovery.replace("\"branchId\":1", "\"branchId\":1,\"branchId\":2");
        assert!(dispatch(&duplicate).is_err());
        let duplicate_tag = recovery.replace(
            "\"recovery\":\"ironwood-v3\"",
            "\"recovery\":\"ironwood-v3\",\"recovery\":\"ironwood-v3\"",
        );
        assert!(dispatch(&duplicate_tag).is_err());

        let verification = r#"{"pool":"sapling","scope":{},"revision":"Sapling","bundle":{"balance":0,"anchor":null,"spends":[],"outputs":[],"binding":{"message":"00","signature":"00"}}}"#;
        assert!(serde_json::from_str::<DispatchRequest>(verification).is_ok());
        let duplicate = verification.replace("\"balance\":0", "\"balance\":0,\"balance\":1");
        assert!(dispatch(&duplicate).is_err());
        let duplicate_tag = verification.replace(
            "\"pool\":\"sapling\"",
            "\"pool\":\"sapling\",\"pool\":\"sapling\"",
        );
        assert!(dispatch(&duplicate_tag).is_err());
        let duplicate_scope =
            verification.replace("\"scope\":{}", "\"scope\":{\"nested\":[{\"x\":1,\"x\":2}]}");
        assert!(dispatch(&duplicate_scope).is_err());
    }
}

fn main() -> io::Result<()> {
    let mut input = io::stdin().lock();
    let mut output = io::BufWriter::new(io::stdout().lock());
    let mut line = String::new();
    loop {
        line.clear();
        if input.read_line(&mut line)? == 0 {
            return Ok(());
        }
        let response = dispatch(&line).unwrap_or_else(|e| json!({"error": e}));
        serde_json::to_writer(&mut output, &response)?;
        writeln!(output)?;
        output.flush()?;
    }
}
