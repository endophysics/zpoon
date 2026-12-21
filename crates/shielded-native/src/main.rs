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
        _ => return Err("unsupported revision".into()),
    };
    match result {
        Ok((derived, calls)) => {
            Ok(json!({"request":request, "derived":hex::encode(derived), "calls":calls}))
        }
        Err(error) if error.starts_with("operational:") => Err(error),
        Err(error) => Ok(json!({"request":request, "rejected":error})),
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
            | "ironwood-negative-balance" => protocol_fixture::fixture(&q.fixture, &q.messages),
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
