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
    #[serde(
        default,
        rename = "skipSpendAuth",
        deserialize_with = "present_bool",
        skip_serializing_if = "Option::is_none"
    )]
    skip_spend_auth: Option<bool>,
}

fn present_bool<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Option<bool>, D::Error> {
    bool::deserialize(d).map(Some)
}

fn wire_nat(value: &Value) -> Option<u64> {
    let text = value.as_str()?;
    if (text.starts_with('0') && text.len() != 1) || !text.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    text.parse().ok()
}

fn wire_span(value: &Value) -> Option<(u64, u64)> {
    let [start, end] = value.as_array()?.as_slice() else {
        return None;
    };
    Some((wire_nat(start)?, wire_nat(end)?))
}

// A V7 scope marker, not a reconstruction of the original transaction or
// evidence of activation. The caller owns those checks and the exact echo.
fn residual_scope(scope: &Value, actions: usize) -> Option<()> {
    u32::try_from(wire_nat(scope.get("epoch")?)?).ok()?;
    let txid = scope.get("txid")?.as_str()?;
    if txid.len() != 64
        || !txid.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    {
        return None;
    }
    let [id, variant] = scope.get("key")?.as_array()?.as_slice() else {
        return None;
    };
    if id != "4" || variant != "0" {
        return None;
    }
    let records = scope.get("records")?.as_array()?;
    if records.len() != actions + 1 {
        return None;
    }
    let mut previous_end = 0;
    for record in records {
        let [info, signature] = record.as_array()?.as_slice() else {
            return None;
        };
        let (start, end) = wire_span(info)?;
        let (sig_start, sig_end) = wire_span(signature)?;
        if previous_end > start || start > end || end != sig_start
            || sig_end.checked_sub(sig_start)? != 64
        {
            return None;
        }
        previous_end = sig_end;
    }
    Some(())
}

fn failure(request: Request, error: VerifyError) -> Value {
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
    json!({"request":request, "failure":failure})
}

fn verify(request: Request) -> Result<Value> {
    let skip = match &request {
        Request::Sapling(q) => q.skip_spend_auth,
        Request::Orchard(q) | Request::Ironwood(q) => q.skip_spend_auth,
    };
    if let Some(skip) = skip {
        let result = match &request {
            Request::Ironwood(q) if skip && q.revision == "PostNu6_3"
                && residual_scope(&q.scope, q.bundle.actions.len()).is_some() =>
                protocol::verify_ironwood_residual(&q.bundle),
            _ => Err(VerifyError::Unsupported("skipSpendAuth")),
        };
        return Ok(match result {
            Ok(observed) => json!({"request":request, "residual":{
                "derived":hex::encode(observed.derived), "calls":observed.calls,
            }}),
            Err(error) => failure(request, error),
        });
    }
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
        Err(error) => Ok(failure(request, error)),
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

    fn residual_request(mut request: Value) -> Value {
        let count = request["bundle"]["actions"].as_array().unwrap().len();
        let records = (0..=count).map(|i| {
            let start = i * 67;
            [[start.to_string(), (start + 2).to_string()],
             [(start + 2).to_string(), (start + 66).to_string()]]
        }).collect::<Vec<_>>();
        request["pool"] = json!("ironwood");
        request["skipSpendAuth"] = json!(true);
        request["scope"] = json!({
            "epoch":"1020586197", "txid":"ab".repeat(32), "key":["4","0"], "records":records,
            "source":["0","8000"],
        });
        request
    }

    #[test]
    fn residual_refuses_outside_its_wire_scope_before_verifying() {
        let request = residual_request(action_request());
        let reply = dispatch(&request.to_string()).unwrap();
        assert_eq!(reply, json!({"request":request,"failure":{
            "kind":"invalid","code":"flags","site":"flags","index":null,"detail":""
        }}));

        for (path, replacement) in [
            ("/pool", json!("orchard")),
            ("/revision", json!("Sapling")),
            ("/skipSpendAuth", json!(false)),
            ("/scope", json!({"source":"07000080","start":0,"stop":4})),
            ("/scope/epoch", json!(1020586197)),
            ("/scope/txid", json!("abc")),
            ("/scope/key", json!(["3","0"])),
            ("/scope/records", json!([])),
            ("/scope/records/1/1", json!(["2","66"])),
        ] {
            let mut changed = request.clone();
            *changed.pointer_mut(path).unwrap() = replacement;
            let reply = dispatch(&changed.to_string()).unwrap();
            assert_eq!(reply, json!({"request":changed,"failure":{
                "kind":"unsupported","code":"capability","site":null,"index":null,
                "detail":"skipSpendAuth"
            }}), "{path}");
        }

        let sapling = json!({
            "pool":"sapling", "scope":request["scope"], "revision":"Sapling",
            "bundle":{"balance":0,"anchor":null,"spends":[],"outputs":[],
                "binding":{"message":"00","signature":"00"}},
            "skipSpendAuth":true,
        });
        let reply = dispatch(&sapling.to_string()).unwrap();
        assert_eq!(reply, json!({"request":sapling,"failure":{
            "kind":"unsupported","code":"capability","site":null,"index":null,"detail":"skipSpendAuth"
        }}));

        for mode in ["null", "\"true\"", "1", "true,\"skipSpendAuth\":true"] {
            let wire = request.to_string().replace("\"skipSpendAuth\":true", &format!("\"skipSpendAuth\":{mode}"));
            assert!(dispatch(&wire).is_err(), "{mode}");
        }
    }

    #[cfg(feature = "fixture-factory")]
    #[test]
    fn residual_retains_real_proof_and_binding_but_not_spend_auth() {
        let messages = ["01", "02", "03"].map(|m| m.repeat(32));
        let fixture = protocol_fixture::fixture("ironwood-negative-balance", &messages).unwrap();
        let effect = hex::decode(fixture["effect"].as_str().unwrap()).unwrap();
        let auth = hex::decode(fixture["auth"].as_str().unwrap()).unwrap();
        let count = usize::from(effect[0]);
        assert_eq!(count, 2);
        // The fixture uses two Actions, a CompactSize u16 proof length, and
        // three 1-byte signature records, signed over distinct messages.
        assert_eq!(auth[32], 253);
        let proof_end = 35 + usize::from(u16::from_le_bytes([auth[33], auth[34]]));
        let signed = |i: usize| {
            let start = proof_end + i * 66 + 2;
            json!({"message":messages[i], "signature":hex::encode(&auth[start..start + 64])})
        };
        let actions = effect[1..effect.len() - 1].chunks_exact(820).enumerate().map(|(i, a)| {
            json!({"cv":hex::encode(&a[0..32]), "nf":hex::encode(&a[32..64]),
                "rk":hex::encode(&a[64..96]), "cmx":hex::encode(&a[96..128]),
                "epk":hex::encode(&a[128..160]), "auth":signed(i)})
        }).collect::<Vec<_>>();
        let mut request = residual_request(json!({"revision":"PostNu6_3","bundle":{
            "balance":fixture["balance"], "anchor":hex::encode(&auth[..32]),
            "flags":effect.last().unwrap(), "actions":actions,
            "proof":hex::encode(&auth[35..proof_end]), "binding":signed(count),
        }}));
        request["scope"]["records"] = json!((0..=count).map(|i| {
            let start = proof_end + i * 66 + 1;
            [[start.to_string(), (start + 1).to_string()],
             [(start + 1).to_string(), (start + 65).to_string()]]
        }).collect::<Vec<_>>());
        request.as_object_mut().unwrap().remove("skipSpendAuth");
        let full = dispatch(&request.to_string()).unwrap();
        assert_eq!(protocol::SPEND_AUTH_CHECKS.with(|count| count.get()), 2);
        let calls = full["calls"].as_array().unwrap();
        for (call, role) in calls.iter().zip(["aggregateProof", "actionSignature", "actionSignature", "binding"]) {
            assert_eq!(call["role"], role);
            assert_eq!(call["accepted"], true);
        }
        assert_eq!(calls.len(), 4);
        assert!(full.get("residual").is_none());
        assert_eq!(full["request"], request);

        // A well-formed but incorrect SpendAuth message must still fail on
        // the deterministic path, and supplies no decision on the residual path.
        request["bundle"]["actions"][1]["auth"]["message"] = json!("04".repeat(32));
        let invalid = dispatch(&request.to_string()).unwrap();
        assert_eq!(invalid["calls"][2]["accepted"], false);
        assert_eq!(protocol::SPEND_AUTH_CHECKS.with(|count| count.replace(0)), 4);

        request["skipSpendAuth"] = json!(true);
        let residual = dispatch(&request.to_string()).unwrap();
        assert_eq!(residual, json!({"request":request,"residual":{
            "derived":full["derived"], "calls":[calls[0], calls[3]],
        }}));

        let proof = std::mem::replace(&mut request["bundle"]["proof"], json!("00".repeat(proof_end - 35)));
        let invalid = dispatch(&request.to_string()).unwrap();
        assert_eq!(invalid["residual"]["calls"][0]["accepted"], false);
        assert_eq!(invalid["residual"]["calls"][1]["accepted"], true);

        request["bundle"]["proof"] = proof;
        request["bundle"]["binding"]["message"] = json!("04".repeat(32));
        let invalid = dispatch(&request.to_string()).unwrap();
        assert_eq!(invalid["residual"]["calls"][0]["accepted"], true);
        assert_eq!(invalid["residual"]["calls"][1]["accepted"], false);
        assert_eq!(protocol::SPEND_AUTH_CHECKS.with(|count| count.get()), 0);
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
