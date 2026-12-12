use serde::{Deserialize, Serialize};
use std::io::{self, Read};
use zebra_chain::transparent;
use zebra_script::Sigops;

#[derive(Deserialize)]
struct Case {
    id: String,
    script: String,
    lock: String,
}
#[derive(Serialize)]
struct Observation {
    id: String,
    legacy: Option<u32>,
    legacy_error: Option<String>,
    p2sh: u32,
}

struct OneScript(Vec<u8>);
impl Sigops for OneScript {
    fn scripts(&self) -> Vec<Vec<u8>> {
        vec![self.0.clone()]
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut input = String::new();
    io::stdin().read_to_string(&mut input)?;
    let cases: Vec<Case> = serde_json::from_str(&input)?;
    let mut rows = Vec::with_capacity(cases.len());
    for case in cases {
        let script = hex::decode(&case.script)?;
        let lock = hex::decode(&case.lock)?;
        let legacy = OneScript(script.clone()).sigops();
        let input = transparent::Input::PrevOut {
            outpoint: transparent::OutPoint {
                hash: zebra_chain::transaction::Hash([0; 32]),
                index: 0,
            },
            unlock_script: transparent::Script::new(&script),
            sequence: u32::MAX,
        };
        let output = transparent::Output {
            value: zebra_chain::amount::Amount::try_from(0)?,
            lock_script: transparent::Script::new(&lock),
        };
        rows.push(Observation {
            id: case.id,
            legacy: legacy.as_ref().ok().copied(),
            legacy_error: legacy.err().map(|e| format!("{e:?}")),
            p2sh: zebra_script::p2sh_input_sigop_count(&input, &output),
        });
    }
    println!("{}", serde_json::to_string(&rows)?);
    Ok(())
}
