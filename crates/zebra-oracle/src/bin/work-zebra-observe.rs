//! Observe Zebra's compact-target conversion and production work operation.
use std::io::{self, Read};

use anyhow::Result;
use serde::Serialize;
use zebra_chain::work::difficulty::CompactDifficulty;

#[derive(Serialize)]
struct Observation {
    bits: u32,
    target_valid: bool,
    work: Option<String>,
}

fn main() -> Result<()> {
    let mut input = String::new();
    io::stdin().read_to_string(&mut input)?;
    let words: Vec<u32> = serde_json::from_str(&input)?;
    let observations: Vec<_> = words.into_iter().map(|bits| {
        // The transparent serde newtype constructor accepts invalid words too,
        // so both invalid targets and work overflow reach the actual operation.
        let compact: CompactDifficulty = serde_json::from_value(bits.into())
            .expect("a u32 deserializes as CompactDifficulty");
        Observation {
            bits,
            target_valid: compact.to_expanded().is_some(),
            work: compact.to_work().map(|work| work.as_u128().to_string()),
        }
    }).collect();
    println!("{}", serde_json::to_string(&observations)?);
    Ok(())
}
