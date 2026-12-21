//! Compile the release's unmodified module in isolation; its visibility is pub(crate).
//! This observes the production calculation, not state-service ancestry checks.
use anyhow::{anyhow, Result};
use chrono::DateTime;
use serde::Deserialize;
use serde_json::{json, Value};
use zebra_chain::{
    block::Height,
    parameters::{
        testnet::{ConfiguredActivationHeights, Parameters},
        NetworkUpgrade,
    },
    work::difficulty::CompactDifficulty,
};

#[allow(dead_code)]
#[path = "../../../artifacts/modern-zebra/zebra-state/src/service/check/difficulty.rs"]
mod production;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Request {
    nu7_activation: u32,
    pow_limit_bits: u32,
    candidate_height: u32,
    candidate_time: i64,
    history: Vec<Header>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Header {
    time: i64,
    bits: u32,
}

fn decode(bits: u32) -> Result<CompactDifficulty> {
    CompactDifficulty::from_bytes_in_display_order(&bits.to_be_bytes())
        .map_err(|_| anyhow!("invalid compact target"))
}

pub(super) fn observe(input: Value) -> Result<Value> {
    let r: Request = serde_json::from_value(input)?;
    if r.history.is_empty()
        || r.candidate_height == 0
        || r.history.len() > r.candidate_height as usize
        || r.history.len() > production::MAX_POW_ADJUSTMENT_BLOCK_SPAN
    {
        return Ok(json!({"status":"precondition", "stage":"history"}));
    }
    let limit = decode(r.pow_limit_bits)?
        .to_expanded()
        .ok_or_else(|| anyhow!("missing limit"))?;
    let network = Parameters::build()
        .with_slow_start_interval(Height::MIN)
        .with_activation_heights(ConfiguredActivationHeights {
            blossom: Some(1),
            nu7: Some(r.nu7_activation),
            ..Default::default()
        })?
        .with_funding_streams(Vec::new())
        .with_target_difficulty_limit(limit)?
        .to_network()?;
    let time = |t| DateTime::from_timestamp(t, 0).ok_or_else(|| anyhow!("invalid time"));
    let context = r
        .history
        .iter()
        .rev()
        .map(|h| Ok((decode(h.bits)?, time(h.time)?)))
        .collect::<Result<Vec<_>>>()?;
    let height = Height(r.candidate_height);
    let calculation = production::AdjustedDifficulty::new_from_header_time(
        time(r.candidate_time)?,
        Height(r.candidate_height - 1),
        &network,
        context,
    );
    Ok(
        json!({"status":"ok", "window": NetworkUpgrade::averaging_window_for_height(&network, height),
        "bits": u32::from_be_bytes(calculation.expected_difficulty_threshold().bytes_in_display_order())}),
    )
}
