use serde::{Deserialize, Serialize};

use crate::ProtocolError;

pub const NULL_PREVOUT_HASH: [u8; 32] = [0; 32];
pub const NULL_PREVOUT_INDEX: u32 = u32::MAX;

pub const MAX_FILE_BYTES: usize = 1_048_576;
pub const MAX_CASES: usize = 256;
pub const MAX_TRANSACTIONS: usize = 1_024;
pub const MAX_INPUTS: usize = 1_024;
pub const MAX_TOTAL_INPUTS: usize = 16_384;

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Prevout {
    pub hash_bytes: [u8; 32],
    pub output_index: u32,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct TransactionView {
    pub transparent_inputs: Vec<Prevout>,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct BlockView {
    pub transactions: Vec<TransactionView>,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[repr(u32)]
pub enum RuleResult {
    Pass = 0,
    NoTransactions = 1,
    FirstNotCoinbase = 2,
    LaterNullPrevout = 3,
}

impl RuleResult {
    pub const fn as_u32(self) -> u32 {
        match self {
            Self::Pass => 0,
            Self::NoTransactions => 1,
            Self::FirstNotCoinbase => 2,
            Self::LaterNullPrevout => 3,
        }
    }
}

impl TryFrom<u32> for RuleResult {
    type Error = ProtocolError;

    fn try_from(value: u32) -> Result<Self, Self::Error> {
        match value {
            0 => Ok(Self::Pass),
            1 => Ok(Self::NoTransactions),
            2 => Ok(Self::FirstNotCoinbase),
            3 => Ok(Self::LaterNullPrevout),
            _ => Err(ProtocolError::InvalidResultCode(value)),
        }
    }
}

pub fn is_null_prevout(prevout: &Prevout) -> bool {
    prevout.hash_bytes == NULL_PREVOUT_HASH && prevout.output_index == NULL_PREVOUT_INDEX
}

/// Declarative M0 contract: a block must have exactly one null input first and
/// no null previous outpoint in subsequent transactions.
pub fn specification(block: &BlockView) -> RuleResult {
    let Some((first, later)) = block.transactions.split_first() else {
        return RuleResult::NoTransactions;
    };

    if first.transparent_inputs.len() != 1 || !is_null_prevout(&first.transparent_inputs[0]) {
        return RuleResult::FirstNotCoinbase;
    }

    if later
        .iter()
        .flat_map(|transaction| transaction.transparent_inputs.iter())
        .any(is_null_prevout)
    {
        RuleResult::LaterNullPrevout
    } else {
        RuleResult::Pass
    }
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Case {
    pub id: u32,
    pub suite: String,
    pub block: BlockView,
    pub expected: RuleResult,
    pub seed: Option<u64>,
    pub case_index: Option<u32>,
}

pub const GENERATOR_VERSION: &str = "coinbase-layout-v1-generator-1";
pub const GENERATOR_SEEDS: [u64; 8] = [
    0x42F0_E1EB_A9EA_3693,
    0xC3A5_C85C_97CB_3127,
    0xB492_B66F_BE98_F273,
    0x9AE1_6A3B_2F90_404F,
    0xD6E8_FEB8_6659_FD93,
    0xA5A3_564B_1F5D_87A9,
    0x8CB9_2BA7_2F3D_8DD7,
    0x6A09_E667_F3BC_C909,
];

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Limits {
    pub max_file_bytes: usize,
    pub max_cases: usize,
    pub max_transactions: usize,
    pub max_inputs: usize,
    pub max_total_inputs: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            max_file_bytes: MAX_FILE_BYTES,
            max_cases: MAX_CASES,
            max_transactions: MAX_TRANSACTIONS,
            max_inputs: MAX_INPUTS,
            max_total_inputs: MAX_TOTAL_INPUTS,
        }
    }
}

impl Limits {
    pub fn validate(&self) -> Result<(), ProtocolError> {
        validate_limit("max_file_bytes", self.max_file_bytes, MAX_FILE_BYTES)?;
        validate_limit("max_cases", self.max_cases, MAX_CASES)?;
        validate_limit("max_transactions", self.max_transactions, MAX_TRANSACTIONS)?;
        validate_limit("max_inputs", self.max_inputs, MAX_INPUTS)?;
        validate_limit("max_total_inputs", self.max_total_inputs, MAX_TOTAL_INPUTS)
    }
}

fn validate_limit(field: &'static str, value: usize, maximum: usize) -> Result<(), ProtocolError> {
    if value == 0 || value > maximum {
        return Err(ProtocolError::InvalidLimit {
            field,
            value,
            maximum,
        });
    }

    Ok(())
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RequestRecord {
    pub id: u32,
    pub payload: Vec<u8>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Request {
    pub operation: u32,
    pub digest: [u8; 32],
    pub records: Vec<RequestRecord>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResponseRecord {
    pub id: u32,
    pub result_code: u32,
    pub output: Vec<u8>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Response {
    pub operation: u32,
    pub digest: [u8; 32],
    pub records: Vec<ResponseRecord>,
}
