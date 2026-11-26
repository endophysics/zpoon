use std::{
    collections::BTreeSet,
    fs::File,
    io::Read,
    path::{Path, PathBuf},
};

use serde::Deserialize;
use thiserror::Error;

use crate::{
    is_null_prevout, specification, BlockView, Case, Prevout, RuleResult, TransactionView,
    GENERATOR_SEEDS, MAX_FILE_BYTES, NULL_PREVOUT_HASH, NULL_PREVOUT_INDEX,
};

pub const GOLDEN_FIXTURE_FILE: &str = "coinbase-layout-v1.json";
pub const CODEC_FIXTURE_FILE: &str = "wire-v1.json";
pub const GOLDEN_CASE_COUNT: usize = 18;
pub const CODEC_FIXTURE_COUNT: usize = 4;
pub const EXHAUSTIVE_CASE_COUNT: usize = 3_616;
pub const SENTINEL_CASE_COUNT: usize = 578;
pub const DEFAULT_GENERATED_PER_SEED: usize = 512;
pub const EXTENDED_GENERATED_PER_SEED: usize = 12_500;
pub const DEFAULT_GENERATED_CASE_COUNT: usize = 4_096;
pub const EXTENDED_GENERATED_CASE_COUNT: usize = 100_000;
pub const DEFAULT_CORE_CASE_COUNT: usize = 8_308;

pub const GOLDEN_ID_START: u32 = 1;
pub const EXHAUSTIVE_ID_START: u32 = 10_000;
pub const SENTINEL_ID_START: u32 = 20_000;
pub const GENERATED_ID_START: u32 = 30_000;

#[derive(Debug, Error)]
pub enum FixtureError {
    #[error("fixture I/O failed for {path}: {source}")]
    Io {
        path: PathBuf,
        #[source]
        source: std::io::Error,
    },
    #[error("fixture JSON failed for {path}: {source}")]
    Json {
        path: PathBuf,
        #[source]
        source: serde_json::Error,
    },
    #[error("fixture {path} exceeds {maximum} bytes")]
    FileTooLarge { path: PathBuf, maximum: usize },
    #[error("fixture {path} case {case_name} has invalid {field} hexadecimal: {source}")]
    Hex {
        path: PathBuf,
        case_name: String,
        field: &'static str,
        #[source]
        source: hex::FromHexError,
    },
    #[error("invalid fixture: {message}")]
    Invalid { message: String },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CodecFixture {
    pub name: String,
    pub request: Vec<u8>,
    pub response: Vec<u8>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CodecFixtureDocument {
    schema_version: u32,
    cases: Vec<RawCodecFixture>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawCodecFixture {
    name: String,
    request_hex: String,
    response_hex: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct GoldenFixture {
    schema_version: u32,
    cases: Vec<Case>,
}

pub fn load_golden(root: &Path) -> Result<Vec<Case>, FixtureError> {
    let path = golden_path(root);
    let bytes = read_capped(&path, MAX_FILE_BYTES)?;
    let fixture: GoldenFixture =
        serde_json::from_slice(&bytes).map_err(|source| FixtureError::Json {
            path: path.clone(),
            source,
        })?;

    if fixture.schema_version != 1 {
        return Err(invalid(format!(
            "golden fixture schema version must be 1, found {}",
            fixture.schema_version
        )));
    }
    if fixture.cases.len() != GOLDEN_CASE_COUNT {
        return Err(invalid(format!(
            "golden fixture must contain {GOLDEN_CASE_COUNT} cases, found {}",
            fixture.cases.len()
        )));
    }

    for (index, case) in fixture.cases.iter().enumerate() {
        let expected_id = GOLDEN_ID_START
            .checked_add(u32::try_from(index).expect("golden case count fits u32"))
            .expect("golden ID range fits u32");
        if case.id != expected_id {
            return Err(invalid(format!(
                "golden case at index {index} has ID {}; expected {expected_id}",
                case.id
            )));
        }
        if case.suite != "golden" || case.seed.is_some() || case.case_index.is_some() {
            return Err(invalid(format!(
                "golden case {} has invalid suite or generator metadata",
                case.id
            )));
        }
        if specification(&case.block) != case.expected {
            return Err(invalid(format!(
                "golden case {} disagrees with the declarative rule specification",
                case.id
            )));
        }
    }

    Ok(fixture.cases)
}

pub fn codec_fixtures(root: &Path) -> Result<Vec<CodecFixture>, FixtureError> {
    let path = codec_path(root);
    let bytes = read_capped(&path, MAX_FILE_BYTES)?;
    let document: CodecFixtureDocument =
        serde_json::from_slice(&bytes).map_err(|source| FixtureError::Json {
            path: path.clone(),
            source,
        })?;

    if document.schema_version != 1 {
        return Err(invalid(format!(
            "codec fixture schema version must be 1, found {}",
            document.schema_version
        )));
    }
    if document.cases.len() != CODEC_FIXTURE_COUNT {
        return Err(invalid(format!(
            "codec fixture must contain {CODEC_FIXTURE_COUNT} cases, found {}",
            document.cases.len()
        )));
    }

    let mut names = BTreeSet::new();
    let mut fixtures = Vec::with_capacity(document.cases.len());
    for raw in document.cases {
        if raw.name.is_empty() || !names.insert(raw.name.clone()) {
            return Err(invalid(
                "codec fixture names must be unique and nonempty".to_owned(),
            ));
        }
        let request = hex::decode(&raw.request_hex).map_err(|source| FixtureError::Hex {
            path: path.clone(),
            case_name: raw.name.clone(),
            field: "request_hex",
            source,
        })?;
        let response = hex::decode(&raw.response_hex).map_err(|source| FixtureError::Hex {
            path: path.clone(),
            case_name: raw.name.clone(),
            field: "response_hex",
            source,
        })?;
        if request.is_empty() || response.is_empty() {
            return Err(invalid(format!(
                "codec fixture {} has an empty request or response",
                raw.name
            )));
        }
        fixtures.push(CodecFixture {
            name: raw.name,
            request,
            response,
        });
    }

    Ok(fixtures)
}

pub fn exhaustive_cases() -> Vec<Case> {
    let shapes = exhaustive_input_shapes();
    let mut cases = Vec::with_capacity(EXHAUSTIVE_CASE_COUNT);

    for transaction_count in 0..=3usize {
        let combinations = shapes
            .len()
            .pow(u32::try_from(transaction_count).expect("small exponent"));
        for combination in 0..combinations {
            let mut selector = combination;
            let mut shape_indices = [0usize; 3];
            let mut transactions = Vec::with_capacity(transaction_count);
            for shape_slot in shape_indices.iter_mut().take(transaction_count) {
                let shape_index = selector % shapes.len();
                selector /= shapes.len();
                *shape_slot = shape_index;
                transactions.push(TransactionView {
                    transparent_inputs: shapes[shape_index].inputs.clone(),
                });
            }

            let block = BlockView { transactions };
            let offset = u32::try_from(cases.len()).expect("exhaustive corpus fits u32");
            cases.push(Case {
                id: EXHAUSTIVE_ID_START
                    .checked_add(offset)
                    .expect("exhaustive ID range fits u32"),
                suite: "exhaustive-small".to_owned(),
                expected: exhaustive_expected(&shape_indices[..transaction_count], &shapes),
                block,
                seed: None,
                case_index: None,
            });
        }
    }

    debug_assert_eq!(cases.len(), EXHAUSTIVE_CASE_COUNT);
    cases
}

pub fn sentinel_cases() -> Vec<Case> {
    let mut values = Vec::with_capacity(289);
    values.push(null_prevout());

    for byte_index in 0..32usize {
        for bit in 0..8u8 {
            let mut hash_bytes = NULL_PREVOUT_HASH;
            hash_bytes[byte_index] = 1u8 << bit;
            values.push(Prevout {
                hash_bytes,
                output_index: NULL_PREVOUT_INDEX,
            });
        }
    }

    for bit in 0..32u32 {
        values.push(Prevout {
            hash_bytes: NULL_PREVOUT_HASH,
            output_index: NULL_PREVOUT_INDEX ^ (1u32 << bit),
        });
    }

    let mut cases = Vec::with_capacity(SENTINEL_CASE_COUNT);
    for (value_index, value) in values.into_iter().enumerate() {
        let is_null = is_null_prevout(&value);
        let offset = u32::try_from(value_index)
            .expect("sentinel corpus fits u32")
            .checked_mul(2)
            .expect("sentinel offsets fit u32");

        cases.push(Case {
            id: SENTINEL_ID_START
                .checked_add(offset)
                .expect("sentinel ID range fits u32"),
            suite: "sentinel-boundary".to_owned(),
            block: BlockView {
                transactions: vec![TransactionView {
                    transparent_inputs: vec![value.clone()],
                }],
            },
            expected: if is_null {
                RuleResult::Pass
            } else {
                RuleResult::FirstNotCoinbase
            },
            seed: None,
            case_index: None,
        });
        cases.push(Case {
            id: SENTINEL_ID_START
                .checked_add(offset)
                .and_then(|id| id.checked_add(1))
                .expect("sentinel ID range fits u32"),
            suite: "sentinel-boundary".to_owned(),
            block: BlockView {
                transactions: vec![
                    TransactionView {
                        transparent_inputs: vec![null_prevout()],
                    },
                    TransactionView {
                        transparent_inputs: vec![value],
                    },
                ],
            },
            expected: if is_null {
                RuleResult::LaterNullPrevout
            } else {
                RuleResult::Pass
            },
            seed: None,
            case_index: None,
        });
    }

    debug_assert_eq!(cases.len(), SENTINEL_CASE_COUNT);
    cases
}

pub fn generated_cases(per_seed: usize) -> Vec<Case> {
    let total = per_seed
        .checked_mul(GENERATOR_SEEDS.len())
        .expect("requested generated corpus is too large");
    let mut cases = Vec::with_capacity(total);

    for (seed_position, seed) in GENERATOR_SEEDS.iter().copied().enumerate() {
        for case_index in 0..per_seed {
            let global_index = seed_position
                .checked_mul(per_seed)
                .and_then(|value| value.checked_add(case_index))
                .expect("requested generated corpus is too large");
            let case_index_u32 = u32::try_from(case_index)
                .expect("per-seed generated corpus must fit a u32 case index");
            let id_offset = u32::try_from(global_index)
                .expect("generated corpus must fit the reserved u32 ID range");
            cases.push(make_generated_case(seed, case_index_u32, id_offset));
        }
    }

    cases
}

pub fn core_cases(root: &Path, extended: bool) -> Result<Vec<Case>, FixtureError> {
    let generated_per_seed = if extended {
        EXTENDED_GENERATED_PER_SEED
    } else {
        DEFAULT_GENERATED_PER_SEED
    };
    let expected_total = if extended {
        GOLDEN_CASE_COUNT
            + EXHAUSTIVE_CASE_COUNT
            + SENTINEL_CASE_COUNT
            + EXTENDED_GENERATED_CASE_COUNT
    } else {
        DEFAULT_CORE_CASE_COUNT
    };

    let mut cases = load_golden(root)?;
    cases.extend(exhaustive_cases());
    cases.extend(sentinel_cases());
    cases.extend(generated_cases(generated_per_seed));

    if cases.len() != expected_total {
        return Err(invalid(format!(
            "core corpus has {} cases; expected {expected_total}",
            cases.len()
        )));
    }
    ensure_unique_ids(&cases)?;

    Ok(cases)
}

fn golden_path(root: &Path) -> PathBuf {
    let direct = root.join(GOLDEN_FIXTURE_FILE);
    if direct.is_file() {
        direct
    } else {
        root.join("fixtures")
            .join("golden")
            .join(GOLDEN_FIXTURE_FILE)
    }
}

fn codec_path(root: &Path) -> PathBuf {
    let direct = root.join(CODEC_FIXTURE_FILE);
    if direct.is_file() {
        direct
    } else {
        root.join("fixtures").join("codec").join(CODEC_FIXTURE_FILE)
    }
}

fn read_capped(path: &Path, maximum: usize) -> Result<Vec<u8>, FixtureError> {
    let file = File::open(path).map_err(|source| FixtureError::Io {
        path: path.to_owned(),
        source,
    })?;
    let read_limit = maximum.checked_add(1).expect("fixture cap has headroom");
    let mut bytes = Vec::new();
    file.take(u64::try_from(read_limit).expect("fixture cap fits u64"))
        .read_to_end(&mut bytes)
        .map_err(|source| FixtureError::Io {
            path: path.to_owned(),
            source,
        })?;
    if bytes.len() > maximum {
        return Err(FixtureError::FileTooLarge {
            path: path.to_owned(),
            maximum,
        });
    }
    Ok(bytes)
}

fn invalid(message: String) -> FixtureError {
    FixtureError::Invalid { message }
}

fn ensure_unique_ids(cases: &[Case]) -> Result<(), FixtureError> {
    let mut ids = BTreeSet::new();
    for case in cases {
        if !ids.insert(case.id) {
            return Err(invalid(format!("duplicate core case ID {}", case.id)));
        }
    }
    Ok(())
}

struct ExhaustiveInputShape {
    inputs: Vec<Prevout>,
    is_exact_coinbase: bool,
    contains_null: bool,
}

fn exhaustive_input_shapes() -> Vec<ExhaustiveInputShape> {
    let mut shapes = Vec::with_capacity(15);
    for length in 0..=3usize {
        for mask in 0..(1usize << length) {
            let mut inputs = Vec::with_capacity(length);
            for position in 0..length {
                if mask & (1usize << position) == 0 {
                    inputs.push(null_prevout());
                } else {
                    inputs.push(fixed_non_null_prevout());
                }
            }
            shapes.push(ExhaustiveInputShape {
                inputs,
                is_exact_coinbase: length == 1 && mask == 0,
                contains_null: length > 0 && mask != (1usize << length) - 1,
            });
        }
    }
    shapes
}

fn exhaustive_expected(shape_indices: &[usize], shapes: &[ExhaustiveInputShape]) -> RuleResult {
    let Some((first, later)) = shape_indices.split_first() else {
        return RuleResult::NoTransactions;
    };
    if !shapes[*first].is_exact_coinbase {
        return RuleResult::FirstNotCoinbase;
    }
    if later.iter().any(|index| shapes[*index].contains_null) {
        RuleResult::LaterNullPrevout
    } else {
        RuleResult::Pass
    }
}

fn make_generated_case(seed: u64, case_index: u32, id_offset: u32) -> Case {
    let mut random =
        SplitMix64::new(seed ^ u64::from(case_index).wrapping_mul(0x9E37_79B9_7F4A_7C15));
    let (block, expected) = match case_index % 4 {
        0 => (
            generated_valid_block(&mut random, case_index),
            RuleResult::Pass,
        ),
        1 => (
            BlockView {
                transactions: Vec::new(),
            },
            RuleResult::NoTransactions,
        ),
        2 => (
            generated_first_invalid_block(&mut random, case_index),
            RuleResult::FirstNotCoinbase,
        ),
        _ => (
            generated_later_null_block(&mut random, case_index),
            RuleResult::LaterNullPrevout,
        ),
    };

    Case {
        id: GENERATED_ID_START
            .checked_add(id_offset)
            .expect("generated ID range fits u32"),
        suite: "generated-balanced".to_owned(),
        block,
        expected,
        seed: Some(seed),
        case_index: Some(case_index),
    }
}

fn generated_valid_block(random: &mut SplitMix64, case_index: u32) -> BlockView {
    let tail_count = generated_tail_count(random, case_index);
    let mut transactions = Vec::with_capacity(tail_count + 1);
    transactions.push(TransactionView {
        transparent_inputs: vec![null_prevout()],
    });
    for tail_index in 0..tail_count {
        transactions.push(TransactionView {
            transparent_inputs: generated_non_null_inputs(random, case_index, tail_index),
        });
    }
    BlockView { transactions }
}

fn generated_first_invalid_block(random: &mut SplitMix64, case_index: u32) -> BlockView {
    let mut transactions = Vec::new();
    let first_inputs = match random.next_u64() % 6 {
        0 => Vec::new(),
        1 => vec![random_non_null_prevout(random)],
        2 => vec![null_prevout(), random_non_null_prevout(random)],
        3 => vec![random_non_null_prevout(random), null_prevout()],
        4 => vec![null_prevout(), null_prevout()],
        _ => generated_non_null_inputs(random, case_index, 0),
    };
    transactions.push(TransactionView {
        transparent_inputs: first_inputs,
    });

    let tail_count = usize::try_from(random.next_u64() % 4).expect("small tail count");
    for tail_index in 0..tail_count {
        let transparent_inputs =
            if tail_index == tail_count.saturating_sub(1) && case_index.is_multiple_of(9) {
                vec![random_non_null_prevout(random), null_prevout()]
            } else {
                generated_non_null_inputs(random, case_index, tail_index)
            };
        transactions.push(TransactionView { transparent_inputs });
    }
    BlockView { transactions }
}

fn generated_later_null_block(random: &mut SplitMix64, case_index: u32) -> BlockView {
    let tail_count = 1 + generated_tail_count(random, case_index);
    let mut transactions = Vec::with_capacity(tail_count + 1);
    transactions.push(TransactionView {
        transparent_inputs: vec![null_prevout()],
    });

    for tail_index in 0..tail_count {
        if tail_index + 1 == tail_count {
            let mut transparent_inputs = generated_non_null_inputs(random, case_index, tail_index);
            transparent_inputs.push(null_prevout());
            transactions.push(TransactionView { transparent_inputs });
        } else {
            transactions.push(TransactionView {
                transparent_inputs: generated_non_null_inputs(random, case_index, tail_index),
            });
        }
    }
    BlockView { transactions }
}

fn generated_tail_count(random: &mut SplitMix64, case_index: u32) -> usize {
    if case_index.is_multiple_of(127) {
        24 + usize::try_from(random.next_u64() % 9).expect("small tail count")
    } else {
        usize::try_from(random.next_u64() % 4).expect("small tail count")
    }
}

fn generated_non_null_inputs(
    random: &mut SplitMix64,
    case_index: u32,
    transaction_index: usize,
) -> Vec<Prevout> {
    let input_count = if case_index.is_multiple_of(113) && transaction_index == 0 {
        64 + usize::try_from(random.next_u64() % 193).expect("bounded input count")
    } else {
        match random.next_u64() % 10 {
            0 => 0,
            1..=3 => 1,
            4 | 5 => 2,
            6 | 7 => 3,
            _ => 4 + usize::try_from(random.next_u64() % 13).expect("bounded input count"),
        }
    };
    let mut inputs = Vec::with_capacity(input_count);
    for _ in 0..input_count {
        inputs.push(random_non_null_prevout(random));
    }
    inputs
}

fn random_non_null_prevout(random: &mut SplitMix64) -> Prevout {
    let mut hash_bytes = [0u8; 32];
    for chunk in hash_bytes.chunks_exact_mut(8) {
        chunk.copy_from_slice(&random.next_u64().to_le_bytes());
    }
    if hash_bytes == NULL_PREVOUT_HASH {
        hash_bytes[0] = 1;
    }

    let output_index = match random.next_u64() % 6 {
        0 => 0,
        1 => 1,
        2 => 2,
        3 => u32::MAX - 1,
        4 => u32::MAX,
        _ => u32::try_from(random.next_u64() & u64::from(u32::MAX))
            .expect("masked random index fits u32"),
    };
    Prevout {
        hash_bytes,
        output_index,
    }
}

fn null_prevout() -> Prevout {
    Prevout {
        hash_bytes: NULL_PREVOUT_HASH,
        output_index: NULL_PREVOUT_INDEX,
    }
}

fn fixed_non_null_prevout() -> Prevout {
    Prevout {
        hash_bytes: [
            0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0A, 0x0B, 0x0C, 0x0D,
            0x0E, 0x0F, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1A, 0x1B,
            0x1C, 0x1D, 0x1E, 0x1F,
        ],
        output_index: 7,
    }
}

struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut value = self.state;
        value = (value ^ (value >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        value = (value ^ (value >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        value ^ (value >> 31)
    }
}
