mod codec;
mod corpus;
mod error;
mod model;
pub mod historical;
pub mod lifecycle;
pub mod context_wire;
pub mod seeded_wire;
pub mod offline;

pub use codec::{
    decode_block, decode_request, decode_response, encode_block, encode_request, encode_response,
    HEADER_BYTES, OPERATION_COINBASE_LAYOUT, OPERATION_ECHO, PROTOCOL_VERSION, REQUEST_MAGIC,
    RESPONSE_MAGIC,
};
pub use corpus::{
    codec_fixtures, core_cases, exhaustive_cases, generated_cases, load_golden, sentinel_cases,
    CodecFixture, FixtureError, CODEC_FIXTURE_COUNT, CODEC_FIXTURE_FILE, DEFAULT_CORE_CASE_COUNT,
    DEFAULT_GENERATED_CASE_COUNT, DEFAULT_GENERATED_PER_SEED, EXHAUSTIVE_CASE_COUNT,
    EXHAUSTIVE_ID_START, EXTENDED_GENERATED_CASE_COUNT, EXTENDED_GENERATED_PER_SEED,
    GENERATED_ID_START, GOLDEN_CASE_COUNT, GOLDEN_FIXTURE_FILE, GOLDEN_ID_START,
    SENTINEL_CASE_COUNT, SENTINEL_ID_START,
};
pub use error::ProtocolError;
pub use model::{
    is_null_prevout, specification, BlockView, Case, Limits, Prevout, Request, RequestRecord,
    Response, ResponseRecord, RuleResult, TransactionView, GENERATOR_SEEDS, GENERATOR_VERSION,
    MAX_CASES, MAX_FILE_BYTES, MAX_INPUTS, MAX_TOTAL_INPUTS, MAX_TRANSACTIONS, NULL_PREVOUT_HASH,
    NULL_PREVOUT_INDEX,
};

#[cfg(test)]
mod tests;
