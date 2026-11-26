//! Canonical seeded kernel fields and bounded transport. These are projections, not a full Zcash codec.
use serde::{Deserialize, Serialize};
use sha2::{Digest as DigestTrait, Sha256};
use std::io::Write;

pub use super::context_wire::{Frame, Record};
pub type Digest = [u8; 32];
pub const REQUEST_MAGIC: &[u8; 4] = b"BZSQ";
pub const RESPONSE_MAGIC: &[u8; 4] = b"BZSR";
pub const MAX_BYTES: usize = 4_194_304;
pub const MAX_ITEMS: usize = 32_768;
pub const PREPARE: u32 = 1;
pub const FINALIZE: u32 = 2;
pub const COMMIT: u32 = 3;
pub const UNDO: u32 = 4;
pub const APPLY_JOURNAL: u32 = 5;
pub const REVERSE_JOURNAL: u32 = 6;
pub const COINBASE_SPEND: u32 = 7;
pub const SUBSIDY: u32 = 8;
pub const BASE_PROFILE_PATH: &str = "profiles/configured-seeded-nu5.json";
pub const PRIVATE_PROFILE_PATH: &str = "profiles/test-maturity101-at-200.json";
/// Digests of the exact deployment documents compiled into the provider.
pub static BASE_PROFILE_DIGEST: std::sync::LazyLock<Digest> = std::sync::LazyLock::new(|| {
    Sha256::digest(include_bytes!("../../../profiles/configured-seeded-nu5.json")).into()
});
pub static PRIVATE_PROFILE_DIGEST: std::sync::LazyLock<Digest> = std::sync::LazyLock::new(|| {
    Sha256::digest(include_bytes!("../../../profiles/test-maturity101-at-200.json")).into()
});

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u32)]
pub enum KernelError {
    InvalidContext = 1,
    Unsupported = 2,
    InvalidSnapshot = 3,
    InvalidLayout = 4,
    DuplicateTransaction = 5,
    MissingContext = 6,
    MissingUtxo = 7,
    DuplicateSpend = 8,
    OutputCollision = 9,
    ImmatureCoinbase = 10,
    UnshieldedCoinbase = 11,
    AmountRange = 12,
    NegativeFee = 13,
    CoinbaseReward = 14,
    InvalidTiming = 15,
    PlanMismatch = 16,
    MissingResult = 17,
    DuplicateResult = 18,
    UnexpectedResult = 19,
    PrimitiveFailed = 20,
    StaleParent = 21,
    GenerationOverflow = 22,
    UndoMismatch = 23,
}

impl TryFrom<u32> for KernelError {
    type Error = String;
    fn try_from(value: u32) -> Result<Self, String> {
        Ok(match value {
            1 => Self::InvalidContext,
            2 => Self::Unsupported,
            3 => Self::InvalidSnapshot,
            4 => Self::InvalidLayout,
            5 => Self::DuplicateTransaction,
            6 => Self::MissingContext,
            7 => Self::MissingUtxo,
            8 => Self::DuplicateSpend,
            9 => Self::OutputCollision,
            10 => Self::ImmatureCoinbase,
            11 => Self::UnshieldedCoinbase,
            12 => Self::AmountRange,
            13 => Self::NegativeFee,
            14 => Self::CoinbaseReward,
            15 => Self::InvalidTiming,
            16 => Self::PlanMismatch,
            17 => Self::MissingResult,
            18 => Self::DuplicateResult,
            19 => Self::UnexpectedResult,
            20 => Self::PrimitiveFailed,
            21 => Self::StaleParent,
            22 => Self::GenerationOverflow,
            23 => Self::UndoMismatch,
            _ => return Err("unknown seeded kernel error".into()),
        })
    }
}

impl KernelError {
    pub fn outcome(self) -> u32 {
        match self {
            Self::Unsupported => 3,
            Self::MissingContext => 2,
            _ => 1,
        }
    }
}

struct Decoder<'a> {
    bytes: &'a [u8],
    position: usize,
}
impl<'a> Decoder<'a> {
    fn take(&mut self, count: usize) -> Result<&'a [u8], String> {
        let end = self
            .position
            .checked_add(count)
            .ok_or("seeded field length overflow")?;
        let result = self
            .bytes
            .get(self.position..end)
            .ok_or("truncated seeded field")?;
        self.position = end;
        Ok(result)
    }
    fn remaining(&self) -> usize {
        self.bytes.len() - self.position
    }
}

trait Wire: Sized {
    fn size(&self) -> Result<usize, String>;
    fn put(&self, output: &mut impl Write) -> Result<(), String>;
    fn get(input: &mut Decoder<'_>) -> Result<Self, String>;
}
fn add_size(lhs: usize, rhs: usize) -> Result<usize, String> {
    lhs.checked_add(rhs)
        .filter(|sum| *sum <= MAX_BYTES)
        .ok_or_else(|| "seeded fields exceed transport cap".into())
}
fn put_bytes(output: &mut impl Write, bytes: &[u8]) -> Result<(), String> {
    output.write_all(bytes).map_err(|error| error.to_string())
}
macro_rules! scalar {
    ($kind:ty, $count:expr) => {
        impl Wire for $kind {
            fn size(&self) -> Result<usize, String> {
                Ok($count)
            }
            fn put(&self, output: &mut impl Write) -> Result<(), String> {
                put_bytes(output, &self.to_le_bytes())
            }
            fn get(input: &mut Decoder<'_>) -> Result<Self, String> {
                Ok(<$kind>::from_le_bytes(
                    input.take($count)?.try_into().expect("exact scalar width"),
                ))
            }
        }
    };
}
scalar!(u8, 1);
scalar!(u32, 4);
scalar!(u64, 8);
scalar!(i64, 8);
impl Wire for bool {
    fn size(&self) -> Result<usize, String> {
        Ok(1)
    }
    fn put(&self, output: &mut impl Write) -> Result<(), String> {
        u8::from(*self).put(output)
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self, String> {
        match u8::get(input)? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err("noncanonical seeded boolean".into()),
        }
    }
}
impl Wire for Digest {
    fn size(&self) -> Result<usize, String> {
        Ok(32)
    }
    fn put(&self, output: &mut impl Write) -> Result<(), String> {
        put_bytes(output, self)
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self, String> {
        Ok(input.take(32)?.try_into().expect("exact digest width"))
    }
}
impl Wire for Vec<u8> {
    fn size(&self) -> Result<usize, String> {
        add_size(4, self.len())
    }
    fn put(&self, output: &mut impl Write) -> Result<(), String> {
        u32::try_from(self.len())
            .map_err(|_| "seeded byte length overflow")?
            .put(output)?;
        put_bytes(output, self)
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self, String> {
        let count = u32::get(input)? as usize;
        Ok(input.take(count)?.to_vec())
    }
}
impl<T: Wire> Wire for Option<T> {
    fn size(&self) -> Result<usize, String> {
        match self {
            None => Ok(1),
            Some(value) => add_size(1, value.size()?),
        }
    }
    fn put(&self, output: &mut impl Write) -> Result<(), String> {
        match self {
            None => 0u8.put(output),
            Some(value) => {
                1u8.put(output)?;
                value.put(output)
            }
        }
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self, String> {
        match u8::get(input)? {
            0 => Ok(None),
            1 => Ok(Some(T::get(input)?)),
            _ => Err("noncanonical seeded option".into()),
        }
    }
}

macro_rules! fields {
    ($(#[$attribute:meta])* $name:ident { $($field:ident : $kind:ty),* $(,)? }) => {
        $(#[$attribute])*
        #[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
        #[serde(deny_unknown_fields)]
        pub struct $name { $(pub $field: $kind),* }
        impl Wire for $name {
            fn size(&self) -> Result<usize, String> {
                let size = 0usize;
                $(let size = add_size(size, self.$field.size()?)?;)*
                Ok(size)
            }
            fn put(&self, output: &mut impl Write) -> Result<(), String> { $(self.$field.put(output)?;)* Ok(()) }
            fn get(input: &mut Decoder<'_>) -> Result<Self, String> { Ok(Self { $($field: <$kind>::get(input)?),* }) }
        }
    };
}
fields!(
    #[derive(Hash)]
    OutPoint {
        hash: Digest,
        index: u32
    }
);
impl Ord for OutPoint {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.hash
            .iter()
            .rev()
            .cmp(other.hash.iter().rev())
            .then_with(|| self.index.cmp(&other.index))
    }
}
impl PartialOrd for OutPoint {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
fields!(Output { value: i64, script: Vec<u8> });
fields!(Utxo {
    output: Output,
    height: u32,
    coinbase: bool
});
fields!(ParentId {
    network: u8,
    block_hash: Digest,
    height: u32,
    commitment: Digest,
    generation: u64
});
fields!(ReadEntry { point: OutPoint, value: Option<Utxo> });
fields!(Snapshot { identity: ParentId, entries: Vec<ReadEntry> });
fields!(TxInput { point: OutPoint, script: Vec<u8>, sequence: u32, coinbase_height: Option<u32> });
fields!(Transaction {
    id: Digest, raw: Vec<u8>, version: u8, branch: u32, lock_time: u32, expiry: u32,
    sprout_count: u32, sapling_spend_count: u32, sapling_output_count: u32,
    orchard_action_count: u32, ironwood_action_count: u32,
    sapling_balance: i64, orchard_balance: i64, ironwood_balance: i64,
    inputs: Vec<TxInput>, outputs: Vec<Output>
});
fields!(Block { id: Digest, parent_hash: Digest, time: u32, transactions: Vec<Transaction> });
fields!(PreparationInput {
    snapshot: Snapshot,
    block: Block,
    package: u8,
    profile_id: Digest,
    package_id: Digest,
    input_id: Digest
});
fields!(Change { point: OutPoint, before: Option<Utxo>, after: Option<Utxo> });
fields!(SpendContext { tx_index: u32, previous_outputs: Vec<Output> });
fields!(StatePrepared { height: u32, fees: i64, subsidy: i64, changes: Vec<Change>, contexts: Vec<SpendContext> });
fields!(Binding {
    parent: ParentId,
    profile_id: Digest,
    package_id: Digest,
    input_id: Digest,
    block_id: Digest,
    package: u8
});
fields!(Job { binding: Binding, id: u32, kind: u8, tx_index: u32, input_index: u32, input: Vec<u8> });
fields!(Plan {
    binding: Binding, height: u32, fees: i64, subsidy: i64,
    changes: Vec<Change>, contexts: Vec<SpendContext>, jobs: Vec<Job>
});
fields!(PrimitiveResult { job: Job, output: Vec<u8> });
fields!(AcceptedTransition { plan: Plan, results: Vec<PrimitiveResult>, commitment: Digest });
fields!(CommitRecord {
    transition: AcceptedTransition,
    committed: ParentId
});
fields!(UndoOutput { restored: ParentId, changes: Vec<Change> });

macro_rules! list {
    ($($item:ty),* $(,)?) => { $(
        impl Wire for Vec<$item> {
            fn size(&self) -> Result<usize, String> {
                if self.len() > MAX_ITEMS { return Err("seeded item count exceeds operational cap".into()); }
                self.iter().try_fold(4usize, |size,item| add_size(size,item.size()?))
            }
            fn put(&self, output: &mut impl Write) -> Result<(), String> {
                u32::try_from(self.len()).map_err(|_| "seeded item count overflow")?.put(output)?;
                for item in self { item.put(output)?; }
                Ok(())
            }
            fn get(input: &mut Decoder<'_>) -> Result<Self, String> {
                let count = u32::get(input)? as usize;
                if count > MAX_ITEMS || count > input.remaining() { return Err("seeded item count exceeds available input/cap".into()); }
                let mut items = Vec::with_capacity(count);
                for _ in 0..count { items.push(<$item>::get(input)?); }
                Ok(items)
            }
        }
    )* };
}
list!(
    ReadEntry,
    TxInput,
    Output,
    Transaction,
    Change,
    SpendContext,
    Job,
    PrimitiveResult
);

fn encode<T: Wire>(value: &T) -> Result<Vec<u8>, String> {
    let mut output = Vec::with_capacity(value.size()?);
    value.put(&mut output)?;
    Ok(output)
}
fn decode<T: Wire>(bytes: &[u8]) -> Result<T, String> {
    if bytes.len() > MAX_BYTES {
        return Err("seeded fields exceed transport cap".into());
    }
    let mut input = Decoder { bytes, position: 0 };
    let value = T::get(&mut input)?;
    if input.remaining() != 0 {
        return Err("trailing seeded fields".into());
    }
    Ok(value)
}
macro_rules! codec {
    ($(($enc:ident,$dec:ident,$kind:ty)),* $(,)?) => { $(
        pub fn $enc(value: &$kind) -> Result<Vec<u8>, String> { encode(value) }
        pub fn $dec(bytes: &[u8]) -> Result<$kind, String> { decode(bytes) }
    )* };
}
codec!(
    (encode_preparation, decode_preparation, PreparationInput),
    (encode_plan, decode_plan, Plan),
    (encode_transition, decode_transition, AcceptedTransition),
    (encode_commit, decode_commit, CommitRecord),
    (encode_undo, decode_undo, UndoOutput),
    (encode_results, decode_results, Vec<PrimitiveResult>),
    (encode_entries, decode_entries, Vec<ReadEntry>),
    (encode_changes, decode_changes, Vec<Change>),
    (encode_parent, decode_parent, ParentId),
    (encode_output, decode_output, Output),
    (encode_utxo, decode_utxo, Utxo),
    (encode_point, decode_point, OutPoint)
);

struct IdentitySink {
    digest: Sha256,
    real_remaining: usize,
}
impl Write for IdentitySink {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        let real = self.real_remaining.min(bytes.len());
        self.digest.update(&bytes[..real]);
        self.real_remaining -= real;
        let zero = bytes.len() - real;
        if zero > 32 {
            return Err(std::io::Error::other(
                "seeded identity tail is wider than32 bytes",
            ));
        }
        self.digest.update(&[0u8; 32][..zero]);
        Ok(bytes.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}
/// Hash canonical full authorization-bearing input with its final input_id field zeroed.
/// Streaming avoids cloning the snapshot/transactions or allocating another full payload.
pub fn input_identity(input: &PreparationInput) -> Result<Digest, String> {
    let size = input.size()?;
    let mut digest = Sha256::new();
    digest.update(b"zpoon:seeded:input:v2\0");
    let mut sink = IdentitySink {
        digest,
        real_remaining: size.checked_sub(32).ok_or("seeded identity field missing")?,
    };
    input.put(&mut sink)?;
    if sink.real_remaining != 0 {
        return Err("incomplete seeded identity encoding".into());
    }
    Ok(sink.digest.finalize().into())
}
pub fn bind_input(input: &mut PreparationInput) -> Result<(), String> {
    input.input_id = input_identity(input)?;
    Ok(())
}

pub fn finalize_payload(
    input: &PreparationInput,
    plan: &Plan,
    results: &[PrimitiveResult],
) -> Result<Vec<u8>, String> {
    if results.len() > MAX_ITEMS {
        return Err("seeded result count exceeds operational cap".into());
    }
    let size = add_size(input.size()?, plan.size()?)?;
    let size = results
        .iter()
        .try_fold(add_size(size, 4)?, |size, result| {
            add_size(size, result.size()?)
        })?;
    let mut output = Vec::with_capacity(size);
    input.put(&mut output)?;
    plan.put(&mut output)?;
    (results.len() as u32).put(&mut output)?;
    for result in results {
        result.put(&mut output)?;
    }
    Ok(output)
}
pub fn commit_payload(
    current: &ParentId,
    input: &PreparationInput,
    transition: &AcceptedTransition,
) -> Result<Vec<u8>, String> {
    let size = add_size(
        add_size(current.size()?, input.size()?)?,
        transition.size()?,
    )?;
    let mut output = Vec::with_capacity(size);
    current.put(&mut output)?;
    input.put(&mut output)?;
    transition.put(&mut output)?;
    Ok(output)
}
pub fn undo_payload(
    current: &ParentId,
    input: &PreparationInput,
    record: &CommitRecord,
) -> Result<Vec<u8>, String> {
    let size = add_size(add_size(current.size()?, input.size()?)?, record.size()?)?;
    let mut output = Vec::with_capacity(size);
    current.put(&mut output)?;
    input.put(&mut output)?;
    record.put(&mut output)?;
    Ok(output)
}

/// Reserves the complete future undo transport lifecycle before a durable
/// commit can be published. The response has the same changes with before/after
/// swapped, so its encoded change sizes are identical without cloning them.
pub fn reserve_undo_capacity(
    input: &PreparationInput,
    record: &CommitRecord,
) -> Result<(), String> {
    let request_payload = add_size(
        add_size(record.committed.size()?, input.size()?)?,
        record.size()?,
    )?;
    framed_size(request_payload, "undo request")?;

    record
        .committed
        .generation
        .checked_add(1)
        .ok_or("undo would exhaust the storage generation")?;
    if record.transition.plan.changes.len() > MAX_ITEMS {
        return Err("undo change count exceeds operational cap".into());
    }
    let changes = record
        .transition
        .plan
        .changes
        .iter()
        .try_fold(4usize, |size, change| add_size(size, change.size()?))?;
    let response_payload = add_size(record.committed.size()?, changes)?;
    framed_size(response_payload, "undo response")?;
    Ok(())
}

fn framed_size(payload: usize, stage: &str) -> Result<usize, String> {
    super::context_wire::HEADER_BYTES
        .checked_add(12)
        .and_then(|size| size.checked_add(payload))
        .filter(|size| *size <= MAX_BYTES)
        .ok_or_else(|| format!("{stage} exceeds transport cap"))
}
pub fn journal_payload(entries: &[ReadEntry], changes: &[Change]) -> Result<Vec<u8>, String> {
    let mut size = 8usize;
    if entries.len() > MAX_ITEMS || changes.len() > MAX_ITEMS {
        return Err("seeded journal count exceeds operational cap".into());
    }
    for entry in entries {
        size = add_size(size, entry.size()?)?;
    }
    for change in changes {
        size = add_size(size, change.size()?)?;
    }
    let mut output = Vec::with_capacity(size);
    (entries.len() as u32).put(&mut output)?;
    for entry in entries {
        entry.put(&mut output)?;
    }
    (changes.len() as u32).put(&mut output)?;
    for change in changes {
        change.put(&mut output)?;
    }
    Ok(output)
}
pub fn coinbase_spend_payload(
    network: u8,
    package: u8,
    height: u32,
    utxo: &Utxo,
    has_outputs: bool,
) -> Result<Vec<u8>, String> {
    let mut output = Vec::with_capacity(7 + utxo.size()?);
    network.put(&mut output)?;
    package.put(&mut output)?;
    height.put(&mut output)?;
    utxo.put(&mut output)?;
    has_outputs.put(&mut output)?;
    Ok(output)
}

pub fn request_digest(profile: &Digest, records: &[Record<'_>]) -> Digest {
    let mut hash = Sha256::new();
    hash.update(b"zpoon:seeded:request:v2\0");
    hash.update(profile);
    for record in records {
        hash.update(record.id.to_le_bytes());
        hash.update(record.tag.to_le_bytes());
        hash.update((record.payload.len() as u64).to_le_bytes());
        hash.update(record.payload);
    }
    hash.finalize().into()
}
pub fn packet(profile: &Digest, records: &[Record<'_>]) -> Result<Vec<u8>, String> {
    super::context_wire::encode(REQUEST_MAGIC, &request_digest(profile, records), records)
        .map_err(str::to_owned)
}
pub fn request(profile: &Digest, operation: u32, payload: &[u8]) -> Result<Vec<u8>, String> {
    packet(
        profile,
        &[Record {
            id: 1,
            tag: operation,
            payload,
        }],
    )
}
pub fn validate_response<'a>(bytes: &'a [u8], request: &Frame<'_>) -> Result<Frame<'a>, String> {
    let response = super::context_wire::decode(bytes, RESPONSE_MAGIC).map_err(str::to_owned)?;
    if response.digest != request.digest || response.records.len() != request.records.len() {
        return Err("seeded response identity/count mismatch".into());
    }
    for (got, expected) in response.records.iter().zip(&request.records) {
        if got.id != expected.id {
            return Err("seeded response id/order mismatch".into());
        }
        if got.tag > 3 {
            return Err("unknown seeded outcome".into());
        }
        if got.tag != 0 {
            let code: [u8; 4] = got
                .payload
                .try_into()
                .map_err(|_| "seeded rejection must carry one error code")?;
            let error = KernelError::try_from(u32::from_le_bytes(code))?;
            if error.outcome() != got.tag {
                return Err("seeded error/outcome mismatch".into());
            }
        }
    }
    Ok(response)
}
pub fn response<'a>(bytes: &'a [u8], request_bytes: &[u8]) -> Result<(u32, &'a [u8]), String> {
    let request = super::context_wire::decode(request_bytes, REQUEST_MAGIC).map_err(str::to_owned)?;
    let response = validate_response(bytes, &request)?;
    if response.records.len() != 1 {
        return Err("seeded single-record response expected".into());
    }
    Ok((response.records[0].tag, response.records[0].payload))
}

struct HashSink(Sha256);
impl Write for HashSink {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.update(bytes);
        Ok(bytes.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// Hash an already canonical trusted seed without materializing another copy.
pub fn seed_identity(parent: &ParentId, entries: &[ReadEntry]) -> Result<Digest, String> {
    if entries.len() > MAX_ITEMS
        || entries
            .windows(2)
            .any(|pair| pair[0].point >= pair[1].point)
    {
        return Err("seeded seed entries must have distinct, increasing full outpoint keys".into());
    }
    let size = entries
        .iter()
        .try_fold(4usize, |size, entry| add_size(size, entry.size()?))?;
    let mut hash = Sha256::new();
    hash.update(b"zpoon:seeded:seed:v2\0");
    hash.update([parent.network]);
    hash.update(parent.block_hash);
    hash.update(parent.height.to_le_bytes());
    hash.update((size as u64).to_le_bytes());
    let mut sink = HashSink(hash);
    (entries.len() as u32).put(&mut sink)?;
    for entry in entries {
        entry.put(&mut sink)?;
    }
    Ok(sink.0.finalize().into())
}
