//! Durable seeded host orchestration.
//!
//! The host owns only request admission, immutable SQLite views, content-addressed
//! tickets, and supervised native calls. Lean remains the sole implementation of
//! prepare/finalize/commit/undo semantics; Zebra-backed primitives remain in
//! `backend`.

pub mod backend;
pub mod fixtures;
pub mod storage;

use std::{
    fmt,
    fs::{File, OpenOptions},
    io::{Read, Write},
    os::unix::fs::OpenOptionsExt,
    path::Path,
    process::Command,
    time::{Duration, Instant},
};

use anyhow::Context;
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};
use validation_core::seeded_wire::{
    self, AcceptedTransition, Block, CommitRecord, Digest, KernelError, OutPoint, ParentId, Plan,
    PreparationInput, ReadEntry,
};
use validation_core::lifecycle::{BoundedChild, CaptureLimits};

use crate::storage::{CommitWork, Store, StoreError};

const MAX_PROFILE_BYTES: usize = 1_048_576;

/// JSON command surface. The tagged request and all variants reject fields that
/// are not part of the frozen seeded interface.
#[derive(Debug, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum Request {
    Init {
        parent: ParentId,
        utxos: Vec<ReadEntry>,
    },
    Snapshot {
        view: Option<Digest>,
        points: Vec<OutPoint>,
    },
    Prepare {
        block: Block,
        package: u8,
    },
    Finalize {
        token: Digest,
    },
    Commit {
        token: Digest,
    },
    Undo {
        token: Digest,
    },
}

/// Every answer has a single explicit status. Semantic native rejections are not
/// conflated with SQLite, process, protocol, adapter, or backend failures.
#[derive(Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum Response {
    Initialized {
        parent: ParentId,
    },
    Snapshot {
        parent: ParentId,
        entries: Vec<ReadEntry>,
    },
    Prepared {
        token: Digest,
        input: PreparationInput,
        plan: Plan,
    },
    Finalized {
        transition: AcceptedTransition,
        source_observations: serde_json::Value,
    },
    Committed {
        record: CommitRecord,
    },
    Undone {
        restored: ParentId,
        changes: Vec<validation_core::seeded_wire::Change>,
    },
    Rejected {
        error: KernelDiagnostic,
    },
    MissingContext {
        error: KernelDiagnostic,
    },
    Unsupported {
        error: KernelDiagnostic,
    },
    StaleParent {
        error: KernelDiagnostic,
    },
    OperationalLimit {
        error: String,
    },
    StorageFailure {
        error: String,
    },
    WorkerFailure {
        error: String,
    },
    ProtocolFailure {
        error: String,
    },
    AdapterFailure {
        error: String,
    },
    BackendFailure {
        error: String,
    },
}

#[derive(Debug, Serialize)]
pub struct KernelDiagnostic {
    pub code: u32,
    pub kind: String,
}

impl KernelDiagnostic {
    fn new(error: KernelError) -> Self {
        Self {
            code: error as u32,
            kind: kernel_error_name(error).into(),
        }
    }
}

/// Dispatches one parsed command. A new connection is intentionally opened per
/// invocation; WAL plus immediate write transactions make reopen and
/// two-connection races exercise the persisted state rather than a process cache.
pub fn dispatch(root: &Path, worker: &Path, database: &Path, request: Request) -> Response {
    let mut store = match Store::open(database) {
        Ok(store) => store,
        Err(error) => return storage_response(error),
    };
    match request {
        Request::Init { parent, mut utxos } => {
            let seed = match seed_commitment(&parent, &mut utxos) {
                Ok(seed) => seed,
                Err(error) => {
                    return Response::Rejected {
                        error: KernelDiagnostic {
                            code: 0,
                            kind: error,
                        },
                    };
                }
            };
            match store.initialize(parent, &utxos, seed) {
                Ok(parent) => Response::Initialized { parent },
                Err(error) => storage_response(error),
            }
        }
        Request::Snapshot { view, points } => match store.snapshot(view, &points) {
            Ok(snapshot) => Response::Snapshot {
                parent: snapshot.identity,
                entries: snapshot.entries,
            },
            Err(error) => storage_response(error),
        },
        Request::Prepare { block, package } => prepare(root, worker, &mut store, block, package),
        Request::Finalize { token } => finalize(root, worker, &mut store, token),
        Request::Commit { token } => commit(root, worker, &mut store, token),
        Request::Undo { token } => undo(root, worker, &mut store, token),
    }
}

fn prepare(root: &Path, worker: &Path, store: &mut Store, block: Block, package: u8) -> Response {
    let profiles = match Profiles::load(root) {
        Ok(profiles) => profiles,
        Err(error) => return Response::AdapterFailure { error },
    };
    let package_id = match profiles.package_id(package) {
        Some(identifier) => identifier,
        None => return unsupported(KernelError::Unsupported),
    };
    for transaction in &block.transactions {
        if let Err(error) = backend::validate_projection(transaction) {
            let message = format!("{error:#}");
            if message.starts_with("unsupported seeded transaction version")
                || message.starts_with("unsupported shielded transaction shape")
            {
                return unsupported(KernelError::Unsupported);
            }
            return Response::AdapterFailure {
                error: format!("validating exact Zebra transaction projection: {message}"),
            };
        }
    }
    let snapshot = match store.active_snapshot_for_block(&block) {
        Ok(snapshot) => snapshot,
        Err(error) => return storage_response(error),
    };
    let mut input = PreparationInput {
        snapshot,
        block,
        package,
        profile_id: profiles.profile_id,
        package_id,
        input_id: [0; 32],
    };
    if let Err(error) = seeded_wire::bind_input(&mut input) {
        return Response::ProtocolFailure {
            error: format!("binding canonical seeded input: {error}"),
        };
    }
    let payload = match seeded_wire::encode_preparation(&input) {
        Ok(payload) => payload,
        Err(error) => {
            return Response::ProtocolFailure {
                error: format!("encoding native seeded prepare payload: {error}"),
            };
        }
    };
    let plan = match native_call(
        root,
        worker,
        &input.profile_id,
        seeded_wire::PREPARE,
        &payload,
        seeded_wire::decode_plan,
    ) {
        Ok(plan) => plan,
        Err(error) => return native_response(error),
    };
    let input_bytes = match seeded_wire::encode_preparation(&input) {
        Ok(bytes) => bytes,
        Err(error) => {
            return Response::ProtocolFailure {
                error: format!("encoding canonical prepared input: {error}"),
            };
        }
    };
    let plan_bytes = match seeded_wire::encode_plan(&plan) {
        Ok(bytes) => bytes,
        Err(error) => {
            return Response::ProtocolFailure {
                error: format!("encoding canonical prepared plan: {error}"),
            };
        }
    };
    let token = plan_token(&input_bytes, &plan_bytes);
    match store.store_prepared(token, &input_bytes, &plan_bytes) {
        Ok(()) => Response::Prepared { token, input, plan },
        Err(error) => storage_response(error),
    }
}

fn finalize(root: &Path, worker: &Path, store: &mut Store, token: Digest) -> Response {
    let ticket = match store.prepared_ticket(&token) {
        Ok(ticket) => ticket,
        Err(error) => return storage_response(error),
    };
    if let Some(transition) = ticket.acceptance {
        return finalized_response(&ticket.input, &ticket.plan, transition);
    }
    let results = match backend::execute_jobs(&ticket.input, &ticket.plan) {
        Ok(results) => results,
        Err(error) => {
            return Response::BackendFailure {
                error: format!("executing seeded foreign primitives: {error:#}"),
            };
        }
    };
    let payload = match seeded_wire::finalize_payload(&ticket.input, &ticket.plan, &results) {
        Ok(payload) => payload,
        Err(error) => {
            return Response::ProtocolFailure {
                error: format!("encoding native seeded finalize payload: {error}"),
            };
        }
    };
    let transition = match native_call(
        root,
        worker,
        &ticket.input.profile_id,
        seeded_wire::FINALIZE,
        &payload,
        seeded_wire::decode_transition,
    ) {
        Ok(transition) => transition,
        Err(error) => return native_response(error),
    };
    if transition.plan != ticket.plan || transition.results != results {
        return Response::ProtocolFailure {
            error: "native finalize response does not preserve the stored canonical plan and actual primitive results".into(),
        };
    }
    let acceptance = match seeded_wire::encode_transition(&transition) {
        Ok(bytes) => bytes,
        Err(error) => {
            return Response::ProtocolFailure {
                error: format!("encoding accepted seeded transition: {error}"),
            };
        }
    };
    match store.store_acceptance(&token, &acceptance) {
        Ok(()) => finalized_response(&ticket.input, &ticket.plan, transition),
        Err(error) => storage_response(error),
    }
}

fn finalized_response(
    input: &PreparationInput,
    plan: &Plan,
    transition: AcceptedTransition,
) -> Response {
    match backend::oracle_observations(input, plan) {
        Ok(source_observations) => Response::Finalized {
            transition,
            source_observations,
        },
        Err(error) => Response::AdapterFailure {
            error: format!("observing named public seeded reference helpers: {error:#}"),
        },
    }
}

fn commit(root: &Path, worker: &Path, store: &mut Store, token: Digest) -> Response {
    let result = store.commit(&token, |work| native_commit(root, worker, work));
    match result {
        Ok(record) => Response::Committed { record },
        Err(error) => storage_response(error),
    }
}

fn native_commit(root: &Path, worker: &Path, work: CommitWork) -> Result<CommitRecord, StoreError> {
    let payload =
        seeded_wire::commit_payload(&work.current, &work.input, &work.transition).map_err(|error| {
            StoreError::NativeProtocol(format!("encoding native seeded commit payload: {error}"))
        })?;
    native_call(
        root,
        worker,
        &work.input.profile_id,
        seeded_wire::COMMIT,
        &payload,
        seeded_wire::decode_commit,
    )
    .map_err(native_store_error)
}

fn undo(root: &Path, worker: &Path, store: &mut Store, token: Digest) -> Response {
    let result = store.undo(&token, |current, input, record| {
        let payload = seeded_wire::undo_payload(&current, &input, &record).map_err(|error| {
            StoreError::NativeProtocol(format!("encoding native seeded undo payload: {error}"))
        })?;
        native_call(
            root,
            worker,
            &input.profile_id,
            seeded_wire::UNDO,
            &payload,
            seeded_wire::decode_undo,
        )
        .map_err(native_store_error)
    });
    match result {
        Ok(output) => Response::Undone {
            restored: output.restored,
            changes: output.changes,
        },
        Err(error) => storage_response(error),
    }
}

fn native_store_error(error: NativeFailure) -> StoreError {
    match error {
        NativeFailure::Kernel(error) => StoreError::Kernel(error),
        NativeFailure::Protocol(error) => StoreError::NativeProtocol(error),
        NativeFailure::Worker(error) | NativeFailure::Setup(error) => {
            StoreError::NativeWorker(error)
        }
    }
}

fn storage_response(error: StoreError) -> Response {
    match error {
        StoreError::Kernel(error) => semantic_response(error),
        StoreError::UnknownView => missing_context(KernelError::MissingContext),
        StoreError::TicketConsumed | StoreError::StaleParent => {
            stale_parent(KernelError::StaleParent)
        }
        StoreError::AlreadyInitialized
        | StoreError::TicketMissing
        | StoreError::TicketNotFinalized
        | StoreError::DuplicatePoint
        | StoreError::InvalidSeed(_) => Response::Rejected {
            error: KernelDiagnostic {
                code: 0,
                kind: "invalid_host_request".into(),
            },
        },
        StoreError::OperationalLimit(error) => Response::OperationalLimit { error },
        StoreError::NativeWorker(error) => Response::WorkerFailure { error },
        StoreError::NativeProtocol(error) => Response::ProtocolFailure { error },
        other => Response::StorageFailure {
            error: other.to_string(),
        },
    }
}

fn semantic_response(error: KernelError) -> Response {
    match error {
        KernelError::Unsupported => unsupported(error),
        KernelError::MissingContext => missing_context(error),
        KernelError::StaleParent | KernelError::UndoMismatch => stale_parent(error),
        _ => Response::Rejected {
            error: KernelDiagnostic::new(error),
        },
    }
}

fn unsupported(error: KernelError) -> Response {
    Response::Unsupported {
        error: KernelDiagnostic::new(error),
    }
}

fn missing_context(error: KernelError) -> Response {
    Response::MissingContext {
        error: KernelDiagnostic::new(error),
    }
}

fn stale_parent(error: KernelError) -> Response {
    Response::StaleParent {
        error: KernelDiagnostic::new(error),
    }
}

#[derive(Clone, Copy)]
struct Profiles {
    profile_id: Digest,
    base_package_id: Digest,
    private_package_id: Digest,
}

impl Profiles {
    fn load(root: &Path) -> Result<Self, String> {
        let profile_id = manifest_digest(root, seeded_wire::BASE_PROFILE_PATH)?;
        let private_package_id = manifest_digest(root, seeded_wire::PRIVATE_PROFILE_PATH)?;
        if profile_id != *seeded_wire::BASE_PROFILE_DIGEST || private_package_id != *seeded_wire::PRIVATE_PROFILE_DIGEST
        {
            return Err("seeded manifests differ from the compiled reviewed packages; assemble a new versioned package explicitly".into());
        }
        Ok(Self {
            profile_id,
            base_package_id: profile_id,
            private_package_id,
        })
    }

    fn package_id(self, package: u8) -> Option<Digest> {
        match package {
            0 => Some(self.base_package_id),
            1 => Some(self.private_package_id),
            _ => None,
        }
    }
}

fn manifest_digest(root: &Path, relative: &str) -> Result<Digest, String> {
    let path = root.join(relative);
    let file = File::open(&path).map_err(|error| format!("opening {}: {error}", path.display()))?;
    let cap = u64::try_from(MAX_PROFILE_BYTES)
        .map_err(|_| "profile byte cap does not fit u64".to_owned())?;
    let mut bytes = Vec::new();
    file.take(cap.saturating_add(1))
        .read_to_end(&mut bytes)
        .map_err(|error| format!("reading {}: {error}", path.display()))?;
    if bytes.len() > MAX_PROFILE_BYTES {
        return Err(format!("{} exceeds profile byte cap", path.display()));
    }
    Ok(Sha256::digest(&bytes).into())
}

fn seed_commitment(parent: &ParentId, entries: &mut [ReadEntry]) -> Result<Digest, String> {
    entries.sort_unstable_by(|left, right| left.point.cmp(&right.point));
    seeded_wire::seed_identity(parent, entries)
}

fn plan_token(input: &[u8], plan: &[u8]) -> Digest {
    let mut hash = Sha256::new();
    hash.update(b"zpoon:seeded:plan:v2\0");
    hash.update((input.len() as u64).to_le_bytes());
    hash.update(input);
    hash.update((plan.len() as u64).to_le_bytes());
    hash.update(plan);
    hash.finalize().into()
}

#[derive(Debug)]
enum NativeFailure {
    Kernel(KernelError),
    Worker(String),
    Protocol(String),
    Setup(String),
}

impl fmt::Display for NativeFailure {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Kernel(error) => write!(formatter, "native kernel rejected with {error:?}"),
            Self::Worker(error) => write!(formatter, "supervised worker failure: {error}"),
            Self::Protocol(error) => write!(formatter, "native protocol failure: {error}"),
            Self::Setup(error) => write!(formatter, "native invocation setup failure: {error}"),
        }
    }
}

fn native_response(error: NativeFailure) -> Response {
    match error {
        NativeFailure::Kernel(error) => semantic_response(error),
        NativeFailure::Worker(error) | NativeFailure::Setup(error) => {
            Response::WorkerFailure { error }
        }
        NativeFailure::Protocol(error) => Response::ProtocolFailure { error },
    }
}

fn native_call<T>(
    root: &Path,
    worker: &Path,
    profile: &Digest,
    operation: u32,
    payload: &[u8],
    decode: impl FnOnce(&[u8]) -> Result<T, String>,
) -> Result<T, NativeFailure> {
    let request = seeded_wire::request(profile, operation, payload).map_err(NativeFailure::Protocol)?;
    let directory = tempfile::Builder::new()
        .prefix("zpoon-seeded-v2-native-")
        .tempdir()
        .map_err(|error| {
            NativeFailure::Setup(format!("creating private worker directory: {error}"))
        })?;
    let input = directory.path().join("request.bin");
    let output = directory.path().join("response.bin");
    write_fresh(&input, &request)
        .map_err(|error| NativeFailure::Setup(format!("writing native request: {error:#}")))?;
    let deadline = Instant::now() + Duration::from_secs(10);
    let mut command = Command::new(worker);
    command.arg(&input).arg(&output).current_dir(root);
    let worker_error = |error: validation_core::lifecycle::LifecycleError| {
        NativeFailure::Worker(error.detail())
    };
    let mut child = BoundedChild::spawn(&mut command, deadline, CaptureLimits::combined(65_536))
        .map_err(worker_error)?;
    child.close_stdin();
    let status = loop {
        child.observe().map_err(worker_error)?;
        if output.metadata().is_ok_and(|info| info.len() > seeded_wire::MAX_BYTES as u64) {
            return Err(NativeFailure::Protocol("worker response exceeds file limit".into()));
        }
        if let Some(status) = child.status() {
            break status;
        }
        child.wait_for_activity(false, "seeded-state worker timed out").map_err(worker_error)?;
    };
    child.finish().map_err(worker_error)?;
    if !status.success() {
        return Err(NativeFailure::Worker(format!("worker exited {status}")));
    }
    let file = OpenOptions::new().read(true)
        .custom_flags(libc::O_NONBLOCK | libc::O_NOFOLLOW)
        .open(&output)
        .map_err(|error| NativeFailure::Protocol(format!("opening worker response: {error}")))?;
    if !file.metadata().is_ok_and(|info| info.is_file()) {
        return Err(NativeFailure::Protocol("worker response is not a regular file".into()));
    }
    let mut response = Vec::new();
    file.take((seeded_wire::MAX_BYTES + 1) as u64).read_to_end(&mut response)
        .map_err(|error| NativeFailure::Protocol(format!("reading worker response: {error}")))?;
    if Instant::now() >= deadline {
        return Err(NativeFailure::Worker("deadline expired while reading the worker response".into()));
    }
    if response.len() > seeded_wire::MAX_BYTES {
        return Err(NativeFailure::Protocol("worker response exceeds file limit".into()));
    }
    let (outcome, output) = seeded_wire::response(&response, &request).map_err(NativeFailure::Protocol)?;
    match outcome {
        0 => decode(output).map_err(NativeFailure::Protocol),
        1..=3 => {
            let code: [u8; 4] = output.try_into().map_err(|_| {
                NativeFailure::Protocol("native rejection payload is not a u32".into())
            })?;
            let error =
                KernelError::try_from(u32::from_le_bytes(code)).map_err(NativeFailure::Protocol)?;
            Err(NativeFailure::Kernel(error))
        }
        _ => Err(NativeFailure::Protocol(
            "native response has an unknown outcome".into(),
        )),
    }
}

fn write_fresh(path: &Path, bytes: &[u8]) -> anyhow::Result<()> {
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .with_context(|| format!("creating fresh file {}", path.display()))?;
    file.write_all(bytes)
        .with_context(|| format!("writing {}", path.display()))?;
    file.sync_all()
        .with_context(|| format!("syncing {}", path.display()))
}

fn kernel_error_name(error: KernelError) -> &'static str {
    match error {
        KernelError::InvalidContext => "invalid_context",
        KernelError::Unsupported => "unsupported",
        KernelError::InvalidSnapshot => "invalid_snapshot",
        KernelError::InvalidLayout => "invalid_layout",
        KernelError::DuplicateTransaction => "duplicate_transaction",
        KernelError::MissingContext => "missing_context",
        KernelError::MissingUtxo => "missing_utxo",
        KernelError::DuplicateSpend => "duplicate_spend",
        KernelError::OutputCollision => "output_collision",
        KernelError::ImmatureCoinbase => "immature_coinbase",
        KernelError::UnshieldedCoinbase => "unshielded_coinbase",
        KernelError::AmountRange => "amount_range",
        KernelError::NegativeFee => "negative_fee",
        KernelError::CoinbaseReward => "coinbase_reward",
        KernelError::InvalidTiming => "invalid_timing",
        KernelError::PlanMismatch => "plan_mismatch",
        KernelError::MissingResult => "missing_result",
        KernelError::DuplicateResult => "duplicate_result",
        KernelError::UnexpectedResult => "unexpected_result",
        KernelError::PrimitiveFailed => "primitive_failed",
        KernelError::StaleParent => "stale_parent",
        KernelError::GenerationOverflow => "generation_overflow",
        KernelError::UndoMismatch => "undo_mismatch",
    }
}
