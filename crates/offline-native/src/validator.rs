//! Offline two-phase offline validation host.
//!
//! The host performs the native parsing and trusted-seed boundary once, lets the persistent Lean
//! worker prepare its retained certified input, binds only the returned transparent contexts, and
//! then supplies real primitive receipts for finalization. It never invokes the source/reference
//! validator for a candidate.

use std::{path::PathBuf, time::Duration};

use serde::{Deserialize, Serialize};
use validation_core::offline::types::{
    Hash32, OfflineParentHeaderDto, OfflineParentId, OfflinePoolStateDto, OfflinePrimitiveError, OfflinePrimitiveErrorCode,
    OfflinePrimitiveInput, OfflinePrimitiveOutput, OfflinePrimitiveRequest, OfflinePrimitiveResult, OfflinePrimitiveStage,
    OfflineSeedDto, OfflineStateDto,
};
use zebra_chain::{block::Height, parameters::NetworkUpgrade};

use crate::{
    primitives::CanonicalOfflineInput,
    profile,
    worker::{WorkerFinish, WorkerSession, WorkerSessionError, WORKER_SCHEMA_VERSION},
};

const DEFAULT_WORKER_TIMEOUT: Duration = Duration::from_secs(120);

/// One offline candidate validator bound to an explicit offline Lean worker executable.
#[derive(Clone, Debug)]
pub struct OfflineValidator {
    worker: PathBuf,
    timeout: Duration,
}

impl OfflineValidator {
    /// Creates a validator using the production timeout for both protocol phases and clean exit.
    pub fn new(worker: impl Into<PathBuf>) -> Self {
        Self {
            worker: worker.into(),
            timeout: DEFAULT_WORKER_TIMEOUT,
        }
    }

    /// Creates a validator with one explicit nonzero supervision timeout.
    pub fn with_timeout(worker: impl Into<PathBuf>, timeout: Duration) -> Self {
        Self {
            worker: worker.into(),
            timeout,
        }
    }

    /// Starts the same bounded worker transport used by [`Self::validate`].
    ///
    /// Qualification protocol controls use this concrete session rather than maintaining an
    /// independent blocking supervisor.
    pub fn start_worker_session(&self) -> Result<WorkerSession, WorkerSessionError> {
        WorkerSession::start(&self.worker, self.timeout)
    }

    /// Validates raw candidate bytes relative to one explicitly declared-trusted seed.
    ///
    /// Every possible result is serializable. In particular, an operational failure is distinct
    /// from a completed Lean or native consensus rejection, and source/reference validation is
    /// never part of this path.
    pub fn validate(
        &self,
        raw_block: Vec<u8>,
        seed: OfflineSeedDto,
        received_at: u64,
    ) -> OfflineValidationOutcome {
        if self.timeout.is_zero() {
            return OfflineValidationOutcome::Operational {
                failure: OfflineOperationalFailure {
                    class: OfflineOperationalClass::Configuration,
                    detail: "worker timeout must be nonzero".to_owned(),
                    input: None,
                },
            };
        }

        let canonical = match CanonicalOfflineInput::from_raw(raw_block, seed) {
            Ok(canonical) => canonical,
            Err(error) => {
                let class = if error.code == OfflinePrimitiveErrorCode::Unsupported
                    && error.stage == OfflinePrimitiveStage::TransparentScripts
                {
                    OfflineOperationalClass::SourcePanicDomain
                } else {
                    OfflineOperationalClass::InputBoundary
                };
                return OfflineValidationOutcome::Operational {
                    failure: OfflineOperationalFailure {
                        class,
                        detail: primitive_detail(&error),
                        input: None,
                    },
                };
            }
        };

        let mut worker = match self.start_worker_session() {
            Ok(worker) => worker,
            Err(error) => {
                return operational(
                    OfflineOperationalClass::Worker,
                    error.detail(),
                    Some(canonical.into_input()),
                );
            }
        };

        let prepare = PrepareRequest {
            schema_version: WORKER_SCHEMA_VERSION,
            command: WorkerCommand::Prepare,
            input: canonical.input(),
            received_at,
        };
        if let Err(error) = worker.send_json(&prepare) {
            let detail = abort_worker(worker, error);
            return operational(
                OfflineOperationalClass::Worker,
                detail,
                Some(canonical.into_input()),
            );
        }
        let response = match worker.receive_frame() {
            Ok(response) => response,
            Err(error) => {
                let detail = abort_worker(worker, error);
                return operational(
                    OfflineOperationalClass::Worker,
                    detail,
                    Some(canonical.into_input()),
                );
            }
        };
        let response = match decode_response(response) {
            Ok(response) => response,
            Err(detail) => {
                let _ = worker.abort();
                return operational(
                    OfflineOperationalClass::Protocol,
                    detail,
                    Some(canonical.into_input()),
                );
            }
        };

        let WorkerResponse::Prepared {
            schema_version,
            jobs,
            transparent_spends,
        } = response
        else {
            return self.finish_prepare_failure(worker, canonical, response);
        };
        if let Err(detail) = verify_schema(schema_version) {
            let _ = worker.abort();
            return operational(
                OfflineOperationalClass::Protocol,
                detail,
                Some(canonical.into_input()),
            );
        }

        let prepared = match canonical.bind_transparent_contexts(transparent_spends) {
            Ok(prepared) => prepared,
            Err(error) => {
                let _ = worker.abort();
                return OfflineValidationOutcome::IncompleteContext {
                    failure: OfflineWorkerFailure {
                        stage: OfflineWorkerStage::LeanPrepare,
                        reason: primitive_detail(&error),
                        input: None,
                    },
                };
            }
        };
        let mut results = Vec::with_capacity(jobs.len());
        for request in &jobs {
            match prepared.execute(request) {
                Ok(result) => results.push(result),
                Err(error) => match native_failure_route(&error) {
                    NativeFailureRoute::Rejected => {
                        let _ = worker.abort();
                        return OfflineValidationOutcome::Rejected {
                            rejection: OfflineRejectedValidation {
                                input: prepared.into_input(),
                                jobs,
                                results,
                                source: OfflineRejectionSource::Primitive { error },
                            },
                        };
                    }
                    NativeFailureRoute::IncompleteContext => {
                        let _ = worker.abort();
                        return OfflineValidationOutcome::IncompleteContext {
                            failure: OfflineWorkerFailure {
                                stage: OfflineWorkerStage::LeanPrepare,
                                reason: primitive_detail(&error),
                                input: Some(prepared.into_input()),
                            },
                        };
                    }
                    NativeFailureRoute::Operational => {
                        let _ = worker.abort();
                        return operational(
                            OfflineOperationalClass::NativeBackend,
                            primitive_detail(&error),
                            Some(prepared.into_input()),
                        );
                    }
                },
            }
        }

        let finalize = FinalizeRequest {
            schema_version: WORKER_SCHEMA_VERSION,
            command: WorkerCommand::Finalize,
            results: &results,
        };
        if let Err(error) = worker.send_json(&finalize) {
            let detail = abort_worker(worker, error);
            return operational(
                OfflineOperationalClass::Worker,
                detail,
                Some(prepared.into_input()),
            );
        }
        let response = match worker.receive_frame() {
            Ok(response) => response,
            Err(error) => {
                let detail = abort_worker(worker, error);
                return operational(
                    OfflineOperationalClass::Worker,
                    detail,
                    Some(prepared.into_input()),
                );
            }
        };
        let response = match decode_response(response) {
            Ok(response) => response,
            Err(detail) => {
                let _ = worker.abort();
                return operational(
                    OfflineOperationalClass::Protocol,
                    detail,
                    Some(prepared.into_input()),
                );
            }
        };

        match response {
            WorkerResponse::Accepted {
                schema_version,
                block_id,
                height,
                state,
            } => {
                if let Err(detail) = verify_schema(schema_version) {
                    let _ = worker.abort();
                    return operational(
                        OfflineOperationalClass::Protocol,
                        detail,
                        Some(prepared.into_input()),
                    );
                }
                let state = match normalize_accepted_state(
                    prepared.input(),
                    &results,
                    block_id,
                    height,
                    state,
                ) {
                    Ok(state) => state,
                    Err(detail) => {
                        let _ = worker.abort();
                        return operational(
                            OfflineOperationalClass::Protocol,
                            detail,
                            Some(prepared.into_input()),
                        );
                    }
                };
                let input = prepared.into_input();
                if let Err(detail) = finish_worker(worker, true, 2) {
                    return operational(OfflineOperationalClass::Worker, detail, Some(input));
                }
                OfflineValidationOutcome::Accepted {
                    accepted: OfflineAcceptedValidation {
                        input,
                        jobs,
                        results,
                        block_id,
                        height,
                        state,
                    },
                }
            }
            failure => {
                self.finish_finalize_failure(worker, prepared.into_input(), jobs, results, failure)
            }
        }
    }

    fn finish_prepare_failure(
        &self,
        worker: WorkerSession,
        canonical: CanonicalOfflineInput,
        response: WorkerResponse,
    ) -> OfflineValidationOutcome {
        let input = canonical.into_input();
        let expected_success = !matches!(&response, WorkerResponse::AdapterFailure { .. });
        let outcome = match classify_failure(response, OfflineWorkerStage::LeanPrepare, input) {
            Ok(outcome) => outcome,
            Err(detail) => {
                let _ = worker.abort();
                return operational(OfflineOperationalClass::Protocol, detail, None);
            }
        };
        if let Err(detail) = finish_worker(worker, expected_success, 1) {
            return operational(OfflineOperationalClass::Worker, detail, None);
        }
        outcome
    }

    fn finish_finalize_failure(
        &self,
        worker: WorkerSession,
        input: OfflinePrimitiveInput,
        jobs: Vec<OfflinePrimitiveRequest>,
        results: Vec<OfflinePrimitiveResult>,
        response: WorkerResponse,
    ) -> OfflineValidationOutcome {
        let expected_success = !matches!(&response, WorkerResponse::AdapterFailure { .. });
        let outcome = match response {
            WorkerResponse::Rejected {
                schema_version,
                stage,
                reason_code,
            } => {
                if let Err(detail) =
                    verify_failure(schema_version, stage, OfflineWorkerStage::LeanFinalize)
                {
                    let _ = worker.abort();
                    return operational(OfflineOperationalClass::Protocol, detail, Some(input));
                }
                OfflineValidationOutcome::Rejected {
                    rejection: OfflineRejectedValidation {
                        input,
                        jobs,
                        results,
                        source: OfflineRejectionSource::Lean { stage, reason_code },
                    },
                }
            }
            WorkerResponse::IncompleteContext {
                schema_version,
                reason,
            } => match verify_schema(schema_version) {
                Ok(()) => OfflineValidationOutcome::IncompleteContext {
                    failure: OfflineWorkerFailure {
                        stage: OfflineWorkerStage::LeanFinalize,
                        reason,
                        input: Some(input),
                    },
                },
                Err(detail) => {
                    let _ = worker.abort();
                    return operational(OfflineOperationalClass::Protocol, detail, Some(input));
                }
            },
            WorkerResponse::UnsupportedProfileOrEra {
                schema_version,
                reason,
            } => match verify_schema(schema_version) {
                Ok(()) => OfflineValidationOutcome::UnsupportedProfileOrEra {
                    failure: OfflineWorkerFailure {
                        stage: OfflineWorkerStage::LeanFinalize,
                        reason,
                        input: Some(input),
                    },
                },
                Err(detail) => {
                    let _ = worker.abort();
                    return operational(OfflineOperationalClass::Protocol, detail, Some(input));
                }
            },
            WorkerResponse::AdapterFailure {
                schema_version,
                stage,
                reason,
            } => match stage.map_or_else(
                || verify_schema(schema_version),
                |stage| verify_failure(schema_version, stage, OfflineWorkerStage::LeanFinalize),
            ) {
                Ok(()) => OfflineValidationOutcome::Operational {
                    failure: OfflineOperationalFailure {
                        class: OfflineOperationalClass::WorkerAdapter,
                        detail: reason,
                        input: Some(input),
                    },
                },
                Err(detail) => {
                    let _ = worker.abort();
                    return operational(OfflineOperationalClass::Protocol, detail, Some(input));
                }
            },
            _ => {
                let _ = worker.abort();
                return operational(
                    OfflineOperationalClass::Protocol,
                    "worker sent a prepare-only or duplicate terminal phase after finalize"
                        .to_owned(),
                    Some(input),
                );
            }
        };
        if let Err(detail) = finish_worker(worker, expected_success, 2) {
            return operational(OfflineOperationalClass::Worker, detail, None);
        }
        outcome
    }
}

fn abort_worker(worker: WorkerSession, error: WorkerSessionError) -> String {
    let detail = error.detail();
    let cleanup = worker.abort();
    match cleanup.transport_error {
        Some(cleanup_error) if cleanup_error.detail() != detail => {
            format!("{detail}; bounded cleanup: {}", cleanup_error.detail())
        }
        _ => detail,
    }
}

fn finish_worker(
    worker: WorkerSession,
    expected_success: bool,
    expected_frame_count: usize,
) -> Result<(), String> {
    let WorkerFinish {
        observation,
        transport_error,
        aborted,
    } = worker.finish();
    if let Some(error) = transport_error {
        return Err(error.detail());
    }
    if aborted {
        return Err("worker transport was aborted before terminal observation".to_owned());
    }
    if observation.frames.len() != expected_frame_count {
        return Err(format!(
            "worker wrote {} protocol responses; expected {expected_frame_count}",
            observation.frames.len()
        ));
    }
    if observation.exited_successfully() != expected_success {
        let expected = if expected_success {
            "success"
        } else {
            "failure"
        };
        return Err(format!(
            "worker exited code={:?} signal={:?}; expected {expected} after terminal response",
            observation.exit_code, observation.signal
        ));
    }
    Ok(())
}

/// Full evidence retained after a successful two-phase acceptance.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct OfflineAcceptedValidation {
    /// Exact raw/projection/seed/context input bound to the worker and every native receipt.
    pub input: OfflinePrimitiveInput,
    /// Kernel-issued required jobs in their returned order.
    pub jobs: Vec<OfflinePrimitiveRequest>,
    /// Native real-primitive evidence in exactly the submitted finalize order.
    pub results: Vec<OfflinePrimitiveResult>,
    /// Accepted candidate block identity from Lean finalization.
    pub block_id: Hash32,
    /// Accepted candidate height from Lean finalization.
    pub height: u32,
    /// Normalized full next state derived by Lean and bound to the accepted receipts.
    pub state: OfflineStateDto,
}

/// A completed modeled rejection and all work successfully completed before it.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct OfflineRejectedValidation {
    pub input: OfflinePrimitiveInput,
    pub jobs: Vec<OfflinePrimitiveRequest>,
    pub results: Vec<OfflinePrimitiveResult>,
    pub source: OfflineRejectionSource,
}

/// The component that completed a consensus rejection.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "source", rename_all = "snake_case")]
pub enum OfflineRejectionSource {
    Lean {
        stage: OfflineWorkerStage,
        reason_code: OfflineLeanReasonCode,
    },
    Primitive {
        error: OfflinePrimitiveError,
    },
}

/// A completed worker phase that does not claim candidate validity or invalidity.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct OfflineWorkerFailure {
    pub stage: OfflineWorkerStage,
    pub reason: String,
    /// Present once context binding or primitive preparation had a complete offline DTO.
    pub input: Option<OfflinePrimitiveInput>,
}

/// Operational host/worker failure outside consensus classification.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct OfflineOperationalFailure {
    pub class: OfflineOperationalClass,
    pub detail: String,
    pub input: Option<OfflinePrimitiveInput>,
}

/// Serializable classification for failures which must never be mistaken for a rejection.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum OfflineOperationalClass {
    Configuration,
    InputBoundary,
    Worker,
    WorkerAdapter,
    Protocol,
    NativeBackend,
    SourcePanicDomain,
}

/// Exact modeled worker stage.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum OfflineWorkerStage {
    LeanPrepare,
    LeanFinalize,
}

/// Finite schema-2 Lean consensus-rejection vocabulary.
///
/// This is intentionally deserialized directly from `reason_code`; a free-text diagnostic cannot
/// become a completed consensus rejection.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum OfflineLeanReasonCode {
    BlockShape,
    AmountRange,
    HeaderShape,
    HeaderArithmetic,
    HeaderWork,
    HeaderPow,
    SnapshotMissingUtxo,
    SnapshotInvalidInput,
    SnapshotDuplicateSpend,
    SnapshotInvalidOrigin,
    SnapshotEarlySpend,
    SnapshotAmountRange,
    SnapshotOutputIndex,
    SnapshotNegativeFee,
    StateShape,
    StateCoinbase,
    StateOrdinaryInput,
    StateTiming,
    StateUnknownAnchor,
    StateDuplicateNullifier,
    StateAmountRange,
    StateTransparentMissingUtxo,
    StateTransparentInvalidInput,
    StateTransparentDuplicateSpend,
    StateTransparentInvalidOrigin,
    StateTransparentEarlySpend,
    StateTransparentAmountRange,
    StateTransparentOutputIndex,
    StateTransparentNegativeFee,
    InvalidCommitment,
    SigopsLimit,
}

/// A normalized, serializable outcome for one candidate.
#[allow(
    clippy::large_enum_variant,
    reason = "Keep accepted and rejected block data inline without a per-block boxing allocation."
)]
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum OfflineValidationOutcome {
    Accepted { accepted: OfflineAcceptedValidation },
    Rejected { rejection: OfflineRejectedValidation },
    IncompleteContext { failure: OfflineWorkerFailure },
    UnsupportedProfileOrEra { failure: OfflineWorkerFailure },
    Operational { failure: OfflineOperationalFailure },
}

#[derive(Serialize)]
struct PrepareRequest<'a> {
    schema_version: u32,
    command: WorkerCommand,
    input: &'a OfflinePrimitiveInput,
    received_at: u64,
}

#[derive(Serialize)]
struct FinalizeRequest<'a> {
    schema_version: u32,
    command: WorkerCommand,
    results: &'a [OfflinePrimitiveResult],
}

#[derive(Clone, Copy, Serialize)]
#[serde(rename_all = "snake_case")]
enum WorkerCommand {
    Prepare,
    Finalize,
}

#[allow(
    clippy::large_enum_variant,
    reason = "Deserialize the accepted state inline without allocating a temporary box."
)]
#[derive(Debug, Deserialize)]
#[serde(tag = "phase", rename_all = "snake_case", deny_unknown_fields)]
enum WorkerResponse {
    Prepared {
        schema_version: u32,
        jobs: Vec<OfflinePrimitiveRequest>,
        transparent_spends: Vec<validation_core::offline::types::OfflineTransparentSpendContextDto>,
    },
    Rejected {
        schema_version: u32,
        stage: OfflineWorkerStage,
        reason_code: OfflineLeanReasonCode,
    },
    IncompleteContext {
        schema_version: u32,
        reason: String,
    },
    UnsupportedProfileOrEra {
        schema_version: u32,
        reason: String,
    },
    AdapterFailure {
        schema_version: u32,
        #[serde(default)]
        stage: Option<OfflineWorkerStage>,
        reason: String,
    },
    Accepted {
        schema_version: u32,
        block_id: Hash32,
        height: u32,
        state: OfflineStateDto,
    },
}

fn decode_response(bytes: &[u8]) -> Result<WorkerResponse, String> {
    serde_json::from_slice(bytes).map_err(|error| format!("decoding worker response: {error}"))
}

fn verify_schema(schema_version: u32) -> Result<(), String> {
    if schema_version == WORKER_SCHEMA_VERSION {
        Ok(())
    } else {
        Err(format!(
            "worker schema version {schema_version} does not match required {WORKER_SCHEMA_VERSION}"
        ))
    }
}

fn verify_failure(
    schema_version: u32,
    stage: OfflineWorkerStage,
    expected_stage: OfflineWorkerStage,
) -> Result<(), String> {
    verify_schema(schema_version)?;
    if stage == expected_stage {
        Ok(())
    } else {
        Err(format!(
            "worker failure stage {stage:?} did not match expected {expected_stage:?}"
        ))
    }
}

fn classify_failure(
    response: WorkerResponse,
    expected_stage: OfflineWorkerStage,
    input: OfflinePrimitiveInput,
) -> Result<OfflineValidationOutcome, String> {
    match response {
        WorkerResponse::Rejected {
            schema_version,
            stage,
            reason_code,
        } => {
            verify_failure(schema_version, stage, expected_stage)?;
            Ok(OfflineValidationOutcome::Rejected {
                rejection: OfflineRejectedValidation {
                    input,
                    jobs: Vec::new(),
                    results: Vec::new(),
                    source: OfflineRejectionSource::Lean { stage, reason_code },
                },
            })
        }
        WorkerResponse::IncompleteContext {
            schema_version,
            reason,
        } => {
            verify_schema(schema_version)?;
            if source_panic_domain_reason(&reason) {
                return Ok(operational(
                    OfflineOperationalClass::SourcePanicDomain,
                    format!("Lean reported unsupported Zebra source-panic domain: {reason}"),
                    Some(input),
                ));
            }
            Ok(OfflineValidationOutcome::IncompleteContext {
                failure: OfflineWorkerFailure {
                    stage: expected_stage,
                    reason,
                    input: Some(input),
                },
            })
        }
        WorkerResponse::UnsupportedProfileOrEra {
            schema_version,
            reason,
        } => {
            verify_schema(schema_version)?;
            Ok(OfflineValidationOutcome::UnsupportedProfileOrEra {
                failure: OfflineWorkerFailure {
                    stage: expected_stage,
                    reason,
                    input: Some(input),
                },
            })
        }
        WorkerResponse::AdapterFailure {
            schema_version,
            stage,
            reason,
        } => {
            if let Some(stage) = stage {
                verify_failure(schema_version, stage, expected_stage)?;
            } else {
                verify_schema(schema_version)?;
            }
            Ok(OfflineValidationOutcome::Operational {
                failure: OfflineOperationalFailure {
                    class: OfflineOperationalClass::WorkerAdapter,
                    detail: reason,
                    input: Some(input),
                },
            })
        }
        _ => {
            Err("worker sent a non-terminal phase where a terminal failure was required".to_owned())
        }
    }
}

fn operational(
    class: OfflineOperationalClass,
    detail: String,
    input: Option<OfflinePrimitiveInput>,
) -> OfflineValidationOutcome {
    OfflineValidationOutcome::Operational {
        failure: OfflineOperationalFailure {
            class,
            detail,
            input,
        },
    }
}

fn primitive_detail(error: &OfflinePrimitiveError) -> String {
    format!(
        "native primitive {:?}/{:?}: {}",
        error.stage, error.code, error.detail
    )
}

fn source_panic_domain_reason(reason: &str) -> bool {
    reason == "snapshot.sourceDomain" || reason.ends_with(".sourceDomain")
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum NativeFailureRoute {
    Rejected,
    IncompleteContext,
    Operational,
}

fn native_failure_route(error: &OfflinePrimitiveError) -> NativeFailureRoute {
    if is_native_rejection(error) {
        NativeFailureRoute::Rejected
    } else if error.code == OfflinePrimitiveErrorCode::PreviousOutput {
        NativeFailureRoute::IncompleteContext
    } else {
        NativeFailureRoute::Operational
    }
}

fn is_native_rejection(error: &OfflinePrimitiveError) -> bool {
    match error.code {
        // Infrastructure and FFI failures are operational even when a fixture expects a
        // rejection; no backend detail is a consensus decision.
        OfflinePrimitiveErrorCode::Backend => false,
        OfflinePrimitiveErrorCode::Script
        | OfflinePrimitiveErrorCode::Sigops
        | OfflinePrimitiveErrorCode::Proof
        | OfflinePrimitiveErrorCode::Signature
        | OfflinePrimitiveErrorCode::Cryptographic
        | OfflinePrimitiveErrorCode::Coinbase
        | OfflinePrimitiveErrorCode::Tree
        | OfflinePrimitiveErrorCode::History
        | OfflinePrimitiveErrorCode::Commitment => true,
        _ => false,
    }
}

fn normalize_accepted_state(
    input: &OfflinePrimitiveInput,
    results: &[OfflinePrimitiveResult],
    block_id: Hash32,
    height: u32,
    mut state: OfflineStateDto,
) -> Result<OfflineStateDto, String> {
    let expected_height = input
        .seed
        .state
        .parent
        .height
        .checked_add(1)
        .ok_or_else(|| "candidate height overflowed while checking accepted state".to_owned())?;
    if block_id != input.block.block_hash || height != expected_height {
        return Err(
            "accepted worker identity does not bind the prepared raw block and parent height"
                .to_owned(),
        );
    }

    let sapling_note = note_receipt(results, validation_core::offline::types::OfflineShieldedPool::Sapling)?;
    let orchard_note = note_receipt(results, validation_core::offline::types::OfflineShieldedPool::Orchard)?;
    let ironwood_note = note_receipt(
        results,
        validation_core::offline::types::OfflineShieldedPool::Ironwood,
    )?;
    let history = history_receipt(results)?;
    let expected_parent = OfflineParentId {
        block_hash: block_id,
        height,
        time: input.block.header.time,
        sapling_root: sapling_note.root,
        orchard_root: orchard_note.root,
        ironwood_root: ironwood_note.root,
        history_root: Some(history.root),
    };
    if state.parent != expected_parent {
        return Err(
            "accepted state parent does not bind candidate and native note/history receipts"
                .to_owned(),
        );
    }
    if state.history.format != history.format
        || state.history.cache != history.cache
        || state.history.size != history.size
        || state.history.current_height != Some(history.current_height)
        || state.history.root != Some(history.root)
    {
        return Err("accepted state history does not equal the native history receipt".to_owned());
    }

    check_note_receipt(&state.sapling, sapling_note, "Sapling")?;
    check_note_receipt(&state.orchard, orchard_note, "Orchard")?;
    check_note_receipt(&state.ironwood, ironwood_note, "Ironwood")?;
    if state.sapling.value_balance_zat != state.chain_value_pools.sapling_zat
        || state.orchard.value_balance_zat != state.chain_value_pools.orchard_zat
        || state.ironwood.value_balance_zat != state.chain_value_pools.ironwood_zat
        || state.nsm.reissuance_deployment_height != u32::from(profile::NSM_REISSUANCE_HEIGHT)
    {
        return Err(
            "accepted state value-pool or NSM fields are internally inconsistent".to_owned(),
        );
    }

    let next_candidate_height = height.checked_add(1).ok_or_else(|| {
        "next candidate height overflowed while checking header context".to_owned()
    })?;
    let span = NetworkUpgrade::averaging_window_for_height(
        profile::network(),
        Height(next_candidate_height),
    )
    .checked_add(11)
    .ok_or_else(|| {
        "configured difficulty span overflowed while checking accepted state".to_owned()
    })?;
    let context_len = usize::try_from(next_candidate_height)
        .map_err(|_| "next candidate height does not fit usize".to_owned())?
        .min(span);
    let parent_header = OfflineParentHeaderDto {
        height,
        time: input.block.header.time,
        difficulty_bits: input.block.header.difficulty_bits,
        block_hash: block_id,
        previous_block_hash: input.block.header.previous_block_hash,
        nsm_value_balance_zat: state.nsm.value_balance_zat,
    };
    if state.header_context.parents.len() != context_len
        || !std::iter::once(&parent_header)
            .chain(input.seed.state.header_context.parents.iter())
            .take(context_len)
            .eq(state.header_context.parents.iter())
    {
        return Err(
            "accepted state header context does not preserve source newest-first ordering"
                .to_owned(),
        );
    }
    crate::projection::canonicalize_state(&mut state);
    Ok(state)
}

fn note_receipt(
    results: &[OfflinePrimitiveResult],
    pool: validation_core::offline::types::OfflineShieldedPool,
) -> Result<NoteReceipt<'_>, String> {
    let mut receipt = None;
    for result in results {
        if let OfflinePrimitiveOutput::NoteCommitment {
            pool: actual_pool,
            format,
            frontier,
            leaf_count,
            root,
            ..
        } = &result.output
        {
            if *actual_pool != pool {
                continue;
            }
            if receipt
                .replace(NoteReceipt {
                    format,
                    frontier,
                    leaf_count: *leaf_count,
                    root: *root,
                })
                .is_some()
            {
                return Err("accepted results contain duplicate note-append receipts".to_owned());
            }
        }
    }
    receipt.ok_or_else(|| "accepted results omit a required note-append receipt".to_owned())
}

struct NoteReceipt<'a> {
    format: &'a str,
    frontier: &'a [u8],
    leaf_count: u64,
    root: Hash32,
}

fn history_receipt(results: &[OfflinePrimitiveResult]) -> Result<HistoryReceipt<'_>, String> {
    let mut receipt = None;
    for result in results {
        if let OfflinePrimitiveOutput::History {
            format,
            cache,
            size,
            current_height,
            root,
        } = &result.output
        {
            if receipt
                .replace(HistoryReceipt {
                    format,
                    cache,
                    size: *size,
                    current_height: *current_height,
                    root: *root,
                })
                .is_some()
            {
                return Err("accepted results contain duplicate history receipts".to_owned());
            }
        }
    }
    receipt.ok_or_else(|| "accepted results omit the required history receipt".to_owned())
}

struct HistoryReceipt<'a> {
    format: &'a str,
    cache: &'a [u8],
    size: u32,
    current_height: u32,
    root: Hash32,
}

fn check_note_receipt(
    actual: &OfflinePoolStateDto,
    note_tree: NoteReceipt<'_>,
    pool_name: &str,
) -> Result<(), String> {
    if actual.note_tree.format != note_tree.format
        || actual.note_tree.frontier != note_tree.frontier
        || actual.note_tree.leaf_count != note_tree.leaf_count
        || actual.note_tree.root != note_tree.root
    {
        return Err(format!(
            "accepted {pool_name} frontier does not equal its native receipt"
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn typed_backend_error_stays_operational_while_script_invalid_rejects() {
        let backend = OfflinePrimitiveError::new(
            OfflinePrimitiveStage::TransparentScripts,
            OfflinePrimitiveErrorCode::Backend,
            "injected verifier infrastructure failure",
        );
        let script_invalid = OfflinePrimitiveError::new(
            OfflinePrimitiveStage::TransparentScripts,
            OfflinePrimitiveErrorCode::Script,
            "genuine ScriptInvalid classification",
        );
        assert_eq!(
            native_failure_route(&backend),
            NativeFailureRoute::Operational,
            "backend error must produce the public operational branch"
        );
        assert_eq!(
            native_failure_route(&script_invalid),
            NativeFailureRoute::Rejected,
            "typed ScriptInvalid must produce the public rejection branch"
        );
    }
}
