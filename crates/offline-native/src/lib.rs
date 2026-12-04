//! offline native primitive validation, fixture construction, and offline host orchestration.
//!
//! The production validator keeps source/reference validation outside the candidate decision
//! path. It projects exact raw bytes once, obtains the Lean two-phase decision over a persistent
//! worker, and attaches only genuine native primitive receipts before accepting a full next state.
//! Bootstrap seeds remain explicitly declared trusted and unauthenticated.

mod frontier;

pub mod primitives;
pub mod profile;
pub mod projection;
pub mod reference;
pub mod validator;
pub mod worker;

#[cfg(feature = "fixture-factory")]
pub mod factory;

pub use profile::{network, profile_binding, ProfileError, PROFILE_ID};
pub use reference::{
    parse_block, CandidateOutcome, NativeReference, ReferenceError, SeedPrefix, SeedProvenance,
    SourceRejection, SourceRejectionFamily, SourceRejectionPrecision, SourceStage, StateEffects,
    ValidationReport,
};

pub use validation_core::offline::types::OfflineSeedDto;

pub use primitives::{CanonicalOfflineInput, PreparedOfflineInput};
pub use projection::{
    project_block, project_historical_block, project_parsed_block, project_transaction, sha256,
    ProjectionError,
};
pub use validator::{
    OfflineAcceptedValidation, OfflineLeanReasonCode, OfflineOperationalClass, OfflineOperationalFailure,
    OfflineRejectedValidation, OfflineRejectionSource, OfflineValidationOutcome, OfflineValidator, OfflineWorkerFailure,
    OfflineWorkerStage,
};
pub use worker::{
    WorkerFinish, WorkerObservation, WorkerSession, WorkerSessionError, WORKER_SCHEMA_VERSION,
};

#[cfg(feature = "fixture-factory")]
pub use factory::{
    CandidateFixtureContext, FixtureError, FixtureExpectation, FixtureFactory, FixtureScope,
    FixtureSuite, FullBlockFixture,
};
