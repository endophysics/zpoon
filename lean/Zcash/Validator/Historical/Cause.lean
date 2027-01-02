module

public import Zcash.Validator.Outcome
public import Zcash.Chain.Historical.SelectionExec
public import Zcash.Validation.Historical.LocalHeader

@[expose] public section

namespace Zcash.Validator.Historical

open Zcash.Chain.Historical Zcash.Validation.Historical

inductive Error where
  | malformed (provenance : Outcome.Representation) (detail : String)
  | wire (cause : Zcash.Block.Supported.Error)
  | genesis (error : LocalHeader.Error)
  | unsupported (cause : Outcome.Unsupported) (detail : String)
  | deferred (cause : Outcome.Deferred)
  | quota (cause : Outcome.Quota)
  | rejected (cause : Branch.Failure)
  | operational (cause : Outcome.Operational) (detail : String)
  | selection (cause : Outcome.Context)
  | stale | closed

/-- The selected component, not a phase inferred from its diagnostic text. -/
inductive Component where
  | reception | prepare | header | commitment | script | joinSplit | sapling | action | recovery
  | finalize | context | operational
  deriving Repr, DecidableEq

def Component.code : Component → String
  | .reception => "receive" | .prepare => "prepare" | .header => "header"
  | .commitment => "commitment" | .script => "script" | .joinSplit => "joinsplit"
  | .sapling => "sapling" | .action => "action" | .recovery => "recovery"
  | .finalize => "finalize" | .context => "context" | .operational => "operational"

/-- Indices into the original block and the selected component's inventory.
In particular a Binding signature has no Spend index. -/
structure Site where
  stage : Component
  txIndex : Option Nat := none
  itemIndex : Option Nat := none
  deriving Repr, DecidableEq

def Site.ofWire (stage : Component) : Zcash.Block.Supported.Error → Site
  | .transaction tx _ => ⟨stage, some tx, none⟩
  | _ => {stage}

def branchSite : Branch.Failure → Site
  | .wire e => Site.ofWire .reception e
  | .prepare (.staged (.projection (.wire e)))
  | .prepare (.commitments (.projection (.wire e))) => Site.ofWire .prepare e
  | .prepare (.staged (.projection (.outputOrdinalRange tx)))
  | .prepare (.staged (.projection (.v5Admission tx _)))
  | .prepare (.staged (.projection (.v6Admission tx _)))
  | .prepare (.commitments (.projection (.outputOrdinalRange tx)))
  | .prepare (.commitments (.projection (.v5Admission tx _)))
  | .prepare (.commitments (.projection (.v6Admission tx _)))
  | .prepare (.staged (.v5Resource tx)) | .prepare (.staged (.v6Resource tx)) => ⟨.prepare, some tx, none⟩
  | .localHeader _ | .prepare (.prepare (.rejected _ .headerVersion))
  | .prepare (.prepare (.rejected _ .headerTime)) | .prepare (.prepare (.rejected _ .difficulty))
  | .prepare (.prepare (.rejected _ .pow)) => {stage := .header}
  | .prepare .transactionRoot | .prepare .headerCommitment => {stage := .commitment}
  | .prepare _ => {stage := .prepare}
  | .finish (.scriptExecution (.script tx ix _)) => ⟨.script, some tx, some ix⟩
  | .finish (.scriptExecution _) => {stage := .script}
  | .finish (.joinSplitInputs (.localSignatureUnsupported tx))
  | .finish (.joinSplitInputs (.localSignatureInvalid tx ..))
  | .finish (.joinSplitInputs (.localSignatureDisagreement tx ..)) => ⟨.joinSplit, some tx, none⟩
  | .finish (.joinSplitInputs (.localGroth16Invalid tx ix _))
  | .finish (.joinSplitInputs (.localPhgrInvalid tx ix _))
  | .finish (.joinSplitInputs (.localGroth16Disagreement tx ix))
  | .finish (.joinSplitInputs (.localPhgrDisagreement tx ix))
  | .finish (.sproutConstruction (.unknownAnchor tx ix))
  | .finish (.sproutConstruction (.anchorCapacity tx ix)) => ⟨.joinSplit, some tx, some ix⟩
  | .finish (.joinSplitInputs _) | .signatureDeployment => {stage := .joinSplit}
  | .localSapling job (.signature ix) => ⟨.sapling, some job.txIndex, ix⟩
  | .localSapling job (.point _ ix _) | .localSapling job (.proof _ ix _) | .localSapling job (.inventory _ ix) => ⟨.sapling, some job.txIndex, some ix⟩
  | .localSapling job _ => ⟨.sapling, some job.txIndex, none⟩
  | .localAction (.plan job cause) => ⟨.action, some job.txIndex, cause.ordinal⟩
  | .localAction (.invalidSignature job (.spend ix)) => ⟨.action, some job.txIndex, some ix⟩
  | .localAction (.source job) | .localAction (.invalid job) | .localAction (.invalidSignature job .binding)
  | .localAction (.unsupported job) | .localAction (.disagreement job)
  | .nativeActionSignature job => ⟨.action, some job.txIndex, none⟩
  | .localRecovery (.sapling job ix _) | .localRecovery (.orchard job ix _) | .localRecovery (.ironwood job ix _) =>
    ⟨.recovery, some job.txIndex, some ix⟩
  | .finish _ => {stage := .finalize}
  | .stale | .record | .unavailable => {stage := .context}
  | .resource | .attemptBudget | .spool | .provider => {stage := .operational}

def branchRuleCode : Branch.Failure → String
  | .localHeader .equihash => "equihash"
  | .localHeader .proofOfWork => "proof-of-work"
  | .localHeader .merkle => "merkle"
  | .localHeader .mutated => "mutated-merkle"
  | .prepare .transactionRoot => "transaction-root"
  | .prepare .headerCommitment => "header-commitment"
  | .prepare (.staged (.commitment .empty)) | .prepare (.commitments .empty) => "empty-block"
  | .prepare (.prepare (.rejected _ .headerTime)) => "header-time"
  | .prepare (.prepare (.rejected _ .difficulty)) => "difficulty"
  | .finish (.scriptExecution (.script ..)) => "script"
  | .finish (.joinSplitInputs (.localSignatureInvalid ..)) => "joinsplit-signature"
  | .finish (.joinSplitInputs (.localGroth16Invalid ..)) => "sprout-groth16"
  | .finish (.joinSplitInputs (.localPhgrInvalid ..)) => "sprout-phgr"
  | .finish (.sproutConstruction (.unknownAnchor ..)) => "sprout-anchor"
  | .localSapling _ (.signature _) => "sapling-signature"
  | .localSapling _ (.point ..) => "sapling-point"
  | .localSapling _ (.proof ..) => "sapling-proof"
  | .localAction (.invalid _) => "action-proof"
  | .localAction (.plan ..) => "action-field"
  | .localAction (.invalidSignature ..) | .nativeActionSignature _ => "action-signature"
  | .localRecovery _ => "coinbase-recovery"
  | .prepare _ => "historical-prepare"
  | .finish _ => "historical-finalize"
  | e => (branchSite e).stage.code

inductive WireKind where
  | malformed | resource | unsupported

def decodeKind : Zcash.Encoding.Fields.DecodeError → WireKind
  | .resourceRefused => .resource
  | _ => .malformed

def envelopeKind : Zcash.Transaction.Envelope.Error → WireKind
  | .version e | .group e => decodeKind e
  | .trailingBytes => .malformed

def transactionKind : Zcash.Transaction.Supported.Error → WireKind
  | .envelope e | .v3 (.envelope e) | .v4 (.envelope e) | .v5 (.envelope e) | .v6 (.envelope e) =>
    envelopeKind e
  | .v1 (.malformed e) | .effectiveV2 (.malformed e) | .v3 (.malformed e) | .v4 (.malformed e)
  | .v5 (.malformed e) | .v6 (.malformed e) => decodeKind e
  | .unsupported _ | .v1 (.unsupportedVersion _) | .effectiveV2 (.unsupportedVersion _)
  | .v3 (.unsupported _) | .v4 (.unsupported _) | .v5 (.unsupported _) | .v6 (.unsupported _) => .unsupported
  | .v1 .resourceRefused | .effectiveV2 .resourceRefused | .v3 .resourceRefused | .v4 .resourceRefused
  | .v5 .resourceRefused | .v6 .resourceRefused => .resource
  | .trailingBytes => .malformed

def blockWireKind : Zcash.Block.Supported.Error → WireKind
  | .malformed e => decodeKind e
  | .transaction _ e => transactionKind e
  | .resourceRefused => .resource

def blockWireError (e : Zcash.Block.Supported.Error) : Error :=
  match blockWireKind e with
  | .malformed => .wire e
  | .resource => .quota {resource := .wireCount}
  | .unsupported => .unsupported .transactionVersion "historical transaction version"

def Error.category : Error → Outcome.Category
  | .malformed .. | .wire _ => .malformed
  | .genesis .association | .genesis (.equihash .association)
  | .genesis (.equihash .nativeDisagreement) => .operational
  | .genesis (.equihash .unsupportedProfile) => .unsupported
  | .genesis (.equihash (.header (.verifier .budget))) => .quota
  | .genesis (.genesis .profile) => .context
  | .genesis (.projection (.wire e)) =>
    match blockWireKind e with
    | .malformed => .malformed
    | .resource => .quota
    | .unsupported => .unsupported
  | .genesis (.projection _) => .unsupported
  | .genesis _ | .rejected _ => .rejected
  | .unsupported .. => .unsupported
  | .deferred _ => .deferred
  | .quota _ => .quota
  | .operational .. => .operational
  | .selection _ => .context
  | .stale | .closed => .ownership

def Error.code : Error → String
  | .malformed provenance _ => provenance.code
  | .wire _ => Outcome.Representation.wire.code
  | .genesis _ => "genesis"
  | .unsupported cause _ => cause.code
  | .deferred cause => cause.code
  | .quota cause => cause.resource.code
  | .rejected cause => branchRuleCode cause
  | .operational cause _ => cause.code
  | .selection cause => cause.code
  | .stale => Outcome.Ownership.stale.code
  | .closed => Outcome.Ownership.closed.code

def Error.rejection : Error → Option Branch.Failure
  | .rejected cause => some cause
  | _ => none

/-- A status without an originating failure never justifies a rejection. -/
def statusError : Selection.Status → Error
  | .timeDeferred => .deferred .time
  | .unsupported => .unsupported .deployment "candidate or deployment not supported"
  | .unknownParent => .selection .unknownParent
  | .wrongContext => .selection .wrongContext
  | .announced | .pending => .selection .pending
  | .stale => .stale
  | .duplicate => .selection .duplicate
  | .missingAnchor => .selection .missingAnchor
  | .outsideAnchor => .selection .outsideAnchor
  | .pruned => .selection .pruned
  | .horizon => .selection .horizon
  | .empty => .selection .noWinner
  | .activeExcluded => .selection .activeExcluded
  | .mismatch => .selection .mismatch
  | .blocked | .rejected | .checked | .published => .operational .incomplete "missing checker result"

def branchError (e : Branch.Failure) : Error :=
  match e with
  | .wire wire | .prepare (.staged (.projection (.wire wire)))
  | .prepare (.commitments (.projection (.wire wire))) => blockWireError wire
  -- The complete frame has no coinbase transaction. The attempt still
  -- carries its original preparation cause even if its selection status is blocked.
  | .prepare (.staged (.commitment .empty)) | .prepare (.commitments .empty) => .rejected e
  | .stale => .stale
  | .record => .operational .association "source or receipt association"
  | .unavailable => .selection .pruned
  | .resource => .quota {resource := .checkerBudget}
  | .attemptBudget => .quota {resource := .attemptBudget}
  | .spool => .operational .spool "mandatory spool"
  | .provider => .operational .provider "historical provider"
  | .signatureDeployment | .finish (.joinSplitInputs (.localSignatureUnsupported _)) =>
    .unsupported .deployment "historical signature deployment"
  | .prepare (.prepare (.unsupported .nu7)) | .prepare (.prepare (.unsupported .nu8)) =>
    .unsupported .era "historical era"
  | .prepare (.prepare (.rejected _ .parent)) | .finish (.completion .parent)
  | .prepare .missingParentHistory | .finish .missingParentHistory => .selection .wrongContext
  | .prepare (.prepare (.rejected _ .profile)) | .finish (.completion .profile) =>
    .unsupported .deployment "historical deployment"
  | .prepare (.staged (.projection (.outputOrdinalRange _)))
  | .prepare (.commitments (.projection (.outputOrdinalRange _)))
  | .prepare (.staged (.projection (.v5Admission _ (.dtoAdmission .outputOrdinalRange))))
  | .prepare (.commitments (.projection (.v5Admission _ (.dtoAdmission .outputOrdinalRange))))
  | .prepare (.staged (.projection (.v6Admission _ .outputsBounded)))
  | .prepare (.commitments (.projection (.v6Admission _ .outputsBounded)))
  | .prepare (.commitments .resource) | .prepare (.staged (.commitment .resource)) => .quota {resource := .wireCount}
  | .prepare (.staged (.projection (.v5Admission _ _))) | .prepare (.staged (.projection (.v6Admission _ _)))
  | .prepare (.commitments (.projection (.v5Admission _ _))) | .prepare (.commitments (.projection (.v6Admission _ _))) =>
    .unsupported .mode "historical transaction projection"
  | .prepare (.staged .rawLimit) | .prepare (.staged (.v5Resource _)) | .prepare (.staged (.v6Resource _))
  | .finish (.sproutConstruction (.anchorCapacity ..)) | .finish (.sproutConstruction .globalCapacity) =>
    .quota {resource := .checkerBudget}
  | .finish (.completion .nativeInvalid) | .finish (.sproutNativeRefusal _) | .finish .sigopsProvider
  | .finish (.historyTransport _) | .finish (.noteTreeTransport _) | .finish (.saplingTreeTransport _)
  | .finish (.joinSplitInputs (.localSignatureDisagreement ..))
  | .finish (.joinSplitInputs (.localGroth16Disagreement ..))
  | .finish (.joinSplitInputs (.localPhgrDisagreement ..))
  | .localAction (.disagreement _) | .localSapling _ (.proof _ _ (.key _)) =>
    .operational .provider "unavailable or disagreeing historical checker"
  | .finish (.completion .receipt) | .finish (.scriptExecution .association)
  | .finish .combinedReceipt | .localAction (.source _)
  | .localSapling _ .source | .localSapling _ .association | .localSapling _ (.inventory ..) =>
    .operational .association "historical checker association"
  | .localAction (.unsupported _) => .unsupported .mode "local Action checker"
  | .localAction (.plan _ reason) =>
    if reason.invalidField then .rejected e
    else if reason.providerFailure then .operational .provider "Action point decoder"
    else .operational .association "Action plan association"
  | .finish (.joinSplitInputs (.localGroth16Invalid _ _ error)) =>
    if error.isInvalidProof then .rejected e else .operational .provider "Sprout Groth16 authority or plan"
  | .finish (.joinSplitInputs (.localPhgrInvalid _ _ error)) =>
    if error.isInvalidProof then .rejected e else .operational .provider "Sprout PHGR authority or plan"
  | other =>
    if Selection.classify other == .rejected then .rejected other
    else statusError (Selection.classify other)

def refusal (status : Selection.Status) (failure : Option Branch.Failure := none) : Error :=
  match failure with
  | some cause => branchError cause
  | none => statusError status

@[simp] theorem refusal_cause (status : Selection.Status) (cause : Branch.Failure) :
    refusal status (some cause) = branchError cause := rfl

@[simp] theorem statusError_noRejection (status : Selection.Status) :
    (statusError status).rejection = none := by cases status <;> rfl

@[simp] theorem blockWireError_noRejection (wire : Zcash.Block.Supported.Error) :
    (blockWireError wire).rejection = none := by
  unfold blockWireError
  cases blockWireKind wire <;> rfl

theorem rejected_site {e cause : Branch.Failure} (kept : branchError e = .rejected cause) :
    cause = e ∧ branchSite cause = branchSite e := by
  have same : cause = e := by
    unfold branchError at kept
    split at kept <;> try contradiction
    all_goals try exact (Error.rejected.inj kept).symm
    all_goals try
      have cleared := congrArg Error.rejection kept
      change (blockWireError _).rejection = some cause at cleared
      rw [blockWireError_noRejection] at cleared
      contradiction
    all_goals
      split at kept
      · exact (Error.rejected.inj kept).symm
      · first
        | contradiction
        | split at kept <;> contradiction
        | have cleared := congrArg Error.rejection kept
          change (statusError _).rejection = some cause at cleared
          rw [statusError_noRejection] at cleared
          contradiction
  exact ⟨same, congrArg branchSite same⟩

end Zcash.Validator.Historical
