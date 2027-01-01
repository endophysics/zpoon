module

import Zcash.Validator.Historical.Types

namespace Tests.HistoricalOutcomes

open Zcash.Validator Zcash.Validator.Historical Zcash.Chain.Historical
open Zcash.Primitives.Historical (Job)

/-- The legacy statuses are a lossy observation, not an authority for source invalidity. -/
example :
    ([.announced, .pending, .checked, .rejected, .timeDeferred, .blocked, .unsupported,
      .unknownParent, .wrongContext, .stale, .duplicate, .missingAnchor, .outsideAnchor,
      .pruned, .horizon, .empty, .activeExcluded, .mismatch, .published] : List Selection.Status).map
      (fun status => (statusError status).category) =
    [.context, .context, .operational, .operational, .deferred, .operational, .unsupported,
      .context, .context, .ownership, .context, .context, .context, .context, .context,
      .context, .context, .context, .operational] := rfl

example : (branchError (.prepare (.prepare .localFuture))).code = "time" ∧
    (branchError (.prepare (.prepare (.rejected .prepare .headerTime)))).code = "header-time" := ⟨rfl, rfl⟩

example : (branchError (.prepare (.prepare (.rejected .prepare .parent)))).category = .context ∧
    (branchError (.prepare (.prepare (.rejected .prepare .amount)))).category = .rejected := ⟨rfl, rfl⟩

example : (branchError (.wire (.transaction 4 .trailingBytes))).category = .malformed ∧
    branchSite (.wire (.transaction 4 .trailingBytes)) = ⟨.reception, some 4, none⟩ ∧
    (branchError (.wire (.transaction 4 (.v4 .resourceRefused)))).code = "wire-count" := ⟨rfl, rfl, rfl⟩

example : (branchError .attemptBudget).category = .quota ∧
    (branchError .attemptBudget).code = "attempt-budget" ∧
    (branchError .spool).category = .operational ∧ (branchError .spool).code = "spool" :=
  ⟨rfl, rfl, rfl, rfl⟩

example (detail : String) : (Error.operational .provider detail).category = .operational ∧
    (Error.operational .provider detail).code = "provider" := ⟨rfl, rfl⟩

example (job : Job) :
    (branchError (.localSapling job (.proof .output 2 .equation))).rejection =
      some (.localSapling job (.proof .output 2 .equation)) ∧
    branchSite (.localSapling job (.proof .output 2 .equation)) = ⟨.sapling, some job.txIndex, some 2⟩ ∧
    (branchError (.localSapling job (.proof .output 2 (.key .keyLength)))).category = .operational :=
  ⟨rfl, rfl, rfl⟩

example (job : Job) : (branchError (.localSapling job (.signature none))).category = .rejected ∧
    branchSite (.localSapling job (.signature none)) = ⟨.sapling, some job.txIndex, none⟩ ∧
    branchSite (.localSapling job (.signature (some 3))) = ⟨.sapling, some job.txIndex, some 3⟩ ∧
    (branchError (.localSapling job .association)).category = .operational := ⟨rfl, rfl, rfl, rfl⟩

example : (branchError (.finish (.completion .nativeInvalid))).category = .operational ∧
    (branchError (.localHeader .equihash)).category = .rejected := ⟨rfl, rfl⟩

example :
    (branchError (.finish (.joinSplitInputs (.localGroth16Invalid 4 2 (.verifier .equation))))).category = .rejected ∧
    (branchError (.finish (.joinSplitInputs (.localGroth16Invalid 4 2 (.verifier (.key .keyLength)))))).category = .operational ∧
    (branchError (.finish (.joinSplitInputs (.localPhgrInvalid 6 1 (.verifier (.proof .tag)))))).category = .rejected ∧
    (branchError (.finish (.joinSplitInputs (.localPhgrInvalid 6 1 .hSig)))).category = .operational ∧
    branchSite (.finish (.joinSplitInputs (.localPhgrInvalid 6 1 .hSig))) = ⟨.joinSplit, some 6, some 1⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example (job : Job) :
    branchSite (.localAction (.invalidSignature job (.spend 5))) = ⟨.action, some job.txIndex, some 5⟩ ∧
    branchSite (.localAction (.invalidSignature job .binding)) = ⟨.action, some job.txIndex, none⟩ :=
  ⟨rfl, rfl⟩

example : (branchError (.prepare .missingParentHistory)).category = .context ∧
    (branchError (.prepare (.staged (.projection (.outputOrdinalRange 1))))).category = .quota ∧
    (branchError (.prepare (.staged (.projection (.v6Admission 1 .ironwoodFlags))))).category = .unsupported ∧
    (Error.genesis (.genesis .profile)).category = .context := ⟨rfl, rfl, rfl, rfl⟩

example : Error.stale.category = .ownership ∧ Error.stale.code = "stale" ∧
    Error.closed.category = .ownership ∧ Error.closed.code = "closed" := ⟨rfl, rfl, rfl, rfl⟩

end Tests.HistoricalOutcomes
