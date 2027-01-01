import Zcash.Runtime.NU8HistoricalAttemptCapacity
import Zcash.Runtime.NU8Acceptance
import Zcash.Validation.Historical.Ironwood.LocalDecision

namespace Zcash.Runtime.NU8Capacity.SourceHistorical

open Zcash.Experimental.NU8.Acceptance (Meaning)
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Runtime.Historical

abbrev policy : BranchProbe.ActionPolicy := NU8Acceptance.historicalAction Ironwood.LocalDecision.check

/-- The actual local provider profile must own these precise typed keys and
primitive interpretations. Availability is not a verdict on any job. -/
structure LocalProfile (m : Meaning) (p : BranchProbe.Providers)
    (sdk : JoinSplitPlan.Ed25519Deployment) (sapling : SaplingGroth16.Keys)
    (phgr : PHGR.SelectedKey) (groth : Groth16.SelectedSproutKey) : Prop where
  execution : p.execution = some (.local sdk)
  localHash : p.localHash = true
  script : p.script = ScriptLocal.combined
  challenge : p.scriptChallenge = none
  state : p.state = (ExecutionConfig.local sdk).authorization.state
  signatures : p.joinSplitSignatures = some (.standalone sdk)
  sapling : p.localSapling = some sapling
  phgr : p.sproutPhgr = .standalone phgr
  groth : p.sproutGroth16 = .standalone groth
  sha : m.sha = Sha256.Model.hash
  sinsemilla : m.sinsemilla = Sinsemilla.tree
  pedersen : m.pedersen = Pedersen.Protocol.tree

theorem LocalProfile.mode {m p sdk sapling phgr groth} (h : LocalProfile m p sdk sapling phgr groth) :
    HistoricalLocalMode m p (.local sdk) policy := by
  refine ⟨h.execution, ?_, h.localHash, h.script, ?_, ?_, h.sha, h.sinsemilla, h.pedersen⟩
  · simp [BranchProbe.Providers.readyFor, policy, NU8Acceptance.historicalAction,
      h.localHash, h.sapling, h.script, h.challenge, h.state, h.groth, h.phgr, h.signatures,
      ExecutionConfig.authorization, AuthorizationMode.covered, ExecutionConfig.deployment,
      JoinSplitPlan.Groth16Route.mode, JoinSplitPlan.PhgrRoute.mode]
    decide
  · rw [h.state]; rfl
  · rw [h.state]; rfl

theorem LocalProfile.receiptMode {m p sdk sapling phgr groth} (h : LocalProfile m p sdk sapling phgr groth) :
    historicalReceiptMode p (some policy) = .actionFull true := by
  simp [historicalReceiptMode, policy, NU8Acceptance.historicalAction, h.sapling, Ironwood.ProofMode.receiptMode]

end Zcash.Runtime.NU8Capacity.SourceHistorical
