module

import Zcash.Validation.Historical.JoinSplitPlan.ProofSchedule
import Zcash.Validation.Historical.LocalJoinSplit

namespace Tests.NU8HistoricalNormalization

open Zcash.Primitives.Historical Zcash.Validation.Historical
open JoinSplitPlan

-- A work-free signature schedule in a legacy deployment does not require
-- an era-specific adapter capability. Any residual rows still pass unchanged.
example {scope : MixedBlockValidation.Prepared} {jobs : List Job} {rows : List Receipt}
    (planned : plan Zcash.Primitives.Sha256.hash Zcash.Primitives.Blake2b256.hash scope.prepared
      scope.commitments.projection = .ok [])
    (shaped : ExactNativeReceiptShapes scope.prepared jobs rows)
    (noSites : rows.filter (fun row => row.job.kind == .joinSplitSignature) = [])
    (unsigned : ∀ row ∈ rows, row.job.kind ≠ .joinSplitSignature → row.sproutSignature = none) :
    MixedBlockValidation.localSignatureReceipts (.compare .legacy) scope rows jobs = .ok rows :=
  MixedBlockValidation.LocalSignatureSource.complete planned
    ⟨shaped, noSites, unsigned, by simp⟩

-- The typed comparison checks source association before running a verdict.
-- Even two positives cannot be exchanged between distinct occurrences.
example (prepared : Prepared) (first second : AuthorizationCall)
    (site : first.job.kind = .joinSplitSignature)
    (revision : first.input.revision = signatureRevision prepared.era)
    (distinct : second.job ≠ first.job) :
    bindReceipts prepared (.compare .modern) [first.job,second.job] [first,second]
      [second.receipt true,first.receipt true] = .error (.signature first.job.txIndex) := by
  have foreign : second.receipt true ≠ first.receipt (second.receipt true).ok :=
    fun eq => distinct (congrArg Receipt.job eq)
  simp [bindReceipts, site, revision, foreign, bind, Except.bind]
  rfl

-- Hybrid ownership removes just the Groth16 slot while retaining the
-- comparison signature and the PHGR native row in their original order.
example (key : Zcash.Primitives.Groth16.SelectedSproutKey)
    (signature phgr groth : Receipt) (s : signature.job.kind = .joinSplitSignature)
    (p : phgr.job.kind = .phgr) (g : groth.job.kind = .sproutGroth16) :
    (⟨.standalone key, .native⟩ : ProofRoute).wireReceipts
      ((LocalSignatureMode.compare .modern).wireReceipts [signature,phgr,groth]) = [signature,phgr] := by
  simp [LocalSignatureMode.wireReceipts, ProofRoute.wireReceipts_exact, ProofRoute.external,
    ProofRoute.owner, Groth16Route.mode, PhgrRoute.mode, s, p, g]

end Tests.NU8HistoricalNormalization
