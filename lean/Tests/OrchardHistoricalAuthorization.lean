import Zcash.Validation.Historical.Ironwood.LocalAuthorizationProofs
import Zcash.Validation.Historical.Ironwood.LocalDecision

open Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Validation.Historical.Ironwood Zcash.Upgrades.Historical
open ActionAuthorization MixedBlockValidation

private def row (restriction : Option Bool) : Zcash.Pools.Orchard.Statement.PublicInputs :=
  ⟨0, .identity, 0, .identity, 0, false, false, restriction⟩

-- A bounded but empty proof is invalid for each well-shaped statement.
-- A tenth source cell before NU6.3, or no tenth cell afterward, is instead
-- outside that revision's representation.
#guard LocalDecision.check ⟨.insecurePreNu62, [row none], ByteArray.empty⟩ == .invalid
#guard LocalDecision.check ⟨.fixedPostNu62, [row none], ByteArray.empty⟩ == .invalid
#guard LocalDecision.check ⟨.postNu63, [row (some true)], ByteArray.empty⟩ == .invalid
#guard LocalDecision.check ⟨.fixedPostNu62, [row (some false)], ByteArray.empty⟩ == .unsupported
#guard LocalDecision.check ⟨.postNu63, [row none], ByteArray.empty⟩ == .unsupported

/-- The selected revision and full-local coverage change at different points:
Orchard at NU5, the repaired key at NU6.2, and Ironwood at NU6.3. -/
example (job : Job) :
    ([Era.canopy, .nu5, .nu6_1, .nu6_2, .nu6_3, .nu7].map fun era =>
      (Pool.orchard.revision era, Pool.ironwood.revision era,
       coveredActionJob era {job with kind := .orchardVerify},
       coveredActionJob era {job with kind := .ironwoodVerify})) =
    [(none, none, false, false),
     (some .insecurePreNu62, none, true, false), (some .insecurePreNu62, none, true, false),
     (some .fixedPostNu62, none, true, false), (some .postNu63, some .postNu63, true, true),
     (some .postNu63, some .postNu63, true, true)] := rfl

/-- Earlier full-local execution drops the covered job in place; proof-only
and comparison still ask for the original authorization. -/
example (scope : MixedBlockValidation.Prepared) (job : Job) (era : scope.prepared.era = .nu6_2)
    (orchard : job.kind = .orchardVerify) (scheduled : job ∈ scope.prepared.jobs) :
    job ∉ (ProofMode.fullLocal.receiptMode false).jobs scope ∧
    job ∈ (ProofMode.localOnly.receiptMode false).jobs scope ∧
    job ∈ (ProofMode.compare.receiptMode false).jobs scope := by
  refine ⟨?_, ?_, scheduled⟩
  · intro retained
    have notCovered := (ReceiptMode.mem_jobs_actionFull.mp retained).2.2
    simp [coveredActionJob, era, orchard, Era.hasOrchard] at notCovered
  · simpa [ProofMode.receiptMode, ReceiptMode.jobs, era, Era.hasIronwood] using scheduled

/-- At NU6.3 proof-only changes exactly the kind, and comparison retains the
combined request. Full-local keeps the untouched subsequence. -/
example (scope : MixedBlockValidation.Prepared) (era : scope.prepared.era = .nu6_3) :
    (ProofMode.localOnly.receiptMode false).jobs scope = scope.prepared.jobs.map actionSignatureJob ∧
    (ProofMode.compare.receiptMode false).jobs scope = scope.prepared.jobs ∧
    (ProofMode.fullLocal.receiptMode false).jobs scope = scope.prepared.jobs.filter (fun job =>
      job.kind != .orchardVerify && job.kind != .ironwoodVerify) := by
  refine ⟨?_, rfl, ?_⟩
  · simp [ProofMode.receiptMode, ReceiptMode.jobs, era, Era.hasIronwood, actionSignatureJob]
  · rw [show (ProofMode.fullLocal.receiptMode false) = ReceiptMode.actionFull false from rfl,
      ReceiptMode.jobs_actionFull]
    apply List.filter_congr
    intro job _
    cases kind : job.kind <;> simp only [coveredActionJob, era, kind, Era.hasOrchard, Era.hasIronwood] <;>
      decide
