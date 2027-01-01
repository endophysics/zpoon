module

public import Zcash.Validation.Historical.LocalCommitmentProofs

@[expose] public section

namespace Zcash.Validation.Historical.LocalCommitment

open Zcash.Primitives.Historical
open Zcash.Primitives.Blake2b256 (hash)

/-- The selected original header claim differs from the independent digest
of the retained parent's history root and the ordered authorization root. -/
def Mismatch (scope : MixedBlockValidation.Prepared) (job : Job) : Prop :=
  Bound scope job ∧ ∃ parent combined, scope.prepared.before.history = some parent ∧
    Zcash.Commitments.HistoryAuthorization.Spec hash parent.root scope.commitments.authorizationRoot combined ∧
    scope.prepared.block.commitment ≠ combined

theorem produce_mismatch_iff {scope job} : produce scope job = .error .mismatch ↔ Mismatch scope job := by
  unfold Mismatch
  constructor
  · intro ran
    by_cases bound : Bound scope job
    · cases history : scope.prepared.before.history with
      | none => simp [produce, bound, history, throw, throwThe, MonadExceptOf.throw] at ran
      | some parent =>
        let expected := Zcash.Commitments.HistoryAuthorization.combine hash parent.root scope.commitments.authorizationRoot
        refine ⟨bound, parent, expected, rfl, rfl, ?_⟩
        intro same
        have checked : check parent.root scope.commitments.authorizationRoot scope.prepared.block.commitment =
            .ok expected := ite_eq_left same
        simp [produce, bound, history, checked, bind, Except.bind, pure, Except.pure] at ran
    · simp [produce, bound, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ran
  · rintro ⟨bound, parent, combined, history, spec, mismatch⟩
    have exactValue : combined =
        Zcash.Commitments.HistoryAuthorization.combine hash parent.root scope.commitments.authorizationRoot := spec
    have checked : check parent.root scope.commitments.authorizationRoot scope.prepared.block.commitment =
        .error .mismatch := ite_eq_right (exactValue ▸ mismatch)
    simp [produce, bound, history, checked, Functor.map, Except.map]

end Zcash.Validation.Historical.LocalCommitment
