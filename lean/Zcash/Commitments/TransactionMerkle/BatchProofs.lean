module

public import Zcash.Commitments.TransactionMerkle.Batches
public import Zcash.Commitments.TransactionMerkle.Proofs
public import Zcash.Primitives.Sha256.Batch.Proofs

@[expose] public section

namespace Zcash.Commitments.TransactionMerkle

open Zcash.Primitives.Sha256
open Zcash.Types (Hash32)

private theorem id_pure (value : α) : (pure value : Id α) = value := rfl

attribute [local simp] id_pure

/-- The actual batch interpreter specializes to the same shrinking reduction.
The declared fuel suffices at every level, and the 64-byte messages satisfy the
transport's per-request bound. No claim concerns external process liveness. -/
theorem reduceBatchesM_truthful (sha : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ requests, Batch.Truthful sha requests (exchange requests))
    (job fuel level : Nat) (mutated : Bool) (nodes : List Hash32) (bound : nodes.length ≤ fuel) :
    reduceBatchesM (m := Id) exchange job fuel level mutated nodes =
      .ok { root := (reduce sha nodes).root, mutated := mutated || (reduce sha nodes).mutated } := by
  induction fuel generalizing level mutated nodes with
  | zero =>
    cases nodes with
    | nil => simp [reduceBatchesM, Hash32.zero]
    | cons left tail => simp at bound
  | succ fuel ih =>
    cases nodes with
    | nil => simp [reduceBatchesM, Hash32.zero]
    | cons left tail =>
      cases tail with
      | nil => simp [reduceBatchesM]
      | cons right nodes =>
        let current := left :: right :: nodes
        have within : Batch.WithinLimit (parentInputs current) := by
          intro message member
          rw [parentInputs_size _ member]
          decide
        have step : Batch.runDoubleM (m := Id) exchange job (.merkle level) (parentInputs current) =
            .ok (round sha current) :=
          Batch.runDouble_truthful sha exchange job (.merkle level) _ within truth
        have nextBound : (round sha current).length ≤ fuel :=
          Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (round_shrinks sha current (by simp [current])) bound)
        unfold current at step
        rw [reduceBatchesM, step, reduce_step]
        change reduceBatchesM (m := Id) exchange job fuel (level + 1)
            (mutated || mutationAt current) (round sha current) = _
        simpa [current, Bool.or_assoc] using
          ih (level + 1) (mutated || mutationAt current) (round sha current) nextBound

theorem reduceBatches_truthful (sha : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ requests, Batch.Truthful sha requests (exchange requests))
    (job : Nat) (nodes : List Hash32) :
    reduceBatches exchange job nodes = .ok (reduce sha nodes) := by
  rw [reduceBatches, reduceBatchesM_truthful sha exchange truth job _ _ _ _ (Nat.le_refl _)]
  simp

end Zcash.Commitments.TransactionMerkle
