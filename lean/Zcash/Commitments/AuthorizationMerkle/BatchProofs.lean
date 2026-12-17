module

public import Zcash.Commitments.AuthorizationMerkle.Batches
public import Zcash.Commitments.AuthorizationMerkle.Proofs
public import Zcash.Primitives.Blake2b256.Batch.Proofs

@[expose] public section

namespace Zcash.Commitments.AuthorizationMerkle

open Zcash.Primitives.Blake2b256

private theorem id_pure (value : α) : (pure value : Id α) = value := rfl
attribute [local simp] id_pure

/-- Truthful answers to one scheduled level are exactly the pure adjacent-pair
round.  The request ordinal is transport association only and does not alter
the parent preimage. -/
private theorem parentRequests_answers (hash : Interpretation) (job level : Nat) :
    (ordinal : Nat) → (nodes : List Zcash.Types.Hash32) →
      (parentRequests job level ordinal nodes).map
        (fun request => digestHash (hash request.personalization request.input)) = round hash nodes
  | _, [] => by simp [parentRequests, round, parentInputs]
  | _, [_] => by simp [parentRequests, round, parentInputs]
  | ordinal, left :: right :: nodes => by
      simp only [parentRequests, List.map_cons, round, parentInputs, List.map_cons,
        Batch.request]
      exact congrArg (digestHash (hash parentPersonalization (parentInput left right)) :: ·)
        (parentRequests_answers hash job level (ordinal + 1) nodes)

private theorem paddedLeaves_nonempty (leaves : List Zcash.Types.Hash32) (nonempty : leaves ≠ []) :
    paddedLeaves leaves ≠ [] := by
  intro paddedEmpty
  cases leaves with
  | nil => exact nonempty rfl
  | cons leaf rest => simp [paddedLeaves] at paddedEmpty

private theorem reducePaddedM_truthful (hash : Interpretation)
    (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ requests, Batch.Truthful hash requests (exchange requests))
    (job fuel level : Nat) (nodes : List Zcash.Types.Hash32) (nonempty : nodes ≠ [])
    (bound : nodes.length ≤ fuel) :
    reducePaddedM (m := Id) exchange job fuel level nodes = .ok (reduceNodes hash nodes) := by
  induction fuel generalizing level nodes with
  | zero =>
      cases nodes with
      | nil => exact (nonempty rfl).elim
      | cons left tail =>
          cases tail with
          | nil =>
              change (.ok left : Except Error Zcash.Types.Hash32) = .ok (reduceNodes hash [left])
              rw [reduceNodes.eq_def]
          | cons right nodes => simp at bound
  | succ fuel ih =>
      cases nodes with
      | nil => exact (nonempty rfl).elim
      | cons left tail =>
          cases tail with
          | nil =>
              change (.ok left : Except Error Zcash.Types.Hash32) = .ok (reduceNodes hash [left])
              rw [reduceNodes.eq_def]
          | cons right nodes =>
              let requests := parentRequests job level 0 (left :: right :: nodes)
              have checked : Batch.check requests (exchange requests) = .ok
                  (requests.map fun request => hash request.personalization request.input) :=
                Batch.check_truthful (truth requests)
              have answers : (requests.map fun request =>
                  digestHash (hash request.personalization request.input)) =
                    round hash (left :: right :: nodes) :=
                parentRequests_answers hash job level 0 (left :: right :: nodes)
              have digestMap :
                  (requests.map fun request => hash request.personalization request.input).map digestHash =
                    requests.map fun request => digestHash (hash request.personalization request.input) := by
                rw [List.map_map, Function.comp_def]
              have nextBound : (round hash (left :: right :: nodes)).length ≤ fuel :=
                Nat.le_of_lt_succ
                  (Nat.lt_of_lt_of_le (round_shrinks hash (left :: right :: nodes) (by simp)) bound)
              have nextNonempty : round hash (left :: right :: nodes) ≠ [] := by
                simp [round, parentInputs]
              have next := ih (level + 1) (round hash (left :: right :: nodes))
                nextNonempty nextBound
              rw [reducePaddedM]
              change (match Batch.check requests (exchange requests) with
                | .error error => (Except.error (.batch error) : Except Error Zcash.Types.Hash32)
                | .ok digests => reducePaddedM (m := Id) exchange job fuel (level + 1)
                    (digests.map digestHash)) = .ok (reduceNodes hash (left :: right :: nodes))
              rw [checked]
              change reducePaddedM (m := Id) exchange job fuel (level + 1)
                ((requests.map fun request => hash request.personalization request.input).map digestHash) =
                  Except.ok (reduceNodes hash (left :: right :: nodes))
              rw [digestMap, answers]
              rw [reduceNodes.eq_def]
              exact next

/-- Under truthful replies, the staged reducer agrees with the pure reducer on
all outcomes.  In particular, empty and padded-limit refusals never issue an
exchange and retain their exact pure error. -/
theorem reduceM_truthful (hash : Interpretation)
    (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ requests, Batch.Truthful hash requests (exchange requests))
    (job : Nat) (leaves : List Zcash.Types.Hash32) (maxPadded : Nat) :
    reduceM (m := Id) exchange job leaves maxPadded = reduce hash leaves maxPadded := by
  by_cases nonempty : leaves = []
  · simp [reduceM, reduce, nonempty]
  by_cases resource : paddedLength leaves ≤ maxPadded
  · have paddedBound : (paddedLeaves leaves).length ≤ paddedLength leaves := by
      rw [(padding_paddedLeaves leaves nonempty).width]
      exact Nat.le_refl _
    have staged := reducePaddedM_truthful hash exchange truth job (paddedLength leaves) 0
      (paddedLeaves leaves) (paddedLeaves_nonempty leaves nonempty) paddedBound
    simpa [reduceM, reduce, nonempty, resource] using staged
  · simp [reduceM, reduce, nonempty, resource]

end Zcash.Commitments.AuthorizationMerkle
