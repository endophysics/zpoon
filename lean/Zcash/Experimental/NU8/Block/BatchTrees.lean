module

public import Zcash.Experimental.NU8.Block.BatchStaged
public import Zcash.Commitments.AuthorizationMerkle.Batches
public import Zcash.Commitments.TransactionMerkle.Batches
import Zcash.Commitments.AuthorizationMerkle.BatchProofs
import Zcash.Commitments.TransactionMerkle.BatchProofs
import Zcash.Primitives.Sha256.Batch.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Block.Batch

open Zcash.Primitives
open Zcash.Types (Hash32)
private theorem id_pure (value : α) : (pure value : Id α) = value := rfl
private theorem id_bind (value : α) (next : α → Id β) : value >>= next = next value := rfl
attribute [local simp] id_pure id_bind

def repairSha (sha : Sha256.Interpretation) (exchange : List Sha256.Batch.Request → List Sha256.Batch.Reply)
    (requests : List Sha256.Batch.Request) : List Sha256.Batch.Reply :=
  match Sha256.Batch.check requests (exchange requests) with
  | .error _ => requests.map fun request => ⟨request, (sha request.input).val⟩
  | .ok _ => exchange requests

theorem repairSha_truthful (sha : Sha256.Interpretation) (exchange : List Sha256.Batch.Request → List Sha256.Batch.Reply)
    (truth : ShaSuccess sha exchange) : ∀ requests, Sha256.Batch.Truthful sha requests (repairSha sha exchange requests) := by
  intro requests
  unfold repairSha
  cases checked : Sha256.Batch.check requests (exchange requests) with
  | error e => simpa [Sha256.Batch.ideal] using Sha256.Batch.ideal_truthful sha requests
  | ok ds =>
    apply (Sha256.Batch.check_iff _ _ _).mp
    rw [← truth requests ds checked]
    exact checked

private theorem shaDouble_repair (sha : Sha256.Interpretation)
    (exchange : List Sha256.Batch.Request → List Sha256.Batch.Reply) (job : Nat)
    (domain : Sha256.Batch.Domain) (inputs : List ByteArray) (output : List Hash32)
    (ok : Sha256.Batch.runDoubleM (m := Id) exchange job domain inputs = .ok output) :
    Sha256.Batch.runDoubleM (m := Id) (repairSha sha exchange) job domain inputs = .ok output := by
  simp only [Sha256.Batch.runDoubleM, id_bind, id_pure] at ok ⊢
  cases planned : Sha256.Batch.planWithin job (.first domain) inputs with
  | error e => simp [planned] at ok
  | ok first =>
    simp only [planned] at ok ⊢
    cases checked : Sha256.Batch.check first (exchange first) with
    | error e => simp [checked] at ok
    | ok ds =>
      have repaired : Sha256.Batch.check first (repairSha sha exchange first) = .ok ds := by
        simp [repairSha, checked]
      rw [checked] at ok
      rw [repaired]
      cases checked2 : Sha256.Batch.check (Sha256.Batch.planSecond job domain ds)
          (exchange (Sha256.Batch.planSecond job domain ds)) with
      | error e => simp [checked2, Except.map] at ok
      | ok ds2 =>
        have repaired2 : Sha256.Batch.check (Sha256.Batch.planSecond job domain ds)
            (repairSha sha exchange (Sha256.Batch.planSecond job domain ds)) = .ok ds2 := by
          simp [repairSha, checked2]
        simpa [checked2, repaired2, Except.map] using ok

private theorem shaDouble_success (sha : Sha256.Interpretation)
    (exchange : List Sha256.Batch.Request → List Sha256.Batch.Reply)
    (truth : ShaSuccess sha exchange) (job : Nat) (domain : Sha256.Batch.Domain)
    (inputs : List ByteArray) (output : List Hash32)
    (ok : Sha256.Batch.runDoubleM (m := Id) exchange job domain inputs = .ok output) :
    output = inputs.map (fun input => (sha (sha input).val).toHash32) := by
  have allowed : (inputs.all (fun input => decide (input.size ≤ Sha256.Batch.maxInputBytes))) = true := by
    by_cases h : (inputs.all (fun input => decide (input.size ≤ Sha256.Batch.maxInputBytes))) = true
    · exact h
    · simp [Sha256.Batch.runDoubleM, Sha256.Batch.planWithin, h, id_pure] at ok
  have within : Sha256.Batch.WithinLimit inputs := by
    simpa [Sha256.Batch.WithinLimit, List.all_eq_true] using allowed
  have repaired := shaDouble_repair sha exchange job domain inputs output ok
  have ideal := Sha256.Batch.runDouble_truthful sha (repairSha sha exchange) job domain inputs within
    (repairSha_truthful sha exchange truth)
  change Sha256.Batch.runDoubleM (m := Id) (repairSha sha exchange) job domain inputs =
    .ok (inputs.map fun input => (sha (sha input).val).toHash32) at ideal
  rw [ideal] at repaired
  exact (Except.ok.inj repaired).symm

theorem transaction_success (sha : Sha256.Interpretation)
    (exchange : List Sha256.Batch.Request → List Sha256.Batch.Reply) (truth : ShaSuccess sha exchange)
    (job fuel level : Nat) (mutated : Bool) (nodes : List Hash32)
    (result : Zcash.Commitments.TransactionMerkle.Result)
    (ok : Zcash.Commitments.TransactionMerkle.reduceBatchesM (m := Id) exchange job fuel level mutated nodes = .ok result) :
    result = ⟨(Zcash.Commitments.TransactionMerkle.reduce sha nodes).root,
      mutated || (Zcash.Commitments.TransactionMerkle.reduce sha nodes).mutated⟩ := by
  induction fuel generalizing level mutated nodes with
  | zero =>
    cases nodes with
    | nil => simpa only [Zcash.Commitments.TransactionMerkle.reduce_empty, Bool.or_false, Hash32.zero] using
        (Except.ok.inj ok).symm
    | cons a tail =>
      cases tail with
      | nil => simpa only [Zcash.Commitments.TransactionMerkle.reduce_singleton, Bool.or_false] using
          (Except.ok.inj ok).symm
      | cons b tail => simp [Zcash.Commitments.TransactionMerkle.reduceBatchesM] at ok
  | succ fuel ih =>
    cases nodes with
    | nil => simpa only [Zcash.Commitments.TransactionMerkle.reduce_empty, Bool.or_false, Hash32.zero] using
        (Except.ok.inj ok).symm
    | cons a tail =>
      cases tail with
      | nil => simpa only [Zcash.Commitments.TransactionMerkle.reduce_singleton, Bool.or_false] using
          (Except.ok.inj ok).symm
      | cons b tail =>
        simp only [Zcash.Commitments.TransactionMerkle.reduceBatchesM, id_bind, id_pure] at ok
        cases step : Sha256.Batch.runDoubleM (m := Id) exchange job (.merkle level)
            (Zcash.Commitments.TransactionMerkle.parentInputs (a :: b :: tail)) with
        | error e => simp [step] at ok
        | ok ds =>
          have correct := shaDouble_success sha exchange truth job (.merkle level) _ ds step
          change ds = Zcash.Commitments.TransactionMerkle.round sha (a :: b :: tail) at correct
          rw [step, correct] at ok
          rw [Zcash.Commitments.TransactionMerkle.reduce_step]
          simpa only [Bool.or_assoc] using
            ih (level + 1) (mutated || Zcash.Commitments.TransactionMerkle.mutationAt (a :: b :: tail)) _ ok

private theorem auth_padded_repair (hash : Blake2b256.Interpretation)
    (exchange : List Blake2b256.Batch.Request → List Blake2b256.Batch.Reply) (job fuel level : Nat)
    (nodes : List Hash32) (result : Hash32)
    (ok : Zcash.Commitments.AuthorizationMerkle.reducePaddedM (m := Id) exchange job fuel level nodes = .ok result) :
    Zcash.Commitments.AuthorizationMerkle.reducePaddedM (m := Id) (repairBlake hash exchange) job fuel level nodes = .ok result := by
  induction fuel generalizing level nodes with
  | zero =>
    cases nodes with
    | nil => simp [Zcash.Commitments.AuthorizationMerkle.reducePaddedM] at ok
    | cons a tail =>
      cases tail <;> simp [Zcash.Commitments.AuthorizationMerkle.reducePaddedM] at ok ⊢ <;> exact ok
  | succ fuel ih =>
    cases nodes with
    | nil => simp [Zcash.Commitments.AuthorizationMerkle.reducePaddedM] at ok
    | cons a tail =>
      cases tail with
      | nil => simpa [Zcash.Commitments.AuthorizationMerkle.reducePaddedM] using ok
      | cons b tail =>
        simp only [Zcash.Commitments.AuthorizationMerkle.reducePaddedM, id_bind, id_pure] at ok ⊢
        let requests := Zcash.Commitments.AuthorizationMerkle.parentRequests job level 0 (a :: b :: tail)
        cases checked : Blake2b256.Batch.check requests (exchange requests) with
        | error e => simp [requests, checked] at ok
        | ok ds =>
          have repaired : Blake2b256.Batch.check requests (repairBlake hash exchange requests) = .ok ds := by
            simp [repairBlake, checked]
          change (match Blake2b256.Batch.check requests (exchange requests) with
            | .error e => Except.error (Zcash.Commitments.AuthorizationMerkle.Error.batch e)
            | .ok ds => Zcash.Commitments.AuthorizationMerkle.reducePaddedM (m := Id) exchange job fuel (level + 1)
                (ds.map Zcash.Commitments.AuthorizationMerkle.digestHash)) = .ok result at ok
          rw [checked] at ok
          change (match Blake2b256.Batch.check requests (repairBlake hash exchange requests) with
            | .error e => Except.error (Zcash.Commitments.AuthorizationMerkle.Error.batch e)
            | .ok ds => Zcash.Commitments.AuthorizationMerkle.reducePaddedM (m := Id) (repairBlake hash exchange) job fuel (level + 1)
                (ds.map Zcash.Commitments.AuthorizationMerkle.digestHash)) = .ok result
          rw [repaired]
          exact ih (level + 1) _ ok

theorem authorization_success (hash : Blake2b256.Interpretation)
    (exchange : List Blake2b256.Batch.Request → List Blake2b256.Batch.Reply) (truth : BlakeSuccess hash exchange)
    (job : Nat) (leaves : List Hash32) (maxPadded : Nat) (result : Hash32)
    (ok : Zcash.Commitments.AuthorizationMerkle.reduceM (m := Id) exchange job leaves maxPadded = .ok result) :
    Zcash.Commitments.AuthorizationMerkle.reduce hash leaves maxPadded = .ok result := by
  have repaired : Zcash.Commitments.AuthorizationMerkle.reduceM (m := Id) (repairBlake hash exchange) job leaves maxPadded = .ok result := by
    by_cases empty : leaves = []
    · simp [Zcash.Commitments.AuthorizationMerkle.reduceM, empty] at ok
    by_cases bound : Zcash.Commitments.AuthorizationMerkle.paddedLength leaves ≤ maxPadded
    · simp only [Zcash.Commitments.AuthorizationMerkle.reduceM, empty, bound, ↓reduceIte] at ok ⊢
      exact auth_padded_repair hash exchange job _ 0 _ result ok
    · simp [Zcash.Commitments.AuthorizationMerkle.reduceM, empty, bound] at ok
  rw [Zcash.Commitments.AuthorizationMerkle.reduceM_truthful hash _ (repairBlake_truthful hash exchange truth)] at repaired
  exact repaired

end Zcash.Experimental.NU8.Block.Batch
