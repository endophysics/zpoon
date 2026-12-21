module

public import Zcash.Experimental.NU8.Block.Staged
public import Zcash.Commitments.TransactionMerkle.BatchProofs
public import Zcash.Commitments.AuthorizationMerkle.BatchProofs
public import Zcash.Primitives.Blake2b256.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Block.IdealTrees

open Zcash.Primitives Zcash.Commitments
open Zcash.Types (Hash32)

private theorem id_pure (value : α) : (pure value : Id α) = value := rfl
private theorem id_bind (value : α) (next : α → Id β) : value >>= next = next value := rfl

private theorem sha_plan_scope (job : Nat) (stage : Sha256.Batch.Stage) (inputs : List ByteArray) :
    (Sha256.Batch.plan job stage inputs).all (fun r => r.job == job) = true := by
  simp [Sha256.Batch.plan, Sha256.Batch.request, List.all_eq_true, List.mem_mapIdx]
  intros; subst_vars; rfl

private theorem sha_second_scope (job : Nat) (domain : Sha256.Batch.Domain) (inputs : List Sha256.Digest) :
    (Sha256.Batch.planSecond job domain inputs).all (fun r => r.job == job) = true := by
  simp [Sha256.Batch.planSecond, Sha256.Batch.request, List.all_eq_true, List.mem_mapIdx]
  intros; subst_vars; rfl

private theorem sha_round (sha : Sha256.Interpretation) (job : Nat) (domain : Sha256.Batch.Domain)
    (inputs : List ByteArray) :
    Sha256.Batch.runDoubleM (m := Id) (Staged.shaChannel job (Sha256.Batch.ideal sha)) job domain inputs =
      Sha256.Batch.runDoubleM (m := Id) (Sha256.Batch.ideal sha) job domain inputs := by
  by_cases h : inputs.all (fun input => decide (input.size ≤ Sha256.Batch.maxInputBytes)) = true
  · simp only [Sha256.Batch.runDoubleM, Sha256.Batch.planWithin, h, ↓reduceIte,
      id_bind, id_pure, Staged.shaChannel, sha_plan_scope, sha_second_scope]
  · simp [Sha256.Batch.runDoubleM, Sha256.Batch.planWithin, h]

private theorem sha_reduce (sha : Sha256.Interpretation) (job fuel level : Nat)
    (mutated : Bool) (nodes : List Hash32) :
    TransactionMerkle.reduceBatchesM (m := Id) (Staged.shaChannel job (Sha256.Batch.ideal sha)) job fuel level mutated nodes =
      TransactionMerkle.reduceBatchesM (m := Id) (Sha256.Batch.ideal sha) job fuel level mutated nodes := by
  induction fuel generalizing level mutated nodes with
  | zero => cases nodes with
    | nil => rfl
    | cons a xs => cases xs <;> rfl
  | succ fuel ih =>
    cases nodes with
    | nil => rfl
    | cons a xs =>
      cases xs with
      | nil => rfl
      | cons b xs =>
        simp only [TransactionMerkle.reduceBatchesM, id_bind, id_pure, sha_round]
        split
        · rfl
        · exact ih _ _ _

theorem transaction (sha : Sha256.Interpretation) (job : Nat) (nodes : List Hash32) :
    TransactionMerkle.reduceBatchesM (m := Id) (Staged.shaChannel job (Sha256.Batch.ideal sha)) job nodes.length 0 false nodes =
      .ok (TransactionMerkle.reduce sha nodes) := by
  rw [sha_reduce]
  exact TransactionMerkle.reduceBatches_truthful sha (Sha256.Batch.ideal sha) (Sha256.Batch.ideal_truthful sha) job nodes

private theorem auth_scope (job level : Nat) : (ordinal : Nat) → (nodes : List Hash32) →
    (AuthorizationMerkle.parentRequests job level ordinal nodes).all (fun r => r.job == job) = true
  | _, [] => rfl
  | _, [_] => rfl
  | ordinal, _ :: _ :: xs => by
    simp [AuthorizationMerkle.parentRequests, Blake2b256.Batch.request, auth_scope job level (ordinal + 1) xs]

private theorem auth_reduce (job fuel level : Nat) (nodes : List Hash32) :
    AuthorizationMerkle.reducePaddedM (m := Id) (Staged.blakeChannel job Staged.localBlake) job fuel level nodes =
      AuthorizationMerkle.reducePaddedM (m := Id) Staged.localBlake job fuel level nodes := by
  induction fuel generalizing level nodes with
  | zero => cases nodes with
    | nil => rfl
    | cons a xs => cases xs <;> rfl
  | succ fuel ih =>
    cases nodes with
    | nil => rfl
    | cons a xs =>
      cases xs with
      | nil => rfl
      | cons b xs =>
        simp only [AuthorizationMerkle.reducePaddedM, id_bind, id_pure, Staged.blakeChannel,
          auth_scope, ↓reduceIte]
        split <;> simp_all

theorem authorization (job : Nat) (leaves : List Hash32) (max : Nat) :
    AuthorizationMerkle.reduceM (m := Id) (Staged.blakeChannel job Staged.localBlake) job leaves max =
      AuthorizationMerkle.reduce Blake2b256.Model.hash leaves max := by
  have channel : AuthorizationMerkle.reduceM (m := Id) (Staged.blakeChannel job Staged.localBlake) job leaves max =
      AuthorizationMerkle.reduceM (m := Id) Staged.localBlake job leaves max := by
    simp only [AuthorizationMerkle.reduceM, id_pure]
    split <;> try rfl
    split <;> simp_all [auth_reduce]
  rw [channel]
  apply AuthorizationMerkle.reduceM_truthful
  intro requests
  simpa only [Staged.localBlake, Blake2b256.Batch.ideal] using Blake2b256.ideal_hash_truthful requests

end Zcash.Experimental.NU8.Block.IdealTrees
