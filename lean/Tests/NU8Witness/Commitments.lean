module
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Fold

public import Tests.NU8Witness.Digests

@[expose] public section

namespace Tests.NU8Witness
open Zcash.Primitives Zcash.Commitments Zcash.Transaction
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem transactions {m : Meaning} (calls : Calls m) (b : Bool) :
    TransactionMerkle.TreeSpec m.sha ((block b).rows.map Block.Row.txid) (block b).transactionTree := by
  cases b
  · have leaf : (coinRow false).txid = merkle false := by decide +kernel
    change TransactionMerkle.TreeSpec m.sha [(coinRow false).txid] ⟨merkle false,false⟩
    rw [leaf]; exact .singleton
  · let nodes := [(coinRow true).txid, spendRow.txid]
    have preimage : TransactionMerkle.ParentInput (coinRow true).txid spendRow.txid =
        coinId500.val ++ spendId.val := by decide +kernel
    have parent : TransactionMerkle.Parent m.sha (coinRow true).txid spendRow.txid (merkle true) := by
      refine ⟨pairHash,pairRoot,?_,calls.root.symm,by decide +kernel⟩
      rw [preimage,calls.pair]
    have unique : TransactionMerkle.legacyTailMutationAt nodes = false := by decide +kernel
    have tree := TransactionMerkle.TreeSpec.step (nodes := nodes) (by decide)
      (.pair parent .empty) .singleton
    rw [unique] at tree
    exact tree

private theorem unpadded (xs : List Zcash.Types.Hash32) (power : xs.length.isPowerOfTwo) :
    AuthorizationMerkle.paddedLeaves xs = xs := by
  have le : AuthorizationMerkle.paddedLength xs ≤ xs.length :=
    Nat.nextPowerOfTwo_le (Nat.le_refl _) power
  simp [AuthorizationMerkle.paddedLeaves, Nat.sub_eq_zero_of_le le]

private theorem authorization (b : Bool) : AuthorizationMerkle.TreeSpec Blake2b256.Model.hash
    ((block b).rows.map Block.Row.authorization) (authRoot b) := by
  cases b
  · have leaf : (coinRow false).authorization = authRoot false := by decide +kernel
    change AuthorizationMerkle.TreeSpec _ [(coinRow false).authorization] _
    rw [leaf]
    refine ⟨_,AuthorizationMerkle.padding_paddedLeaves _ (by simp),?_⟩
    rw [unpadded _ (by decide)]
    exact .singleton
  · change AuthorizationMerkle.TreeSpec _ [(coinRow true).authorization,spendRow.authorization] _
    refine ⟨_,AuthorizationMerkle.padding_paddedLeaves _ (by simp),?_⟩
    rw [unpadded _ (by decide)]
    exact .step (by decide) (.pair authPair .empty) .singleton

theorem matchHeader (b : Bool) : Block.HeaderMatch Blake2b256.Model.hash
    (flight b).context.block (block b) (checked b) := by
  refine ⟨rfl,rfl,?_,?_,rfl,combine_eq b,rfl⟩
  · change (0x42e13092 : Nat) ≠ 0; decide
  · intro t h
    cases b <;> simp only [block,view,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,
      or_false] at h
    · subst t; rfl
    · rcases h with rfl | rfl <;> rfl

private theorem projectedRows (sha : Sha256.Interpretation) (b : Bool) :
    (block b).rows = (flight b).plan.items.zipIdx.map (Block.project sha Blake2b256.Model.hash (gen b)) := by
  cases b <;> simp only [flight,block,Bool.false_eq_true,↓reduceIte,List.zipIdx,List.map_cons,List.map_nil,
    Block.project,cbId_eq,cbAuth_eq,spendId_eq,spendAuth_eq,coinRow,spendRow]

theorem constructible (b : Bool) {m : Meaning} (calls : Calls m)
    (resources : ∀ item ∈ (flight b).plan.items, ItemFits 2000000 item) :
    Constructible m.sha ⟨⟨(raw b).raw,0,(raw b).raw.size⟩,gen b,2000000,2000000⟩
      (flight b).plan (block b) := by
  refine ⟨rfl,?_,?_,projectedRows m.sha b,?_,?_,?_,?_,?_,resources,transactions calls b,
    authorization b,?_,?_⟩
  · cases b <;> rfl
  · change (flight b).plan.items.length ≤ 2000000
    cases b <;> decide +kernel
  · cases b
    · exact congrArg MixedBlockProjection.fingerprintValue calls.fingerprint0.symm
    · exact congrArg MixedBlockProjection.fingerprintValue calls.fingerprint1.symm
  · cases b
    · change headerId false = MixedBlockProjection.digestWireValue
        (m.sha (m.sha (bytes499.extract 0 1487)).val)
      rw [calls.header0,calls.id0]; decide +kernel
    · change headerId true = MixedBlockProjection.digestWireValue
        (m.sha (m.sha (bytes500.extract 0 1487)).val)
      rw [calls.header1,calls.id1]; decide +kernel
  · cases b <;> decide +kernel
  · cases b <;> decide +kernel
  · intro i hi
    cases b <;> simp only [flight,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,
      or_false] at hi
    · subst i; trivial
    · rcases hi with rfl | rfl <;> trivial
  · exact List.cons_ne_nil _ _
  · apply Nat.nextPowerOfTwo_le
    · cases b <;> decide +kernel
    · decide

end Tests.NU8Witness
