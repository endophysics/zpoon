module

public import Zcash.Chain.Historical.SaplingLifecycle.Opening

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance.SaplingNullifier

open Zcash.Types Zcash.Primitives Zcash.Pools.Sapling.Statement

/-- The selected preimage is exactly canonical encoded `nk || rho`.
Here `rho` comes from mixing the full old commitment at the witness position. -/
def preimage (w : SpendWitness) : ByteArray := (Concrete.derive w).nfMessage

theorem preimageBytes (w : SpendWitness) :
    preimage w = (Concrete.nullifierKeyPoint w.provingKey).representation.toWireBytes ++
      (Concrete.mix w.oldCommitment w.path.position).representation.toWireBytes := by
  let nk := (Concrete.nullifierKeyPoint w.provingKey).representation
  let rho := (Concrete.mix w.oldCommitment w.path.position).representation
  change SaplingPRF.message nk rho = nk.toWireBytes ++ rho.toWireBytes
  exact SaplingPRF.message_eq nk rho

/-- Only the forward, deterministic implication. No hash injectivity is used. -/
theorem repeatPreimage {a b : SpendWitness} (same : preimage a = preimage b) :
    (Concrete.derive a).nullifier = (Concrete.derive b).nullifier := by
  let digest (raw : ByteArray) : Hash32 :=
    let h := Blake2s256.hash SaplingPRF.nfPersonalization raw
    Hash32.ofWireBytes32 h.val h.property
  change digest (preimage a) = digest (preimage b)
  exact congrArg digest same

theorem publicRepeat {i j : SpendInputs} {a b : SpendWitness}
    (first : Concrete.SpendEquations i a) (second : Concrete.SpendEquations j b)
    (same : preimage a = preimage b) : i.nullifier = j.nullifier :=
  first.nullifier.trans ((repeatPreimage same).trans second.nullifier.symm)

/-- Explicit consistency of the encoded proving-base action. Neither the
creator's Output nor either SpendAuth signature asserts this equality. -/
def KeyConsistent (a b : SpendWitness) : Prop :=
  (Concrete.nullifierKeyPoint a.provingKey).representation =
    (Concrete.nullifierKeyPoint b.provingKey).representation

/-- One sufficient key premise is equality of the proving scalar residues;
no raw representative uniqueness or key recovery is required. -/
theorem keyOfProvingResidue {a b : SpendWitness}
    (same : Int.ofNat a.provingKey.val % Int.ofNat jubjubR = Int.ofNat b.provingKey.val % Int.ofNat jubjubR) :
    KeyConsistent a b := by
  unfold KeyConsistent
  rw [← Concrete.nullifierKeyPoint_mod a.provingKey, ← Concrete.nullifierKeyPoint_mod b.provingKey, same]

/-- The numeric position here is the allocated note's position, not a
Spend ordinal. Matching openings to one creator supply the full point;
position and key consistency separately supply the rest of the preimage. -/
theorem sameNotePreimage {creator : OutputWitness} {a b : SpendWitness} {position : Nat}
    (first : SaplingOpening.Agrees creator a) (second : SaplingOpening.Agrees creator b)
    (posA : a.path.position.toNat = position) (posB : b.path.position.toNat = position)
    (keys : KeyConsistent a b) : preimage a = preimage b := by
  have point := first.point.symm.trans second.point
  have pos := UInt32.toNat_inj.mp (posA.trans posB.symm)
  unfold KeyConsistent at keys
  rw [preimageBytes, preimageBytes, keys, point, pos]

end Zcash.Validation.Historical.UtxoProvenance.SaplingNullifier
