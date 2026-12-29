module

public import Zcash.Pools.Sprout.Statement.Opening
public import Zcash.Pools.Sprout.Statement.Relation

@[expose] public section

namespace Zcash.Pools.Sprout.Statement

open Zcash.Types

private theorem prfHead_toNat (domain : Fin 16) (secret : SpendingSecret) :
    (prfHead domain secret).toNat = secret.toNat % 16 + 16 * domain.val +
      256 * (secret.toNat / 16) := by
  simp only [prfHead, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have secretBound := secret.isLt
  have domainBound := domain.isLt
  omega

/-- Inserting the domain nibble preserves all 252 secret bits. This is a
property of the block encoding, not an injectivity claim about compression. -/
theorem prfHead_injective (domain : Fin 16) {a b : SpendingSecret}
    (same : prfHead domain a = prfHead domain b) : a = b := by
  have words := congrArg BitVec.toNat same
  rw [prfHead_toNat, prfHead_toNat] at words
  apply BitVec.eq_of_toNat_eq
  omega

/-- Two distinct address-PRF inputs at the exact spend-authority tag zero.
The right half of each compression block is the same zero word. -/
structure AddressPrfCollision (a b : SpendingSecret) : Prop where
  distinctSecrets : a ≠ b
  distinctHeads : prfHead addrDomain a ≠ prfHead addrDomain b
  sameAddress : prfAddr a 0 = prfAddr b 0

theorem secret_eq_or_addressPrf_collision {a b : SpendingSecret}
    (same : prfAddr a 0 = prfAddr b 0) : a = b ∨ AddressPrfCollision a b := by
  by_cases equal : a = b
  · exact Or.inl equal
  · exact Or.inr ⟨equal, fun heads => equal (prfHead_injective addrDomain heads), same⟩

/-- The selected creator opening comes from its own satisfying assignment;
commitment equality alone does not assert that a creator assignment exists. -/
theorem Holds.opening_eq_or_collision {p w} (creator : Holds p w) (i : Slot)
    (old : Note) (commitment : old.commitment = commitmentAt p i) :
    old = w.new i ∨ old.CommitmentCollision (w.new i) :=
  Note.eq_or_commitment_collision (commitment.trans (creator.newCommitment i))

/-- Note agreement can supply `sameAddress`, but only spend authority on both
assignments supplies the relation from each address to its own secret. -/
theorem Holds.secret_eq_or_collision {p w q v} (first : Holds p w) (second : Holds q v)
    (i j : Slot) (sameAddress : (w.old i).note.addressKey = (v.old j).note.addressKey) :
    (w.old i).secret = (v.old j).secret ∨ AddressPrfCollision (w.old i).secret (v.old j).secret :=
  secret_eq_or_addressPrf_collision
    ((first.spendAuthority i).symm.trans (sameAddress.trans (second.spendAuthority j)))

/-- Only the concrete nullifier preimage matters, even for zero-valued slots
and different public inputs, anchors, slots or proof revisions. -/
theorem Holds.nullifier_eq_of_preimage {p w q v} (first : Holds p w) (second : Holds q v)
    (i j : Slot) (secret : (w.old i).secret = (v.old j).secret)
    (rho : (w.old i).note.rho = (v.old j).note.rho) : nullifierAt p i = nullifierAt q j := by
  rw [first.nullifierIntegrity i, second.nullifierIntegrity j, secret, rho]

structure SameCreatorAgreement (first second : OldNote) (created : Note) : Prop where
  firstOpening : first.note = created
  secondOpening : second.note = created
  sameSecret : first.secret = second.secret

/-- The exact alternatives to agreement for two openings compared to one
selected creator output. No unconditional injectivity assumption is used. -/
def SameCreatorCollision (first second : OldNote) (created : Note) : Prop :=
  first.note.CommitmentCollision created ∨ second.note.CommitmentCollision created ∨
    AddressPrfCollision first.secret second.secret

/-- The caller identifies one creator slot and supplies the commitment bridge
for each spend. This theorem does not establish occurrence identity or any
of the three proof/circuit conditions that yielded the satisfying assignments. -/
theorem Holds.same_creator_or_collision {p w q v r u} (first : Holds p w) (second : Holds q v)
    (creator : Holds r u) (i j k : Slot)
    (firstLeaf : (w.old i).note.commitment = commitmentAt r k)
    (secondLeaf : (v.old j).note.commitment = commitmentAt r k) :
    SameCreatorAgreement (w.old i) (v.old j) (u.new k) ∨
      SameCreatorCollision (w.old i) (v.old j) (u.new k) := by
  rcases creator.opening_eq_or_collision k (w.old i).note firstLeaf with left | leftCollision
  · rcases creator.opening_eq_or_collision k (v.old j).note secondLeaf with right | rightCollision
    · have address := congrArg Note.addressKey (left.trans right.symm)
      rcases first.secret_eq_or_collision second i j address with secret | keyCollision
      · exact Or.inl ⟨left, right, secret⟩
      · exact Or.inr (Or.inr (Or.inr keyCollision))
    · exact Or.inr (Or.inr (Or.inl rightCollision))
  · exact Or.inr (Or.inl leftCollision)

theorem Holds.nullifier_eq_or_opening_collision {p w q v r u} (first : Holds p w)
    (second : Holds q v) (creator : Holds r u) (i j k : Slot)
    (firstLeaf : (w.old i).note.commitment = commitmentAt r k)
    (secondLeaf : (v.old j).note.commitment = commitmentAt r k) :
    nullifierAt p i = nullifierAt q j ∨ SameCreatorCollision (w.old i) (v.old j) (u.new k) :=
  (first.same_creator_or_collision second creator i j k firstLeaf secondLeaf).imp
    (fun agree => first.nullifier_eq_of_preimage second i j agree.sameSecret
      (congrArg Note.rho (agree.firstOpening.trans agree.secondOpening.symm))) id

end Zcash.Pools.Sprout.Statement
