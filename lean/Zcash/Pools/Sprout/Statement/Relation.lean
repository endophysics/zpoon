module

public import Zcash.Pools.Sprout.Statement.Primitives
public import Zcash.Pools.Sprout.NoteTree.Codec
public import Zcash.Validation.Historical.JoinSplitPlan.Inputs

@[expose] public section

namespace Zcash.Pools.Sprout.Statement

open Zcash.Types
open Zcash.Validation.Historical.JoinSplitPlan (PublicInputs)

/-- Siblings are ordered from the leaf towards the root. The least significant
position bit selects the side at the leaf; it is not the top branch bit. -/
structure AuthenticationPath where
  siblings : Vector Hash32 NoteTree.depth
  position : Fin (2 ^ NoteTree.depth)

def AuthenticationPath.root (path : AuthenticationPath) (leaf : Hash32) : Hash32 :=
  (List.finRange NoteTree.depth).foldl (fun node level =>
    let sibling := path.siblings.get level
    if path.position.val.testBit level.val then NoteTree.compress sibling node
    else NoteTree.compress node sibling) leaf

structure OldNote where
  note : Note
  secret : SpendingSecret
  path : AuthenticationPath
  enforcePath : Bool

/-- Every slot exists, including zero-valued old notes. The new-rho seed is
shared by exactly the two outputs. Witnesses are never supplied to validators. -/
structure Witness where
  old : Slot → OldNote
  new : Slot → Note
  phi : RhoSeed

def nullifierAt (p : PublicInputs) (i : Slot) : Hash32 :=
  if i = 0 then p.nullifier0 else p.nullifier1

def macAt (p : PublicInputs) (i : Slot) : Hash32 :=
  if i = 0 then p.mac0 else p.mac1

def commitmentAt (p : PublicInputs) (i : Slot) : Hash32 :=
  if i = 0 then p.commitment0 else p.commitment1

def Witness.oldValue (w : Witness) : Nat :=
  (w.old 0).note.value.toNat + (w.old 1).note.value.toNat

def Witness.newValue (w : Witness) : Nat :=
  (w.new 0).value.toNat + (w.new 1).value.toNat

def publicDelta (p : PublicInputs) : Int := (p.vpubOld.toNat : Int) - p.vpubNew.toNat

def Witness.hiddenDelta (w : Witness) : Int := (w.newValue : Int) - w.oldValue

/-- Integer equality and the *common* sum's `ValueType` bound are both
necessary. No individual checked conversion or field equality implies this. -/
structure Balance (p : PublicInputs) (w : Witness) : Prop where
  conserved : p.vpubOld.toNat + w.oldValue = p.vpubNew.toNat + w.newValue
  inValueType : p.vpubOld.toNat + w.oldValue < 2 ^ 64

theorem Balance.hiddenDelta {p w} (h : Balance p w) : w.hiddenDelta = publicDelta p := by
  have conserved := h.conserved
  unfold Witness.hiddenDelta publicDelta
  omega

/-- The intended protocol relation (Sprout JoinSplit Statement), not the
verification algorithm or the historical proof system's security claim.
Nonzero old values require membership. The flag gates only the membership
clause; it never gates nullifiers, spend authority, or MACs. -/
structure Holds (p : PublicInputs) (w : Witness) : Prop where
  membership : ∀ i, (w.old i).enforcePath = true →
    (w.old i).path.root (w.old i).note.commitment = p.anchor
  enforcement : ∀ i, (w.old i).note.value ≠ 0 → (w.old i).enforcePath = true
  balance : Balance p w
  nullifierIntegrity : ∀ i, nullifierAt p i = prfNf (w.old i).secret (w.old i).note.rho
  spendAuthority : ∀ i, (w.old i).note.addressKey = prfAddr (w.old i).secret 0
  nonMalleability : ∀ i, macAt p i = prfMac (w.old i).secret i p.hSig
  newRho : ∀ i, (w.new i).rho = prfRho w.phi i p.hSig
  newCommitment : ∀ i, commitmentAt p i = (w.new i).commitment

def Satisfiable (p : PublicInputs) : Prop := ∃ w, Holds p w

end Zcash.Pools.Sprout.Statement
