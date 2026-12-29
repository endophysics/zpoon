module

public import Zcash.Pools.Sapling.Circuit.GadgetValueRows

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit

open Statement Statement.Jubjub R1CS GadgetRows
open Zcash.Types
open Zcash.Primitives.Pedersen (pointSpec affine commitSpec)
open Zcash.Primitives.Pedersen.Protocol (noteBits noteRandomness noteCommit_refines segmentMeaning)

structure AdditionRegion where
  left : XY
  right : XY
  row : Nat
  aux : Nat

def AdditionRegion.out (loc : AdditionRegion) : XY := adjacentPair (loc.aux + 4)

def AdditionRegion.rows (loc : AdditionRegion) : List Constraint :=
  add loc.left loc.right loc.out (.aux loc.aux) (.aux (loc.aux+1)) (.aux (loc.aux+2)) (.aux (loc.aux+3))

def AdditionRegion.matches (loc : AdditionRegion) (s : System) : Bool := matchesRegion s loc.row loc.rows

theorem AdditionRegion.reads (loc : AdditionRegion) {s : System} {a : Assignment}
    {p q : Affine} (hs : Satisfied s a) (hm : loc.matches s = true)
    (hp : Reads a.get loc.left p) (hq : Reads a.get loc.right q) : Reads a.get loc.out (p + q) :=
  add_reads a.get (assignment_one hs) hp hq (holds_region hs hm)

structure NoteRegion where
  randomness : FixedRegion 252
  content : XY
  addRow : Nat
  addAux : Nat

def NoteRegion.addition (loc : NoteRegion) : AdditionRegion :=
  ⟨loc.content, loc.randomness.out, loc.addRow, loc.addAux⟩

def NoteRegion.matches (loc : NoteRegion) (s : System) : Bool :=
  loc.randomness.matches s && loc.addition.matches s

/-- The selected note commitment randomization when the content-hash rows
    have supplied the associated Pedersen point on the same assignment. -/
theorem NoteRegion.reads (loc : NoteRegion) {s : System} {a : Assignment}
    (hs : Satisfied s a) (hm : loc.matches s = true) (hbase : loc.randomness.base = affine noteRandomness)
    {gd pkd : Hash32} {value : UInt64}
    (hh : Reads a.get loc.content (pointSpec (noteBits gd pkd value) segmentMeaning)) :
    loc.addition.out.read a.get =
      Concrete.primitives.noteCommit (readWord a.get loc.randomness.bits).toFin gd pkd value := by
  simp only [NoteRegion.matches, Bool.and_eq_true] at hm
  have rc := loc.randomness.reads (by decide) hs hm.1
  have out := loc.addition.reads hs hm.2 hh rc
  rw [out.point, hbase]
  change _ = Zcash.Primitives.Pedersen.Protocol.noteCommit (readWord a.get loc.randomness.bits).toFin gd pkd value
  rw [noteCommit_refines, commitSpec]
  congr 2

def outputNoteRegion : NoteRegion :=
  ⟨⟨outputLayout.noteRandomness, 6818, 7070, 7065, affine noteRandomness⟩,
   adjacentPair 6811, 7820, 7815⟩

def spendNoteRegion : NoteRegion :=
  ⟨⟨spendLayout.noteRandomness, 31661, 31913, 31857, affine noteRandomness⟩,
   adjacentPair 31603, 32663, 32607⟩

def outputNoteMatches (s : System) : Bool :=
  outputNoteRegion.matches s && matchesRegion s 7826 [inputize (.primary 5) outputNoteRegion.addition.out.x]

theorem output_cmu_of_rows {s : System} {a : Assignment} (hs : Satisfied s a)
    (hm : outputNoteMatches s = true)
    (hh : let w := outputWitness a.get
      Reads a.get outputNoteRegion.content
        (pointSpec (noteBits w.diversifiedBase.representation w.transmissionKey w.value) segmentMeaning)) :
    let w := outputWitness a.get
    ofField (a.get (.primary 5)) =
      (Concrete.primitives.noteCommit w.noteRandomness w.diversifiedBase.representation w.transmissionKey w.value).u := by
  simp only [outputNoteMatches, Bool.and_eq_true] at hm
  dsimp only at hh ⊢
  have cm := outputNoteRegion.reads hs hm.1 rfl hh
  have row := (holds_single ..).mp (holds_region hs hm.2)
  have input := (inputize_holds _ (assignment_one hs) ..).mp row
  apply toField_injective
  rw [toField_ofField]
  exact input.trans ((XY.read_x ..).symm.trans (congrArg (toField ∘ Point.u) cm))

theorem spend_cm_of_rows {s : System} {a : Assignment} (hs : Satisfied s a)
    (hm : spendNoteRegion.matches s = true)
    (hh : let w := spendWitness a.get
      Reads a.get spendNoteRegion.content
        (pointSpec (noteBits w.diversifiedBase.representation w.transmissionKey.representation w.value) segmentMeaning)) :
    let w := spendWitness a.get
    w.oldCommitment = Concrete.primitives.noteCommit w.noteRandomness w.diversifiedBase.representation
      w.transmissionKey.representation w.value :=
  spendNoteRegion.reads hs hm rfl hh

end Zcash.Pools.Sapling.Circuit
