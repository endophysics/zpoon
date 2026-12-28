module

public import Zcash.Pools.Sapling.Statement.Concrete

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance.SaplingOpening

open Zcash.Types Zcash.Pools.Sapling.Statement
open Zcash.Primitives.Pedersen (commit scaled)
open Zcash.Primitives.Pedersen.Protocol (noteCommit noteBits)

/-- The fixed-width fields in the committed message, not decoded recipient
objects. In particular the Output's transmission field is used as supplied. -/
structure Message where
  diversifiedBase : Hash32
  transmissionKey : Hash32
  value : UInt64
  deriving DecidableEq

def Message.bits (m : Message) : BitVec 582 :=
  noteBits m.diversifiedBase m.transmissionKey m.value

/-- Only the message layout is reversible, not its commitment. -/
theorem Message.bits_injective : Function.Injective Message.bits := by
  intro a b eq
  have payload := (BitVec.append_left_inj (63 : BitVec 6)).mp eq
  have points := congrArg (BitVec.extractLsb' 64 512) payload
  have value := congrArg (BitVec.extractLsb' 0 64) payload
  simp only [BitVec.extractLsb'_append_eq_left] at points
  simp only [BitVec.extractLsb'_append_eq_right] at value
  have recipient := congrArg (BitVec.extractLsb' 256 256) points
  have base := congrArg (BitVec.extractLsb' 0 256) points
  simp only [BitVec.extractLsb'_append_eq_left] at recipient
  simp only [BitVec.extractLsb'_append_eq_right] at base
  have value := UInt64.toBitVec_inj.mp value
  cases a; cases b
  cases base; cases recipient; cases value
  rfl

def outputMessage (w : OutputWitness) : Message :=
  ⟨w.diversifiedBase.representation, w.transmissionKey, w.value⟩

def spendMessage (w : SpendWitness) : Message :=
  ⟨w.diversifiedBase.representation, w.transmissionKey.representation, w.value⟩

def randomness (r : ScalarBits) : Int := Int.ofNat r.val % Int.ofNat jubjubR

/-- The randomness field describes the scalar action on the fixed subgroup
base; raw 252-bit representatives need not be equal. -/
structure Normalized where
  message : Message
  randomness : Int
  deriving DecidableEq

def outputOpening (w : OutputWitness) : Normalized :=
  ⟨outputMessage w, randomness w.noteRandomness⟩

def spendOpening (w : SpendWitness) : Normalized :=
  ⟨spendMessage w, randomness w.noteRandomness⟩

def commitment (m : Message) (r : ScalarBits) : Point :=
  noteCommit r m.diversifiedBase m.transmissionKey m.value

theorem commitment_of_randomness_eq (m : Message) {r s : ScalarBits}
    (same : randomness r = randomness s) : commitment m r = commitment m s := by
  have sameNat := congrArg Int.toNat same
  unfold randomness at sameNat
  unfold commitment noteCommit commit scaled
  rw [sameNat]

def outputCommitment (w : OutputWitness) : Point :=
  commitment (outputMessage w) w.noteRandomness

def spendCommitment (w : SpendWitness) : Point :=
  commitment (spendMessage w) w.noteRandomness

theorem outputEquation {i : OutputInputs} {w : OutputWitness}
    (h : OutputMeaning Coordinates.group Concrete.primitives i w) :
    i.cmu = (outputCommitment w).u := h.2.2.noteCommitment

theorem spendEquation {i : SpendInputs} {w : SpendWitness}
    (h : SpendMeaning Coordinates.group Concrete.primitives i w) :
    w.oldCommitment = spendCommitment w := h.2.2.noteCommitment

/-- Equality of the computed *full* note commitments is a consequence of
matching normalized openings. The converse is not a group law. -/
theorem commitmentsOfSameOpening {creator : OutputWitness} {spender : SpendWitness}
    (same : outputOpening creator = spendOpening spender) :
    outputCommitment creator = spendCommitment spender := by
  have message := congrArg Normalized.message same
  have r := congrArg Normalized.randomness same
  change outputMessage creator = spendMessage spender at message
  change randomness creator.noteRandomness = randomness spender.noteRandomness at r
  unfold outputCommitment spendCommitment
  rw [message]
  exact commitment_of_randomness_eq _ r

structure Agrees (creator : OutputWitness) (spender : SpendWitness) : Prop where
  opening : outputOpening creator = spendOpening spender
  point : outputCommitment creator = spender.oldCommitment

theorem Agrees.message {creator : OutputWitness} {spender : SpendWitness}
    (h : Agrees creator spender) : outputMessage creator = spendMessage spender :=
  congrArg Normalized.message h.opening

theorem Agrees.bits {creator : OutputWitness} {spender : SpendWitness}
    (h : Agrees creator spender) : (outputMessage creator).bits = (spendMessage spender).bits :=
  congrArg Message.bits h.message

theorem Agrees.randomness {creator : OutputWitness} {spender : SpendWitness}
    (h : Agrees creator spender) : randomness creator.noteRandomness = randomness spender.noteRandomness :=
  congrArg Normalized.randomness h.opening

/-- Only after the committed transmission bytes agree does the Spend's
represented point furnish a decoding of the Output transmission field. -/
theorem Agrees.transmissionDecodes {creator : OutputWitness} {spender : SpendWitness}
    {i : SpendInputs} (h : Agrees creator spender)
    (spend : SpendMeaning Coordinates.group Concrete.primitives i spender) :
    spender.transmissionKey.Decodes creator.transmissionKey ∧ spender.transmissionKey.WellFormed :=
  ⟨(congrArg Message.transmissionKey h.message).symm, spend.2.1.2.1⟩

/-- These two actual full points share an extraction, not a full point. -/
structure ExtractionAmbiguity (creator : OutputWitness) (spender : SpendWitness) : Prop where
  extraction : (outputCommitment creator).u = spender.oldCommitment.u
  points : outputCommitment creator ≠ spender.oldCommitment

/-- This particular witness pair yields one full commitment despite a
distinct committed message or normalized randomness. -/
structure BindingFailure (creator : OutputWitness) (spender : SpendWitness) : Prop where
  point : outputCommitment creator = spender.oldCommitment
  openings : outputOpening creator ≠ spendOpening spender

theorem BindingFailure.difference {creator : OutputWitness} {spender : SpendWitness}
    (h : BindingFailure creator spender) : outputMessage creator ≠ spendMessage spender ∨
      randomness creator.noteRandomness ≠ randomness spender.noteRandomness := by
  by_cases msg : outputMessage creator = spendMessage spender
  · exact Or.inr fun r => h.openings (by simp only [outputOpening, spendOpening, msg, r])
  · exact Or.inl msg

theorem BindingFailure.inputDifference {creator : OutputWitness} {spender : SpendWitness}
    (h : BindingFailure creator spender) : (outputMessage creator).bits ≠ (spendMessage spender).bits ∨
      randomness creator.noteRandomness ≠ randomness spender.noteRandomness :=
  h.difference.imp (fun ne same => ne (Message.bits_injective same)) id

/-- Use the decoder at the original creator row and the canonical wire
encoding at the allocated leaf. Neither equality promotes `u` to a point. -/
theorem openingOrFailure {o : OutputInputs} {i : SpendInputs} {creator : OutputWitness}
    {spender : SpendWitness} {cmu : Hash32}
    (creatorMeaning : OutputMeaning Coordinates.group Concrete.primitives o creator)
    (spendMeaning : SpendMeaning Coordinates.group Concrete.primitives i spender)
    (decoded : decodeBase cmu = some o.cmu) (wire : cmu = encodeBase spender.oldCommitment.u) :
    Agrees creator spender ∨ ExtractionAmbiguity creator spender ∨ BindingFailure creator spender := by
  have extraction : (outputCommitment creator).u = spender.oldCommitment.u := by
    rw [wire, decodeBase_encodeBase] at decoded
    exact (outputEquation creatorMeaning).symm.trans (Option.some.inj decoded).symm
  by_cases same : outputOpening creator = spendOpening spender
  · exact Or.inl ⟨same, (commitmentsOfSameOpening same).trans (spendEquation spendMeaning).symm⟩
  · by_cases point : outputCommitment creator = spender.oldCommitment
    · exact Or.inr (Or.inr ⟨point, same⟩)
    · exact Or.inr (Or.inl ⟨extraction, point⟩)

theorem agreeOfExclusions {o : OutputInputs} {i : SpendInputs} {creator : OutputWitness}
    {spender : SpendWitness} {cmu : Hash32}
    (creatorMeaning : OutputMeaning Coordinates.group Concrete.primitives o creator)
    (spendMeaning : SpendMeaning Coordinates.group Concrete.primitives i spender)
    (decoded : decodeBase cmu = some o.cmu) (wire : cmu = encodeBase spender.oldCommitment.u)
    (unambiguous : ¬ ExtractionAmbiguity creator spender) (binding : ¬ BindingFailure creator spender) :
    Agrees creator spender := by
  rcases openingOrFailure creatorMeaning spendMeaning decoded wire with h | h | h
  · exact h
  · exact (unambiguous h).elim
  · exact (binding h).elim

end Zcash.Validation.Historical.UtxoProvenance.SaplingOpening
