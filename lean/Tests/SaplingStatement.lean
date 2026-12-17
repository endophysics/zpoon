module

public import Zcash.Pools.Sapling.Statement.Proofs

@[expose] public section

namespace Tests.SaplingStatement
open Zcash.Types Zcash.Pools.Sapling.Statement

def point (n : Nat) : Point := ⟨baseOfNat n, baseOfNat n, BitVec.ofNat 256 n⟩
def toyGroup : GroupOps where
  identity := point 0
  add := fun _ b => b
  neg := id
  scale := fun _ p => p
  valueBase := point 1
  randomnessBase := point 1
  spendBase := point 1
  provingBase := point 1

def toyPrimitives : Primitives where
  positionBase := point 1
  noteCommit := fun _ _ _ _ => point 1
  prfNf := fun _ b => b
  crhIvk := fun _ _ => 0
  merkleCRH := fun _ _ _ => baseOfNat 2

def path : MerklePath := ⟨List.replicate 32 0, by decide, 0⟩
def spendWitness : SpendWitness := ⟨path, point 1, point 1, 0, 0, point 1, 0, 0, point 1, 0⟩
def spendInput : SpendInputs := ⟨baseOfNat 99, point 1, 1, point 1⟩
def outputWitness : OutputWitness := ⟨point 1, 0xffff, 0, 0, 0, 0⟩
def outputInput : OutputInputs := ⟨point 1, baseOfNat 1, point 1⟩

-- Zero waives the deliberately wrong path, but no other relation clause.
theorem zeroSpend : SpendRelation toyGroup toyPrimitives spendInput spendWitness := by
  constructor <;> first | exact Or.inl rfl | decide

theorem outputWithUninterpretedRecipient : OutputRelation toyGroup toyPrimitives outputInput outputWitness := by
  constructor <;> decide

theorem wrongNullifier : ¬ SpendRelation toyGroup toyPrimitives { spendInput with nullifier := 2 } spendWitness := by
  intro h
  have := h.nullifierIntegrity
  contradiction

theorem wrongOutputEpk : ¬ OutputRelation toyGroup toyPrimitives { outputInput with ephemeralKey := point 2 } outputWitness := by
  intro h
  have := h.ephemeralIntegrity
  contradiction

-- The noncanonical 255-bit representative q denotes field zero at a layer.
theorem noncanonicalIntermediate :
    MerkleWalk toyPrimitives 0 0 (baseOfNat 0) [0] (baseOfNat 2) := by
  refine ⟨⟨jubjubQ, by decide⟩, ?_, ?_⟩
  · decide
  · rfl

theorem fieldBoundary : decodeBase (BitVec.ofNat 256 jubjubQ) = none := by decide

theorem highNullifierBits :
    (SpendInputs.instanceValues { spendInput with nullifier := BitVec.ofNat 256 (3 * 2^254 + 17) }).drop 5 =
      [baseOfNat 17, baseOfNat 3] := by decide

theorem explicitLeadingOne : spendInput.primaryInputs = 1 :: spendInput.instanceValues := rfl

theorem toyWalkTwo (n level position : Nat) :
    MerkleWalk toyPrimitives level position (baseOfNat 2)
      (List.replicate n 0) (baseOfNat 2) := by
  induction n generalizing level position with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, MerkleWalk]
    refine ⟨2, rfl, ?_⟩
    split <;> exact ih _ _

theorem nonzeroSpend : SpendRelation toyGroup toyPrimitives
    { spendInput with anchor := baseOfNat 2 } { spendWitness with value := 1 } := by
  constructor
  · rfl
  · right
    change MerkleWalk toyPrimitives 31 0 (baseOfNat 1)
      (List.replicate 32 0) (baseOfNat 2)
    simp only [List.replicate_succ, MerkleWalk]
    exact ⟨1, rfl, toyWalkTwo 31 30 0⟩
  all_goals decide

theorem toyWalkResult (level position : Nat) (node anchor : BaseField)
    (sibling : MerkleBits) (rest : List MerkleBits)
    (h : MerkleWalk toyPrimitives level position node (sibling :: rest) anchor) :
    anchor = baseOfNat 2 := by
  induction rest generalizing level position node with
  | nil =>
    obtain ⟨_, _, h⟩ := h
    simp only [MerkleWalk] at h
    split at h <;> exact h.symm
  | cons next rest ih =>
    obtain ⟨_, _, h⟩ := h
    split at h <;> exact ih _ _ _ h

theorem nonzeroWrongPath : ¬ SpendRelation toyGroup toyPrimitives spendInput
    { spendWitness with value := 1 } := by
  intro h
  rcases h.pathValidity with zero | walk
  · contradiction
  · have impossible := toyWalkResult 31 0 (baseOfNat 1) (baseOfNat 99) 0
      (List.replicate 31 0) walk
    contradiction

theorem wrongSpendNote : ¬ SpendRelation toyGroup toyPrimitives spendInput
    { spendWitness with oldCommitment := point 2 } := by
  intro h
  have := h.noteCommitment
  contradiction

theorem wrongSpendValue : ¬ SpendRelation toyGroup toyPrimitives
    { spendInput with cv := point 2 } spendWitness := by
  intro h
  have := h.valueCommitment
  contradiction

theorem wrongSpendAuthority : ¬ SpendRelation toyGroup toyPrimitives
    { spendInput with rk := point 2 } spendWitness := by
  intro h
  have := h.spendAuthority
  contradiction

theorem wrongSpendAddress : ¬ SpendRelation toyGroup toyPrimitives spendInput
    { spendWitness with transmissionKey := point 2 } := by
  intro h
  have := h.addressIntegrity
  contradiction

theorem wrongSpendBase : ¬ SpendRelation toyGroup toyPrimitives spendInput
    { spendWitness with diversifiedBase := point 0, transmissionKey := point 0 } := by
  intro h
  have := h.baseNonSmall
  contradiction

theorem wrongAuthorizationBase : ¬ SpendRelation toyGroup toyPrimitives spendInput
    { spendWitness with authorizationKey := point 0 } := by
  intro h
  have := h.authorizationNonSmall
  contradiction

theorem wrongOutputNote : ¬ OutputRelation toyGroup toyPrimitives
    { outputInput with cmu := baseOfNat 2 } outputWitness := by
  intro h
  have := h.noteCommitment
  contradiction

theorem wrongOutputValue : ¬ OutputRelation toyGroup toyPrimitives
    { outputInput with cv := point 2 } outputWitness := by
  intro h
  have := h.valueCommitment
  contradiction

theorem wrongOutputBase : ¬ OutputRelation toyGroup toyPrimitives
    { outputInput with ephemeralKey := point 0 }
    { outputWitness with diversifiedBase := point 0 } := by
  intro h
  have := h.baseNonSmall
  contradiction

def torsionGroup : GroupOps := { toyGroup with
  scale := fun n p => if n = 8 then point 0 else p }

theorem nonidentityCanBeSmall : point 1 ≠ torsionGroup.identity ∧
    torsionGroup.nonSmall (point 1) = false := by decide

theorem fullWidthValue : (18446744073709551615 : UInt64).toNat = 2^64 - 1 := by decide
theorem noncanonicalScalarRepresentative : jubjubR < (2^252) := by decide

def jubjubIdentity : Point := ⟨0, 1, 1⟩
theorem identityCurveAndEncoding : jubjubIdentity.WellFormed := by
  constructor
  · unfold Point.OnCurve
    decide
  · unfold Point.Canonical
    decide
theorem rejectIdentitySignBit :
    ¬ ({ jubjubIdentity with representation := BitVec.ofNat 256 (2^255 + 1) } : Point).Canonical := by
  unfold Point.Canonical
  decide

def zeroDigest : Zcash.Primitives.Blake2b256.Digest :=
  ⟨ByteArray.mk (Array.replicate 32 0), by decide⟩
def zeroSignature : ByteArray := (ByteArray.mk (Array.replicate 64 0)).set! 0 1
def toyRed : RedJubjubPrimitives where
  decodePoint := fun _ => some jubjubIdentity
  challenge := fun _ _ _ => 0

theorem redjubjubSpendPositive :
    RedJubjub.SpendValid toyGroup toyRed (point 0) zeroDigest zeroSignature := by
  refine ⟨by decide, jubjubIdentity, 1, 0, ?_, ?_, ?_, identityCurveAndEncoding, ?_, ?_, ?_⟩ <;> decide

theorem redjubjubBindingPositive :
    RedJubjub.BindingValid toyGroup toyRed (point 0) zeroDigest zeroSignature := by
  refine ⟨by decide, jubjubIdentity, 1, 0, ?_, ?_, ?_, identityCurveAndEncoding, ?_, ?_, ?_⟩ <;> decide

theorem redjubjubRejectsShort :
    ¬ RedJubjub.SpendValid toyGroup toyRed (point 0) zeroDigest ByteArray.empty := by
  intro h
  have := h.1
  contradiction

def distinctPoint (u v : Nat) : Point :=
  ⟨baseOfNat u, baseOfNat v, BitVec.ofNat 256 (u + 256*v)⟩

theorem spendEncodingOrder :
    (SpendInputs.mk (baseOfNat 5) (distinctPoint 3 4)
      (BitVec.ofNat 256 (2^255 + 9)) (distinctPoint 1 2)).instanceValues =
      [baseOfNat 1, baseOfNat 2, baseOfNat 3, baseOfNat 4, baseOfNat 5,
       baseOfNat 9, baseOfNat 2] := by decide

theorem outputEncodingOrder :
    (OutputInputs.mk (distinctPoint 1 2) (baseOfNat 5) (distinctPoint 3 4)).instanceValues =
      [baseOfNat 1, baseOfNat 2, baseOfNat 3, baseOfNat 4, baseOfNat 5] := by decide

def modGroup : GroupOps where
  identity := point 0
  add := fun a b => point ((a.u.val + b.u.val) % 101)
  neg := fun a => point ((101 - a.u.val % 101) % 101)
  scale := fun n p => point ((n * Int.ofNat p.u.val % 101).toNat)
  valueBase := point 7
  randomnessBase := point 11
  spendBase := point 13
  provingBase := point 17

theorem bindingKeySigned :
    modGroup.bindingKey [point 20, point 30] [point 3, point 4] 2 = point 29 ∧
    modGroup.bindingKey [point 20, point 30] [point 3, point 4] (-2) = point 57 := by decide

def aliasSignature : ByteArray := zeroSignature.set! 31 128
theorem redjubjubRejectsNoncanonicalR :
    ¬ RedJubjub.SpendValid toyGroup toyRed (point 0) zeroDigest aliasSignature := by
  intro h
  obtain ⟨_, r, rbytes, _, rb, decoded, canonical, _, _⟩ := h
  have hr : rbytes = BitVec.ofNat 256 (2^255 + 1) := by
    have : Hash32.ofWireBytes (aliasSignature.extract 0 32) =
        some (BitVec.ofNat 256 (2^255 + 1)) := by decide
    rw [this] at rb
    exact Option.some.inj rb.symm
  have rp : r = jubjubIdentity := by
    change some jubjubIdentity = some r at decoded
    exact Option.some.inj decoded.symm
  rw [hr, rp] at canonical
  contradiction

def roleSignature : ByteArray := zeroSignature.set! 32 1
def roleRed : RedJubjubPrimitives where
  decodePoint := fun _ => some jubjubIdentity
  challenge := fun _ _ _ => 0
def roleGroup : GroupOps := { modGroup with spendBase := point 0 }

theorem redjubjubSpendRole :
    RedJubjub.SpendValid roleGroup roleRed (point 0) zeroDigest roleSignature := by
  refine ⟨by decide, jubjubIdentity, 1, 1, ?_, ?_, ?_, identityCurveAndEncoding, ?_, ?_, ?_⟩ <;> decide

theorem redjubjubWrongRole :
    ¬ RedJubjub.BindingValid roleGroup roleRed (point 0) zeroDigest roleSignature := by
  intro h
  obtain ⟨_, r, rbytes, s, rb, decoded, _, _, scalar, _, equation⟩ := h
  have hr : rbytes = 1 := by
    have : Hash32.ofWireBytes (roleSignature.extract 0 32) = some 1 := by decide
    rw [this] at rb
    exact Option.some.inj rb.symm
  have rp : r = jubjubIdentity := by
    change some jubjubIdentity = some r at decoded
    exact Option.some.inj decoded.symm
  subst r
  have ss : s = 1 := by
    rw [scalar]
    decide
  rw [hr, ss] at equation
  change point 13 = point 0 at equation
  contradiction

def largeScalarSignature : ByteArray := zeroSignature.set! 63 255
theorem redjubjubRejectsLargeScalar :
    ¬ RedJubjub.SpendValid toyGroup toyRed (point 0) zeroDigest largeScalarSignature := by
  intro h
  obtain ⟨_, _, _, s, _, _, _, _, scalar, bound, _⟩ := h
  rw [scalar] at bound
  have : ¬ Zcash.Encoding.Fields.littleEndianValue largeScalarSignature 32 32 < jubjubR := by decide
  exact this bound

/-- Independent clause-by-clause Boolean oracle for the toy interpretation.
Path is checked separately because its existential decompositions are not a
computable decision procedure. The order is note, value, base, authorization
base, nullifier, authority, address. -/
def spendChecks (i : SpendInputs) (w : SpendWitness) : List Bool :=
  [decide (w.oldCommitment = toyPrimitives.noteCommit w.noteRandomness
      w.diversifiedBase.representation w.transmissionKey.representation w.value),
   decide (i.cv = toyGroup.valueCommit w.value w.valueRandomness),
   toyGroup.nonSmall w.diversifiedBase,
   toyGroup.nonSmall w.authorizationKey,
   decide (i.nullifier = toyPrimitives.prfNf (w.nullifierKey toyGroup)
      (toyPrimitives.mix toyGroup w.oldCommitment w.path.position).representation),
   decide (i.rk = toyGroup.add w.authorizationKey
      (toyGroup.scale (Int.ofNat w.randomizer.val) toyGroup.spendBase)),
   decide (w.transmissionKey = toyGroup.scale
      (Int.ofNat (toyPrimitives.crhIvk w.authorizationKey.representation
        (w.nullifierKey toyGroup)).val) w.diversifiedBase)]

def outputChecks (i : OutputInputs) (w : OutputWitness) : List Bool :=
  [decide (i.cmu = (toyPrimitives.noteCommit w.noteRandomness
      w.diversifiedBase.representation w.transmissionKey w.value).u),
   decide (i.cv = toyGroup.valueCommit w.value w.valueRandomness),
   toyGroup.nonSmall w.diversifiedBase,
   decide (i.ephemeralKey = toyGroup.scale (Int.ofNat w.ephemeralSecret.val) w.diversifiedBase)]

theorem spendNoteSeparated :
    spendChecks spendInput {spendWitness with oldCommitment := point 2} =
      [false,true,true,true,true,true,true] := by decide
theorem spendValueSeparated :
    spendChecks {spendInput with cv := point 2} spendWitness =
      [true,false,true,true,true,true,true] := by decide
theorem spendBaseSeparated :
    spendChecks spendInput {spendWitness with diversifiedBase := point 0, transmissionKey := point 0} =
      [true,true,false,true,true,true,true] := by decide
theorem spendAuthBaseSeparated :
    spendChecks spendInput {spendWitness with authorizationKey := point 0} =
      [true,true,true,false,true,true,true] := by decide
theorem spendNullifierSeparated :
    spendChecks {spendInput with nullifier := 2} spendWitness =
      [true,true,true,true,false,true,true] := by decide
theorem spendAuthoritySeparated :
    spendChecks {spendInput with rk := point 2} spendWitness =
      [true,true,true,true,true,false,true] := by decide
theorem spendAddressSeparated :
    spendChecks spendInput {spendWitness with transmissionKey := point 2} =
      [true,true,true,true,true,true,false] := by decide
theorem spendPathSeparated :
    spendChecks spendInput {spendWitness with value := 1} =
      [true,true,true,true,true,true,true] ∧
      ¬ SpendRelation toyGroup toyPrimitives spendInput {spendWitness with value := 1} :=
  ⟨by decide, nonzeroWrongPath⟩

theorem outputNoteSeparated :
    outputChecks {outputInput with cmu := baseOfNat 2} outputWitness =
      [false,true,true,true] := by decide
theorem outputValueSeparated :
    outputChecks {outputInput with cv := point 2} outputWitness =
      [true,false,true,true] := by decide
theorem outputBaseSeparated :
    outputChecks {outputInput with ephemeralKey := point 0}
      {outputWitness with diversifiedBase := point 0} = [true,true,false,true] := by decide
theorem outputEphemeralSeparated :
    outputChecks {outputInput with ephemeralKey := point 2} outputWitness =
      [true,true,true,false] := by decide

/-- This interpretation exercises full representation domains but does not
claim the toy arithmetic satisfies GroupLaws or implements Jubjub. -/
def domainGroup : GroupOps := { toyGroup with
  valueBase := jubjubIdentity
  randomnessBase := jubjubIdentity
  spendBase := jubjubIdentity
  provingBase := jubjubIdentity }
def domainPrimitives : Primitives := { toyPrimitives with
  noteCommit := fun _ _ _ _ => jubjubIdentity
  positionBase := jubjubIdentity }
def domainSpendWitness : SpendWitness :=
  { spendWitness with
    diversifiedBase := jubjubIdentity
    transmissionKey := jubjubIdentity
    oldCommitment := jubjubIdentity
    authorizationKey := jubjubIdentity }
def domainSpendInput : SpendInputs :=
  { spendInput with cv := jubjubIdentity, rk := jubjubIdentity }
def domainOutputWitness : OutputWitness :=
  { outputWitness with
    diversifiedBase := jubjubIdentity
    transmissionKey := BitVec.ofNat 256 (2^256 - 1) }
def domainOutputInput : OutputInputs := ⟨jubjubIdentity, 0, jubjubIdentity⟩

theorem fullSpendMeaning : SpendMeaning domainGroup domainPrimitives domainSpendInput domainSpendWitness := by
  refine ⟨⟨identityCurveAndEncoding, identityCurveAndEncoding⟩,
    ⟨identityCurveAndEncoding, identityCurveAndEncoding, identityCurveAndEncoding, identityCurveAndEncoding⟩, ?_⟩
  constructor <;> first | exact Or.inl rfl | decide

theorem fullOutputMeaningRawRecipient :
    OutputMeaning domainGroup domainPrimitives domainOutputInput domainOutputWitness := by
  refine ⟨⟨identityCurveAndEncoding, identityCurveAndEncoding⟩, identityCurveAndEncoding, ?_⟩
  constructor <;> decide

theorem rawRecipientDoesNotDecode :
    ¬ ∃ p : Point, p.WellFormed ∧ p.Decodes domainOutputWitness.transmissionKey := by
  intro ⟨p, ⟨_, canonical⟩, decoded⟩
  have vbound := p.v.isLt
  have qbound : jubjubQ < 2^255 - 1 := by decide
  have parity := Nat.mod_lt p.u.val (by decide : 0 < 2)
  have bound : p.v.val + 2^255 * (p.u.val % 2) < 2^256 - 1 := by omega
  have value : p.representation.value = p.v.val + 2^255 * (p.u.val % 2) := by
    rw [canonical]
    change (p.v.val + 2^255 * (p.u.val % 2)) % 2^256 = _
    exact Nat.mod_eq_of_lt (by omega)
  have raw : domainOutputWitness.transmissionKey.value = 2^256 - 1 := by decide
  rw [decoded, raw] at value
  omega

end Tests.SaplingStatement
