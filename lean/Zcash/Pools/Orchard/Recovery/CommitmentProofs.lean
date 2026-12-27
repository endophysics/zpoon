module

public import Zcash.Pools.Orchard.Recovery.Commitment

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery

open Statement Zcash.Primitives.Pallas Zcash.Primitives.Sinsemilla

@[simp] theorem commitBits_length (gd pkd value rho psi : ByteArray) :
    (commitBits gd pkd value rho psi).length = 1086 := by simp [commitBits, bits]

@[simp] theorem extractCommitmentX_size (p : Point) : (extractCommitmentX p).size = 32 :=
  le_size ..

@[simp] theorem extractCommitmentBytes_encode (p : Point) :
    extractCommitmentBytes (encode p) = some (extractCommitmentX p) := by
  simp [extractCommitmentBytes]

theorem extractCommitmentX_representation (p : Point) :
    extractCommitmentX p = (encodeBase p.extract).toWireBytes := by
  change le 32 p.extract.val = le 32 (encodeBase p.extract).value
  rw [encodeBase_value]

@[simp] theorem addBytes_encode (p q : Point) :
    addBytes (encode p) (encode q) = some (encode (group.add p q)) := by
  simp [addBytes, bind, Option.bind, pure]

private theorem encodedIdentity (p : Point) : (encode p == zeros 32) = true ↔ p = .identity := by
  constructor
  · intro h
    have bytesEq : encode p = zeros 32 := ByteArray.ext (eq_of_beq (α := Array UInt8) h)
    have checked := (decodeBytes_iff (zeros 32) p).mpr bytesEq
    have identity : decodeBytes (zeros 32) = some Point.identity := decodeBytes_encode .identity
    exact Option.some.inj (checked.symm.trans identity)
  · rintro rfl
    exact beq_self_eq_true (zeros 32).data

theorem diversifyPrimitive_local (p : Primitives) {d : ByteArray} (valid : d.size = 11) :
    some (diversifyPrimitive (commitmentPrimitives p) d) = diversifyBytes d := by
  obtain ⟨point, pointDerives, _, result, _, _⟩ := diversifyBytes_spec valid
  have calculation := GroupHash.hash_eq_some_iff.mpr pointDerives
  rw [result, diversifyPrimitive, show "z.cash:Orchard-gd".toUTF8 = diversifyDomain from rfl]
  simp only [commitmentPrimitives, show (diversifyDomain == diversifyDomain) = true from by decide,
    ite_true, calculation, show ByteArray.empty.data.toList = [] from rfl, diversifyFallback_hash]
  by_cases identity : point = .identity
  · rw [diversifyResult_eq, ite_eq_left identity, ite_eq_left ((encodedIdentity point).mpr identity)]
  · rw [diversifyResult_eq, ite_eq_right identity, ite_eq_right (mt (encodedIdentity point).mp identity)]

private theorem message_profile (p : Primitives) (gd pkd value rho psi : ByteArray) :
    (commitmentPrimitives p).sinsemilla noteMessageDomain (commitBits gd pkd value rho psi) =
      (noteHash (BitVec.ofBoolListLE (commitBits gd pkd value rho psi))).map encode := by
  have fits : (commitBits gd pkd value rho psi).length ≤ maxBits := by simp; decide
  simp only [commitmentPrimitives, show (noteMessageDomain == noteMessageDomain) = true from by decide,
    ite_true, ite_eq_left fits]

private theorem randomness_profile (p : Primitives) (raw : ByteArray) :
    (commitmentPrimitives p).fixedBaseMul noteRandomnessDomain raw =
      (commitmentScalar raw).map (fun r => encode (group.scale r noteDomain.randomness)) := by
  simp only [commitmentPrimitives,
    show (noteRandomnessDomain == noteRandomnessDomain) = true from by decide, ite_true]

theorem commitPrimitive_local (p : Primitives) {rcm gd pkd value rho psi : ByteArray}
    (valid : (Operation.Commit rcm gd pkd value rho psi).Valid) :
    commitPrimitive (commitmentPrimitives p) rcm gd pkd value rho psi =
      (noteCommitBytes rcm gd pkd value rho psi).toOption.join := by
  unfold commitPrimitive
  rw [show "z.cash:Orchard-NoteCommit-M".toUTF8 = noteMessageDomain from rfl,
    show "z.cash:Orchard-NoteCommit-r".toUTF8 = noteRandomnessDomain from rfl,
    message_profile, randomness_profile]
  simp only [noteCommitBytes, valid, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
  cases commitmentScalar rcm <;>
    cases noteHash (BitVec.ofBoolListLE (commitBits gd pkd value rho psi)) <;>
    simp [bind, Option.bind, blindExtract, blind, commitmentPrimitives, pure, Except.toOption, Option.join] <;> rfl

theorem commitmentPrimitives_keyPrimitives (p : Primitives) :
    commitmentPrimitives (keyPrimitives p) = keyPrimitives (commitmentPrimitives p) := rfl

/-- Width validity is enough for the raw operation equation. No canonical
    reduction of the 255-bit message representatives is implicit here. -/
theorem commitmentAnswer_eval (p : Primitives) (op : Operation) (valid : op.Valid)
    {answer : Option ByteArray} (owned : commitmentAnswer op = some answer) :
    op.eval (keyPrimitives (commitmentPrimitives p)) = answer := by
  rw [← commitmentPrimitives_keyPrimitives]
  cases op <;> simp only [commitmentAnswer, reduceCtorEq, Option.some.injEq] at owned
  case Gd d =>
    rw [← owned]
    exact diversifyPrimitive_local _ valid
  case Commit r g k v ρ ψ =>
    rw [← owned]
    exact commitPrimitive_local _ valid

theorem commitmentAnswer_unowned_eval (p : Primitives) (op : Operation)
    (unowned : commitmentAnswer op = none) :
    op.eval (keyPrimitives (commitmentPrimitives p)) = op.eval (keyPrimitives p) := by
  cases op <;> simp_all [commitmentAnswer, Operation.eval, keyPrimitives, concretePrimitives,
    commitmentPrimitives]

theorem commitmentAnswer_independent (p q : Primitives) (op : Operation) (valid : op.Valid)
    {answer : Option ByteArray} (owned : commitmentAnswer op = some answer) :
    op.eval (keyPrimitives (commitmentPrimitives p)) = op.eval (keyPrimitives (commitmentPrimitives q)) :=
  (commitmentAnswer_eval p op valid owned).trans (commitmentAnswer_eval q op valid owned).symm

/-- Bottom is not a commitment to zero. This also applies to a controlled
    incomplete-addition witness, without asserting any concrete note finds it. -/
@[simp] theorem blindExtract_bottom (r : Scalar) : blindExtract r none = none := rfl

/-- Complete blinding may cancel a legitimate point. Its success is encoded
    as zero, not converted to failure by a nonidentity check. -/
theorem blindExtract_cancellation (r : Scalar) :
    blindExtract r (some (group.neg (group.scale r noteDomain.randomness))) = some (zeros 32) := by
  rw [blindExtract, blind_identity]
  rfl

end Zcash.Pools.Orchard.Recovery
