module

public import Zcash.Pools.Orchard.Recovery.CommitmentProofs
public import Zcash.Pools.Orchard.Recovery.Proofs
public import Zcash.Primitives.Sinsemilla.Protocol

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery

open Statement Zcash.Primitives.Pallas Zcash.Primitives.Sinsemilla

private theorem append_getLsbD (x : BitVec n) (y : BitVec m) (i : Nat) :
    (x.append y).getLsbD i = if i < m then y.getLsbD i else x.getLsbD (i - m) :=
  BitVec.getLsbD_append

private theorem append_toNat (x : BitVec n) (y : BitVec m) :
    (x.append y).toNat = x.toNat * 2^m + y.toNat :=
  BitVec.toNat_append_eq_mul_add x y

private theorem pack_append (l r : List Bool) :
    (BitVec.ofBoolListLE (l ++ r)).toNat =
      ((BitVec.ofBoolListLE r).append (BitVec.ofBoolListLE l)).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [BitVec.testBit_toNat, append_getLsbD, BitVec.getLsbD_ofBoolListLE]
  by_cases inside : i < l.length <;> simp [List.getD, List.getElem?_append, inside]

private theorem pack_bits (b : ByteArray) (w : Nat) :
    (BitVec.ofBoolListLE (bits b w)).toNat = (BitVec.ofNat w (number b)).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE, BitVec.getLsbD_ofNat]
  by_cases inside : i < w <;>
    simp [List.getD, bits, inside, Nat.testBit_eq_decide_div_mod_eq, Bool.beq_eq_decide_eq]

private theorem bits_length (b : ByteArray) (w : Nat) : (bits b w).length = w := by
  simp [bits]

private theorem number_wire (x : Zcash.Types.Hash32) : number (wire x) = x.toNat :=
  number_le 32 _ (by exact x.isLt)

private theorem number_encode (p : Point) : number (encode p) = p.representation.toNat :=
  number_wire _

/-- The independent recovery message and the statement agree bit for bit,
    including both sign bits and the order of the two base-field words. -/
theorem commitBits_statement (gd pkd : Point) (v : UInt64) (rho psi : BaseField) :
    (BitVec.ofBoolListLE (commitBits (encode gd) (encode pkd) (le 8 v.toNat)
      (le 32 rho.val) (le 32 psi.val))).cast (commitBits_length ..) = noteCommitInput gd pkd v rho psi := by
  apply BitVec.eq_of_toNat_eq
  have hv : v.toNat < 256^8 := v.toNat_lt
  have hρ : rho.val < 256^32 := rho.isLt.trans (by decide)
  have hψ : psi.val < 256^32 := psi.isLt.trans (by decide)
  rw [BitVec.toNat_cast]
  simp only [commitBits, pack_append, append_toNat,
    List.length_append, bits_length, noteCommitInput, pack_bits, number_encode,
    number_le _ _ hv, number_le _ _ hρ, number_le _ _ hψ, BitVec.ofNat_toNat]
  simp only [BitVec.setWidth_eq, Nat.add_left_comm, Nat.add_comm]

/-- Exactly 109 ten-bit words; the last four bits are zero, not input bits. -/
theorem noteCommit_padding (gd pkd : Point) (v : UInt64) (rho psi : BaseField) :
    let msg := noteCommitInput gd pkd v rho psi
    (chunks msg).length = 109 ∧
      ∀ b : Fin 10, 6 ≤ b.val → ((chunks msg)[108]'(by simp)).val.testBit b.val = false := by
  dsimp only
  refine ⟨by simp, fun b hb => padding_zero _ (by simp) b ?_⟩
  omega

@[simp] theorem commitmentScalar_encode (r : Scalar) : commitmentScalar (le 32 r.val) = some r := by
  have fits : r.val < 256^32 := r.isLt.trans (by decide)
  have inField : r.val < scalarModulus := r.isLt
  simp only [commitmentScalar, le_size, number_le 32 r.val fits, inField, and_self, dite_true]

/-- Canonical input representations are a more precise premise than width.
    Raw low-255-bit inputs need not lie in the base field; only this typed
    agreement uses canonical field representatives. -/
theorem noteCommitBytes_typed (r : Scalar) (gd pkd : Point) (v : UInt64) (rho psi : BaseField) :
    noteCommitBytes (le 32 r.val) (encode gd) (encode pkd) (le 8 v.toNat) (le 32 rho.val) (le 32 psi.val) =
      .ok (noteCommit r gd pkd v rho psi) := by
  have valid : (Operation.Commit (le 32 r.val) (encode gd) (encode pkd) (le 8 v.toNat)
      (le 32 rho.val) (le 32 psi.val)).Valid := by
    simp [Operation.Valid, encode]
  have packed := commitBits_statement gd pkd v rho psi
  have same := congrArg BitVec.toNat packed
  simp only [BitVec.toNat_cast] at same
  have foldEq : noteHash (BitVec.ofBoolListLE (commitBits (encode gd) (encode pkd) (le 8 v.toNat)
      (le 32 rho.val) (le 32 psi.val))) = noteHash (noteCommitInput gd pkd v rho psi) := by
    simp only [noteHash, chunks, same, commitBits_length]
  simp [noteCommitBytes, valid, foldEq, noteCommit, pure]; rfl

/-- The selected message domain, its Q and every S, and the selected
    randomness base are derived by the actual GroupHash implementation. -/
theorem noteCommit_protocol (r : Scalar) (gd pkd : Point) (v : UInt64) (rho psi : BaseField) :
    (derivedCommit GroupHash.hash noteDomain.label r (noteCommitInput gd pkd v rho psi) (by decide)).map
        (Option.map extractCommitmentX) = some (noteCommit r gd pkd v rho psi) := by
  rw [derivedCommit_eq GroupHash.ledger]
  rfl

/-- `rho` is the canonical lift of this Action's original nullifier word,
    not a field taken from the plaintext or reduced modulo the field. -/
theorem originalRho_bytes {input : Input} {rho : BaseField}
    (admitted : decodeBase input.nullifier = some rho) : wire input.nullifier = le 32 rho.val := by
  have eq := (decodeBase_eq_some_iff _ _).mp admitted
  exact congrArg (le 32) eq

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- After source admission, the typed commitment uses the same original
    Action nullifier and the same recovered value and points as the recovery
    relation. The only extra premise is the original word's field decoding;
    the recovery evaluator never guesses it or silently reduces the word. -/
theorem Related.commitment_readback {p : Primitives} {input : Input} {note : Note} {rho : BaseField}
    (recovered : Related (keyPrimitives (commitmentPrimitives p)) input note)
    (admitted : decodeBase input.nullifier = some rho) :
    ∃ (r : Scalar) (gd pkd : Point) (psi : BaseField),
      diversifyBytes note.diversifier = some (encode gd) ∧ gd ≠ .identity ∧
      encode pkd = note.pkd ∧ pkd ≠ .identity ∧
      noteCommit r gd pkd (UInt64.ofNat note.value) rho psi = some (wire input.cmx) := by
  obtain ⟨_, dSize, _, valueBytes, vFits, _⟩ := related_encoding recovered 0
  obtain ⟨w, ho, _, hs, hc, _⟩ := recovered
  obtain ⟨_, _, _, _, _, _, _, _, _, pDecoded, _, _⟩ := ho
  obtain ⟨pkd, pkdNZ, pkdEq, _⟩ := admitBytes_iff.mp pDecoded
  obtain ⟨point, _, _, gdResult, gdNZ, _⟩ := diversifyBytes_spec dSize
  let gd := diversifyResult point
  obtain ⟨_, psiHash, rcmHash, _, _, _, gdEq, _, _, _, psiEq, _, _, rcmEq⟩ := hs
  rw [← commitmentPrimitives_keyPrimitives] at gdEq hc
  have gdBytes : w.gd = encode gd := Option.some.inj
    ((congrArg some gdEq).symm.trans ((diversifyPrimitive_local _ dSize).trans gdResult))
  let r : Scalar := ⟨number rcmHash % scalarModulus, Nat.mod_lt _ (by decide : 0 < scalarModulus)⟩
  let psi : BaseField := ⟨number psiHash % baseModulus, Nat.mod_lt _ (by decide : 0 < baseModulus)⟩
  have rBytes : w.rcm = le 32 r.val := rcmEq
  have pBytes : w.psi = le 32 psi.val := psiEq
  have vBytes : note.valueBytes = le 8 (UInt64.ofNat note.value).toNat := by
    have readValue : (UInt64.ofNat note.value).toNat = note.value :=
      UInt64.toNat_ofNat_of_lt' vFits
    exact (congrArg (le 8) readValue).symm ▸ valueBytes
  have rhoBytes := originalRho_bytes admitted
  unfold CommitmentClause at hc
  rw [gdBytes, ← pkdEq, rBytes, pBytes, vBytes, rhoBytes] at hc
  have valid : (Operation.Commit (le 32 r.val) (encode gd) (encode pkd)
      (le 8 (UInt64.ofNat note.value).toNat) (le 32 rho.val) (le 32 psi.val)).Valid := by
    simp [Operation.Valid, encode]
  rw [commitPrimitive_local _ valid, noteCommitBytes_typed] at hc
  refine ⟨r, gd, pkd, psi, gdResult, gdNZ, pkdEq, pkdNZ, ?_⟩
  simpa only [Except.toOption, Option.join, Option.bind_some, id_eq] using hc

end Zcash.Pools.Orchard.Recovery
