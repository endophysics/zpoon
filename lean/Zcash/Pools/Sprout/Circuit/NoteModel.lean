module

public import Zcash.Pools.Sprout.Circuit.NotePreimage
public import Zcash.Pools.Sprout.Circuit.NoteEncoding
public import Zcash.Pools.Sprout.Circuit.Amount

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

open Zcash.Types Zcash.Primitives.Sha256.Fips Zcash.Encoding.Fields

@[simp] theorem nonceSlot_ne_zero (slot : Statement.Slot) : nonceSlot (slot != 0) = slot := by
  fin_cases slot <;> rfl

@[simp] theorem macDomain_false : Statement.macDomain (nonceSlot false) = 0b0000 := rfl
@[simp] theorem macDomain_true : Statement.macDomain (nonceSlot true) = 0b0100 := rfl
@[simp] theorem rhoDomain_false : Statement.rhoDomain (nonceSlot false) = 0b0010 := rfl
@[simp] theorem rhoDomain_true : Statement.rhoDomain (nonceSlot true) = 0b0110 := rfl

/-- Interpret precisely the handles read by `commitmentPreimage`. -/
def readNote (get : Lookup) (address : Vector Bit 256) (value : Vector Bit 64) (rho trapdoor : Vector Bit 256) :
    Statement.Note := ⟨readHash get address, readNoteValue get value, readHash get rho, readHash get trapdoor⟩

private theorem wordPred_append (pred : Bit → Prop) (a : Vector Bit n) (b : Vector Bit m) :
    (∀ i : Nat, (hi : i < n + m) → pred (a ++ b)[i]) ↔
    (∀ i : Nat, (hi : i < n) → pred a[i]) ∧ (∀ i : Nat, (hi : i < m) → pred b[i]) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simpa only [Vector.getElem_append_left hi] using h i (by omega)
    · have h₁ : n + i < n + m := by omega
      have h₂ : n ≤ n + i := by omega
      simpa only [Vector.getElem_append_right h₁ h₂, Nat.add_sub_cancel_left] using h (n + i) h₁
  · intro h i hi
    by_cases hn : i < n
    · rw [Vector.getElem_append_left hn]
      exact h.1 i hn
    · rw [Vector.getElem_append_right hi (by omega)]
      exact h.2 (i - n) (by omega)

theorem prfPreimage_pred (pred : Bit → Prop) (hlit : ∀ b, pred (.literal b))
    (domain : Fin 16) (secret : Vector Bit 252) (tail : Vector Bit 256)
    (hs : ∀ i : Fin 252, pred secret[i]) (ht : ∀ i : Fin 256, pred tail[i]) :
    ∀ i : Fin 512, pred (prfPreimage domain secret tail)[i] := by
  intro i
  refine (wordPred_append pred (prfDomainBits domain ++ secret) tail).mpr
    ⟨?_, fun j hj => ht ⟨j, hj⟩⟩ i.val i.isLt
  refine (wordPred_append pred (prfDomainBits domain) secret).mpr ⟨?_, fun j hj => hs ⟨j, hj⟩⟩
  intro j hj
  have h (k : Fin 4) : pred (prfDomainBits domain)[k.val] := by
    fin_cases k <;> exact hlit _
  exact h ⟨j, hj⟩

theorem commitmentPreimage_pred (pred : Bit → Prop) (hlit : ∀ b, pred (.literal b))
    (address : Vector Bit 256) (value : Vector Bit 64) (rho trapdoor : Vector Bit 256)
    (ha : ∀ i : Fin 256, pred address[i]) (hv : ∀ i : Fin 64, pred value[i])
    (hr : ∀ i : Fin 256, pred rho[i]) (ht : ∀ i : Fin 256, pred trapdoor[i]) :
    ∀ i : Fin 840, pred (commitmentPreimage address value rho trapdoor)[i] := by
  intro i
  let head := commitmentPrefix ++ address ++ value
  refine (wordPred_append pred (head ++ rho) trapdoor).mpr ⟨?_, fun j hj => ht ⟨j, hj⟩⟩ i.val i.isLt
  refine (wordPred_append pred head rho).mpr ⟨?_, fun j hj => hr ⟨j, hj⟩⟩
  refine (wordPred_append pred (commitmentPrefix ++ address) value).mpr ⟨?_, fun j hj => hv ⟨j, hj⟩⟩
  refine (wordPred_append pred commitmentPrefix address).mpr ⟨?_, fun j hj => ha ⟨j, hj⟩⟩
  intro j hj
  have h (k : Fin 8) : pred commitmentPrefix[k.val] := by
    fin_cases k <;> exact hlit _
  exact h ⟨j, hj⟩

private theorem prfHead_getLsbD (domain : Fin 16) (secret : BitVec 252) (i : Nat) (hi : i < 256) :
    (Statement.prfHead domain secret).getLsbD i = if i < 4 then secret.getLsbD i
      else if i < 8 then domain.val.testBit (i - 4) else secret.getLsbD (i - 4) := by
  have hd := domain.isLt
  have hbyte : secret.toNat % 16 + 16 * domain.val < 2 ^ 8 := by omega
  rw [Statement.prfHead, BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  rw [show secret.toNat % 16 + 16 * domain.val + 256 * (secret.toNat / 16) =
      2 ^ 8 * (secret.toNat / 16) + (secret.toNat % 16 + 16 * domain.val) by omega,
    Nat.testBit_two_pow_mul_add _ hbyte]
  by_cases h : i < 8
  · rw [ite_eq_left h, show secret.toNat % 16 + 16 * domain.val =
        2 ^ 4 * domain.val + secret.toNat % 16 by omega,
      Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide : 0 < 2 ^ 4))]
    by_cases h4 : i < 4
    · simp only [ite_eq_left h4]
      change (secret.toNat % 2 ^ 4).testBit i = secret.toNat.testBit i
      rw [Nat.testBit_mod_two_pow]
      simp [h4]
    · simp [h4, h]
  · have h4 : ¬ i < 4 := by omega
    simp only [h, h4, ↓reduceIte]
    change (secret.toNat / 2 ^ 4).testBit (i - 8) = secret.toNat.testBit (i - 4)
    rw [Nat.testBit_div_two_pow, show (i - 8) + 4 = i - 4 by omega]

private theorem domainBits_read (get : Lookup) (domain : Fin 16) (i : Nat) (hi : i < 4) :
    (prfDomainBits domain)[i].read get = domain.val.testBit (3 - i) := by
  have h (j : Fin 4) : (prfDomainBits domain)[j.val].read get = domain.val.testBit (3 - j.val) := by
    fin_cases j <;> rfl
  exact h ⟨i, hi⟩

/-- The four constant bits replace the high nibble of byte zero; they do not
    shift the 31 subsequent secret bytes. -/
theorem prfHead_word (get : Lookup) (domain : Fin 16) (secret : BitVec 252) :
    hashWord (Statement.prfHead domain secret) = readWord get (prfDomainBits domain) ++ secretWord secret := by
  ext i hi
  simp only [hashWord, Vector.getElem_ofFn]
  have hb : wireBitIndex i < 256 := by unfold wireBitIndex; omega
  rw [prfHead_getLsbD _ _ _ hb]
  by_cases h4 : i < 4
  · have h : wireBitIndex i = 7 - i := by unfold wireBitIndex; omega
    rw [Vector.getElem_append_left h4, h]
    simp only [readWord, Vector.getElem_map]
    rw [domainBits_read get domain i h4]
    have hp : ¬ 7 - i < 4 := by omega
    have hq : 7 - i < 8 := by omega
    simp [hp, hq, show 7 - i - 4 = 3 - i by omega]
  · rw [Vector.getElem_append_right hi (by omega), secretWord, Vector.getElem_ofFn]
    by_cases h8 : i < 8
    · have h : wireBitIndex i = 7 - i := by unfold wireBitIndex; omega
      have hp : 7 - i < 4 := by omega
      have hq : i - 4 < 4 := by omega
      simp [h, hp, secretBitIndex, hq, show 3 - (i - 4) = 7 - i by omega]
    · have h : 8 ≤ wireBitIndex i := by unfold wireBitIndex; omega
      have hp : ¬ wireBitIndex i < 4 := by omega
      have hq : ¬ wireBitIndex i < 8 := by omega
      have hr : ¬ i - 4 < 4 := by omega
      simp [hp, hq, secretBitIndex, hr, show i - 4 + 4 = i by omega]

private theorem read_list_append (get : Lookup) (a : Vector Bit n) (b : Vector Bit m) :
    (a ++ b).toList.map (Bit.read get) = a.toList.map (Bit.read get) ++ b.toList.map (Bit.read get) := by
  simp

/-- The PRF is exactly a single *unpadded* 512-bit block. -/
theorem prfPreimage_read (get : Lookup) (domain : Fin 16) (secret : Vector Bit 252) (tail : Vector Bit 256) :
    (prfPreimage domain secret tail).toList.map (Bit.read get) =
      shaHashBits (Statement.prfHead domain (readSecret get secret)) ++ shaHashBits (readHash get tail) := by
  rw [← hashWord_toList, prfHead_word get, secretWord_readSecret,
    ← hashWord_toList, hashWord_readHash]
  simp only [prfPreimage, Vector.toList_append, List.map_append, readWord_toList]

@[simp] theorem readHash_zeroLiteral (get : Lookup) :
    readHash get (Vector.replicate 256 (.literal false)) = 0 := by
  apply readHash_hashWord
  ext i hi
  simp [readWord, hashWord, Bit.read]

/-- Separate field encodings of the independent statement's message. -/
theorem shaCommitmentBits_fields (note : Statement.Note) :
    shaCommitmentBits note = Spec.bitsOfByte 0xb0 ++ shaHashBits note.addressKey ++
      valueBits note.value ++ shaHashBits note.rho ++ shaHashBits note.trapdoor := by
  unfold shaCommitmentBits Statement.Note.commitmentMessage
  rw [Hash32.appendWireBytes_eq, Hash32.appendWireBytes_eq, appendLE_prefix, Hash32.appendWireBytes_eq]
  simp [shaHashBits, valueBits, Bridge.bitsOfBytes_append, Spec.bitsOfBytes_cons, List.append_assoc,
    show ByteArray.emptyWithCapacity 105 = ByteArray.empty from rfl]

/-- This is the 105-byte message to full SHA-256, not a PRF block; SHA adds
    the 184 padding bits itself in `sha256Note`. -/
theorem commitmentPreimage_read (get : Lookup) (address : Vector Bit 256) (value : Vector Bit 64)
    (rho trapdoor : Vector Bit 256) :
    (commitmentPreimage address value rho trapdoor).toList.map (Bit.read get) =
      shaCommitmentBits (readNote get address value rho trapdoor) := by
  rw [shaCommitmentBits_fields]
  simp only [commitmentPreimage, read_list_append, readNote, readNoteValue_valueBits,
    ← hashWord_toList, hashWord_readHash, readWord_toList]
  rfl

/-- The amount used in the balance rows and the amount that is committed
    are views of the same handles. -/
theorem readNoteValue_valueMSB (get : Lookup) (value : Vector Bit 64) :
    readNoteValue get (valueMSB value) = readAmount get value := by
  apply valueBits_injective
  rw [readNoteValue_valueBits]
  apply List.ext_getElem (by simp)
  intro i hi hj
  have h : i < 64 := by simpa using hi
  rw [valueBits_getElem]
  simpa only [List.getElem_map, Vector.getElem_toList, Fin.getElem_fin] using valueMSB_read get value ⟨i, h⟩

end Zcash.Pools.Sprout.Circuit
