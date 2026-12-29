module

public import Zcash.Primitives.Groth16.KeyPoints
import Zcash.Primitives.EthLib.Base.Proofs.Bytes
import Zcash.Primitives.EthLib.Base.Proofs.Except

@[expose] public section

namespace Zcash.Primitives.Groth16

open EthLib.Cryptography.Bls EthLib.Base KeyWire Wire

structure VerifyingKey.Valid (key : VerifyingKey) : Prop where
  alphaWire : Affine₁ key.alpha
  betaG1Wire : Affine₁ key.betaG1
  betaWire : Affine₂ key.beta
  gammaWire : Affine₂ key.gamma
  deltaG1Wire : Affine₁ key.deltaG1
  deltaWire : Affine₂ key.delta
  icWire : ∀ p ∈ key.ic, Affine₁ p ∧ p.isInfinity = false
  count : key.ic.length < 2^32

namespace VerifyingKey.Valid

variable {k : VerifyingKey} (h : k.Valid)
include h

theorem alpha : G1.Valid k.alpha ∧ G1.inSubgroup k.alpha = true := h.alphaWire.valid
theorem betaG1 : G1.Valid k.betaG1 ∧ G1.inSubgroup k.betaG1 = true := h.betaG1Wire.valid
theorem beta : G2.Valid k.beta ∧ G2.inSubgroup k.beta = true := h.betaWire.valid
theorem gamma : G2.Valid k.gamma ∧ G2.inSubgroup k.gamma = true := h.gammaWire.valid
theorem deltaG1 : G1.Valid k.deltaG1 ∧ G1.inSubgroup k.deltaG1 = true := h.deltaG1Wire.valid
theorem delta : G2.Valid k.delta ∧ G2.inSubgroup k.delta = true := h.deltaWire.valid
theorem ic (p : G1) (mem : p ∈ k.ic) : G1.Valid p ∧ G1.inSubgroup p = true :=
  (h.icWire p mem).1.valid
theorem icFinite (p : G1) (mem : p ∈ k.ic) : p.isInfinity = false := (h.icWire p mem).2

end VerifyingKey.Valid

namespace KeyWire

def icBytes : List G1 → ByteArray
  | [] => .empty
  | p :: ps => encodeG1 p ++ icBytes ps

@[simp] theorem icBytes_size (ps : List G1) : (icBytes ps).size = 96 * ps.length := by
  induction ps with
  | nil => simp [icBytes]
  | cons p ps ih => simp [icBytes, ih]; omega

private theorem fold (ps : List G1) (init : ByteArray) :
    ps.foldl (fun out p => out ++ encodeG1 p) init = init ++ icBytes ps := by
  induction ps generalizing init <;> simp [icBytes, *, ByteArray.append_assoc]

@[simp] theorem countBytes_size (n) : (countBytes n).size = 4 := size_bytesOfVector _

theorem split {a b raw : ByteArray} {i j k : Nat}
    (e : a ++ b = raw.extract i k) (x : i + a.size = j) (y : j + b.size = k) :
    a = raw.extract i j ∧ b = raw.extract j k := by
  constructor
  · have h := congrArg (fun r : ByteArray => r.extract 0 a.size) e
    rwa [ByteArray.extract_append_eq_left rfl, ByteArray.extract_extract, Nat.add_zero, x,
      Nat.min_eq_left (by omega)] at h
  · have h := congrArg (fun r : ByteArray => r.extract a.size (a.size + b.size)) e
    rwa [ByteArray.extract_append_eq_right rfl rfl, ByteArray.extract_extract, ← Nat.add_assoc, x,
      y, Nat.min_self] at h

theorem readIC_iff {raw : ByteArray} {i n : Nat} {ps : List G1} :
    readIC raw i n = .ok ps ↔ ps.length = n ∧
      (∀ p ∈ ps, Affine₁ p ∧ p.isInfinity = false) ∧
      icBytes ps = raw.extract i (i + 96 * n) := by
  induction n generalizing i ps with
  | zero =>
    cases ps <;> simp [readIC, icBytes]
  | succ n ih =>
    simp only [readIC, throw_eq_error, error_bind, proceed, bind_ok, pure_eq_ok,
      Except.ok.injEq, readG1_iff, Bool.not_eq_true]
    constructor
    · rintro ⟨p, ⟨aff, head⟩, fin, tail, rest, rfl⟩
      obtain ⟨len, members, suf⟩ := ih.mp rest
      refine ⟨by simp [len], ?_, ?_⟩
      · simpa only [List.forall_mem_cons] using And.intro (And.intro aff fin) members
      · rw [icBytes, show i + 96 * (n + 1) = i + 96 + 96 * n by omega]
        exact join head suf (by omega) (by omega)
    · rintro ⟨len, members, bytes⟩
      cases ps with
      | nil => simp at len
      | cons p tail =>
        simp only [List.length_cons, Nat.succ.injEq] at len
        rw [icBytes] at bytes
        obtain ⟨head, suf⟩ := split (j := i + 96) bytes (by simp) (by simp [len]; omega)
        rw [show i + 96 * (n + 1) = i + 96 + 96 * n by omega] at suf
        rw [List.forall_mem_cons] at members
        exact ⟨p, ⟨members.1.1, head⟩, members.1.2, tail, ih.mpr ⟨len, members.2, suf⟩, rfl⟩

private theorem parts {raw : ByteArray} {n} {key : VerifyingKey} :
    read n raw = .ok key ↔ (n < 2^32 ∧ raw.extract 864 868 = countBytes n) ∧
      readG1 (raw.extract 0 96) = .ok key.alpha ∧ readG1 (raw.extract 96 192) = .ok key.betaG1 ∧
      readG2 (raw.extract 192 384) = .ok key.beta ∧ readG2 (raw.extract 384 576) = .ok key.gamma ∧
      readG1 (raw.extract 576 672) = .ok key.deltaG1 ∧ readG2 (raw.extract 672 864) = .ok key.delta ∧
      readIC raw 868 n = .ok key.ic := by
  simp only [read, throw_eq_error, error_bind, proceed, bind_ok, pure_eq_ok, Except.ok.injEq,
    Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_not, not_le]
  constructor
  · rintro ⟨h, _, ha, _, hb, _, hc, _, hd, _, he, _, hf, _, hg, rfl⟩
    exact ⟨h, ha, hb, hc, hd, he, hf, hg⟩
  · rintro ⟨h, ha, hb, hc, hd, he, hf, hg⟩
    exact ⟨h, _, ha, _, hb, _, hc, _, hd, _, he, _, hf, _, hg, rfl⟩

theorem read_iff {raw : ByteArray} {n} {key : VerifyingKey} :
    read n raw = .ok key ↔ key.Valid ∧ key.ic.length = n ∧ key.encode = raw.extract 0 (keySize n) := by
  rw [parts, readG1_iff, readG1_iff, readG2_iff, readG2_iff, readG1_iff, readG2_iff, readIC_iff,
    VerifyingKey.encode, fold]
  constructor
  · rintro ⟨⟨lt, count⟩, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, ⟨e, he⟩, ⟨f, hf⟩, len, ic, suffix⟩
    refine ⟨⟨a,b,c,d,e,f,ic,len ▸ lt⟩, len, ?_⟩
    rw [len]
    have p := join ha hb (by decide) (by decide)
    have q := join p hc (by decide) (by decide)
    have r := join q hd (by decide) (by decide)
    have s := join r he (by decide) (by decide)
    have t := join s hf (by decide) (by decide)
    have u := join t count.symm (by decide) (by decide)
    exact join u suffix (by decide) (by unfold keySize; omega)
  · rintro ⟨v, rfl, wire⟩
    obtain ⟨u, suffix⟩ := split (j := 868) wire (by simp) (by simp [keySize])
    obtain ⟨t, count⟩ := split (j := 864) u (by simp) (by simp)
    obtain ⟨s, hf⟩ := split (j := 672) t (by simp) (by simp)
    obtain ⟨r, he⟩ := split (j := 576) s (by simp) (by simp)
    obtain ⟨q, hd⟩ := split (j := 384) r (by simp) (by simp)
    obtain ⟨p, hc⟩ := split (j := 192) q (by simp) (by simp)
    obtain ⟨ha, hb⟩ := split (j := 96) p (by simp) (by simp)
    exact ⟨⟨v.count, count.symm⟩, ⟨v.alphaWire, ha⟩, ⟨v.betaG1Wire, hb⟩, ⟨v.betaWire, hc⟩,
      ⟨v.gammaWire, hd⟩, ⟨v.deltaG1Wire, he⟩, ⟨v.deltaWire, hf⟩, rfl, v.icWire, suffix⟩

end KeyWire

@[simp] theorem VerifyingKey.encode_size (key : VerifyingKey) : key.encode.size = keySize key.ic.length := by
  rw [VerifyingKey.encode, KeyWire.fold]
  simp [keySize]

theorem decodeKey_iff {raw : ByteArray} {n} {key : VerifyingKey} :
    decodeKey n raw = .ok key ↔ key.Valid ∧ key.ic.length = n ∧ key.encode = raw := by
  by_cases len : raw.size = keySize n
  · rw [decodeKey, ite_eq_left len, KeyWire.read_iff, Wire.whole len]
  · rw [decodeKey, ite_eq_right len]
    constructor
    · intro h; cases h
    · rintro ⟨_, rfl, rfl⟩
      exact (len key.encode_size).elim

theorem decodeKeyPrefix_iff {raw : ByteArray} {n used} {key : VerifyingKey} :
    decodeKeyPrefix n raw = .ok (key, used) ↔ key.Valid ∧ key.ic.length = n ∧
      used = keySize n ∧ ∃ tail, raw = key.encode ++ tail := by
  simp only [decodeKeyPrefix, throw_eq_error, error_bind, proceed, not_lt, bind_ok, pure_eq_ok,
    Except.ok.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨len, _, h, rfl, rfl⟩
    obtain ⟨v, count, bytes⟩ := KeyWire.read_iff.mp h
    refine ⟨v, count, rfl, raw.extract (keySize n) raw.size, ?_⟩
    exact ((join bytes rfl (Nat.zero_le _) len).trans ByteArray.extract_zero_size).symm
  · rintro ⟨v, rfl, rfl, suffix, rfl⟩
    exact ⟨by simp, _, KeyWire.read_iff.mpr ⟨v, rfl,
      (ByteArray.extract_append_eq_left key.encode_size.symm).symm⟩, rfl, rfl⟩

theorem SelectedKey.valid {k} (key : SelectedKey k) : key.key.Valid :=
  (decodeKey_iff.mp key.decoded).1

theorem SelectedKey.arity {k} (key : SelectedKey k) : key.key.ic.length = k.arity + 1 :=
  (decodeKey_iff.mp key.decoded).2.1

theorem SelectedKey.exactBytes {k} (key : SelectedKey k) : key.key.encode = selectedBytes k :=
  (decodeKey_iff.mp key.decoded).2.2

theorem selectedKey_complete {k} (key : SelectedKey k) : selectedKey k = .ok key := by
  unfold selectedKey
  split
  · rename_i h; rw [key.decoded] at h; contradiction
  · exact congrArg Except.ok (selectedKey_unique _ _)

end Zcash.Primitives.Groth16
