module

public import Zcash.Primitives.Blake2b512.Exec
public import Zcash.Primitives.Blake2b512.Model
public import Zcash.Pools.Orchard.Statement.Spec
import Zcash.Primitives.Blake2b512.Proofs

@[expose] public section

namespace Zcash.Primitives.Pallas.GroupHash

open Zcash.Pools.Orchard

/-- The selected Pallas suite suffix, in ASCII. -/
def dstSuffix : List UInt8 :=
  [45, 112, 97, 108, 108, 97, 115, 95, 88, 77, 68, 58, 66, 76,
   65, 75, 69, 50, 98, 95, 83, 83, 87, 85, 95, 82, 79, 95]

theorem dstSuffix_ascii : dstSuffix = "-pallas_XMD:BLAKE2b_SSWU_RO_".toUTF8.data.toList :=
  by decide

@[simp] theorem dstSuffix_length : dstSuffix.length = 28 := rfl

/-- Unprimed `DST`. Neither argument of GroupHash goes through text conversion. -/
def domainTag (d : List UInt8) : List UInt8 := d ++ dstSuffix

/-- Append the one-byte length. This encoding is exact on the admitted domain. -/
def dstPrime (dst : List UInt8) : List UInt8 := dst ++ [UInt8.ofNat dst.length]

@[simp] theorem domainTag_length (d : List UInt8) : (domainTag d).length = d.length + 28 := by
  simp [domainTag]

@[simp] theorem dstPrime_length (dst : List UInt8) : (dstPrime dst).length = dst.length + 1 := by
  simp [dstPrime]

/-- The one-byte `DST` length and the first BLAKE2b byte counter must both fit.
The latter counts 128 zero bytes, the message, three framing bytes, and `DST'`. -/
def Admitted (d m : List UInt8) : Prop :=
  d.length ≤ 227 ∧ 160 + m.length + d.length < 2 ^ 128

instance (d m : List UInt8) : Decidable (Admitted d m) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem dstPrime_lengthByte (d : List UInt8) (h : d.length ≤ 227) :
    ((dstPrime (domainTag d)).getLast (by simp [dstPrime])).toNat = (domainTag d).length := by
  have hSize : (domainTag d).length < UInt8.size := by
    rw [domainTag_length]
    change d.length + 28 < 256
    omega
  simpa [dstPrime] using UInt8.toNat_ofNat_of_lt' hSize

private theorem foldPush_bytes (bytes : List UInt8) (init : ByteArray) :
    (bytes.foldl ByteArray.push init).data.toList = init.data.toList ++ bytes := by
  induction bytes generalizing init with
  | nil => simp
  | cons b bytes ih => simp [ih, List.append_assoc]

/-- `Z_pad || M || [0, 128] || [0] || DST'`. -/
def b0Message (m dst' : List UInt8) : ByteArray :=
  let body := m.foldl ByteArray.push ⟨Array.replicate 128 0⟩
  dst'.foldl ByteArray.push (((body.push 0).push 128).push 0)

/-- `b₀ || [1] || DST'`. -/
def b1Message (b0 : Blake2b512.Digest) (dst' : List UInt8) : ByteArray :=
  dst'.foldl ByteArray.push (b0.val.push 1)

/-- XOR in digest byte order, without truncation. -/
def xorDigest (b0 b1 : Blake2b512.Digest) : Blake2b512.Digest :=
  ⟨⟨b0.val.data.zipWith (· ^^^ ·) b1.val.data⟩, by
    change (b0.val.data.zipWith (· ^^^ ·) b1.val.data).size = 64
    rw [Array.size_zipWith, ByteArray.size_data, ByteArray.size_data, b0.property, b1.property,
      Nat.min_self]⟩

/-- `(b₀ XOR b₁) || [2] || DST'`. -/
def b2Message (b0 b1 : Blake2b512.Digest) (dst' : List UInt8) : ByteArray :=
  dst'.foldl ByteArray.push ((xorDigest b0 b1).val.push 2)

@[simp] theorem xorDigest_bytes (b0 b1 : Blake2b512.Digest) :
    (xorDigest b0 b1).val.data.toList = List.zipWith (· ^^^ ·) b0.val.data.toList b1.val.data.toList := by
  simp [xorDigest]

@[simp] theorem xorDigest_size (b0 b1 : Blake2b512.Digest) : (xorDigest b0 b1).val.size = 64 :=
  (xorDigest b0 b1).property

theorem b0Message_bytes (m dst' : List UInt8) :
    (b0Message m dst').data.toList = List.replicate 128 0 ++ m ++ [0, 128] ++ [0] ++ dst' := by
  simp [b0Message, foldPush_bytes, List.append_assoc]

theorem b1Message_bytes (b0 : Blake2b512.Digest) (dst' : List UInt8) :
    (b1Message b0 dst').data.toList = b0.val.data.toList ++ [1] ++ dst' := by
  simp [b1Message, foldPush_bytes, List.append_assoc]

theorem b2Message_bytes (b0 b1 : Blake2b512.Digest) (dst' : List UInt8) :
    (b2Message b0 b1 dst').data.toList =
      List.zipWith (· ^^^ ·) b0.val.data.toList b1.val.data.toList ++ [2] ++ dst' := by
  simp [b2Message, foldPush_bytes, List.append_assoc]

@[simp] theorem b0Message_size (m dst' : List UInt8) :
    (b0Message m dst').size = 131 + m.length + dst'.length := by
  rw [← ByteArray.size_data, ← Array.length_toList, b0Message_bytes]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

private theorem digest_length (b : Blake2b512.Digest) : b.val.data.toList.length = 64 := by
  rw [Array.length_toList, ByteArray.size_data, b.property]

@[simp] theorem b1Message_size (b0 : Blake2b512.Digest) (dst' : List UInt8) :
    (b1Message b0 dst').size = 65 + dst'.length := by
  rw [← ByteArray.size_data, ← Array.length_toList, b1Message_bytes]
  simp only [List.length_append, List.length_cons, List.length_nil, digest_length]

@[simp] theorem b2Message_size (b0 b1 : Blake2b512.Digest) (dst' : List UInt8) :
    (b2Message b0 b1 dst').size = 65 + dst'.length := by
  rw [← ByteArray.size_data, ← Array.length_toList, b2Message_bytes]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_zipWith,
    digest_length, Nat.min_self]

theorem stageMessage_sizes (d m : List UInt8) (b0 b1 : Blake2b512.Digest) :
    (b0Message m (dstPrime (domainTag d))).size = 160 + m.length + d.length ∧
    (b1Message b0 (dstPrime (domainTag d))).size = 94 + d.length ∧
    (b2Message b0 b1 (dstPrime (domainTag d))).size = 94 + d.length := by
  simp only [b0Message_size, b1Message_size, b2Message_size, dstPrime_length, domainTag_length]
  omega

theorem admitted_iff (d m : List UInt8) :
    Admitted d m ↔ (domainTag d).length ≤ 255 ∧ (b0Message m (dstPrime (domainTag d))).size < 2 ^ 128 := by
  simp only [Admitted, domainTag_length, b0Message_size, dstPrime_length]
  omega

/-- All three calls fit the 128-bit BLAKE2b message counter; there is no
operational message quota in `Admitted`. -/
theorem admitted_stage_sizes {d m : List UInt8} (h : Admitted d m) (b0 b1 : Blake2b512.Digest) :
    (b0Message m (dstPrime (domainTag d))).size < 2 ^ 128 ∧
    (b1Message b0 (dstPrime (domainTag d))).size < 2 ^ 128 ∧
    (b2Message b0 b1 (dstPrime (domainTag d))).size < 2 ^ 128 := by
  refine ⟨((admitted_iff d m).mp h).2, ?_, ?_⟩ <;>
    simp only [b1Message_size, b2Message_size, dstPrime_length, domainTag_length] <;>
    have := h.1 <;> omega

/-- Big-endian OS2IP, with the head byte weighted by the length of its suffix. -/
def os2ip : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat * 256 ^ bs.length + os2ip bs

private theorem os2ip_foldl (bytes : List UInt8) (acc : Nat) :
    bytes.foldl (fun a b => a * 256 + b.toNat) acc = acc * 256 ^ bytes.length + os2ip bytes := by
  induction bytes generalizing acc with
  | nil => simp [os2ip]
  | cons b bytes ih =>
    simp [ih, os2ip, Nat.pow_succ', Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem os2ip_lt (bytes : List UInt8) : os2ip bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => decide
  | cons b bytes ih =>
    have hb : b.toNat < 256 := b.toNat_lt_size
    calc
      os2ip (b :: bytes) < b.toNat * 256 ^ bytes.length + 256 ^ bytes.length :=
        Nat.add_lt_add_left ih _
      _ = (b.toNat + 1) * 256 ^ bytes.length := by simp [Nat.add_mul]
      _ ≤ 256 * 256 ^ bytes.length := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by simp [Nat.pow_succ']

/-- Read the digest in place, reducing its unsigned big-endian value modulo the
Pallas base-field modulus (not the scalar modulus). -/
def digestToBase (b : Blake2b512.Digest) : Statement.BaseField :=
  Statement.baseOfNat (b.val.data.foldl (fun a byte => a * 256 + byte.toNat) 0)

theorem digestToBase_val (b : Blake2b512.Digest) :
    (digestToBase b).val = os2ip b.val.data.toList % Statement.pallasQ := by
  change (b.val.data.foldl (fun a byte => a * 256 + byte.toNat) 0) % Statement.pallasQ = _
  rw [← Array.foldl_toList, os2ip_foldl, Nat.zero_mul, Nat.zero_add]

theorem zeroPersonalization_bytes :
    Blake2b512.zeroPersonalization.val.data.toList = List.replicate 16 0 := by decide

structure Expansion where
  dst : List UInt8
  b0 : Blake2b512.Digest
  b1 : Blake2b512.Digest
  b2 : Blake2b512.Digest
  u0 : Statement.BaseField
  u1 : Statement.BaseField

/-- The three digest applications can be specialized by a checked evaluator.
Only the BLAKE2b specialization on `Admitted` inputs is protocol XMD. -/
def expandWith (f : ByteArray → Blake2b512.Digest) (d m : List UInt8) : Expansion :=
  let dst := domainTag d
  let dst' := dstPrime dst
  let b0 := f (b0Message m dst')
  let b1 := f (b1Message b0 dst')
  let b2 := f (b2Message b0 b1 dst')
  ⟨dst, b0, b1, b2, digestToBase b1, digestToBase b2⟩

/-- Only the three applications actually made by `f` need agree with `g`. -/
theorem expandWith_congr {f g : ByteArray → Blake2b512.Digest} {d m : List UInt8}
    (h0 : f (b0Message m (dstPrime (domainTag d))) = g (b0Message m (dstPrime (domainTag d))))
    (h1 : let msg := b1Message (expandWith f d m).b0 (dstPrime (domainTag d))
          f msg = g msg)
    (h2 : let msg := b2Message (expandWith f d m).b0 (expandWith f d m).b1 (dstPrime (domainTag d))
          f msg = g msg) :
    expandWith f d m = expandWith g d m := by
  simp only [expandWith] at h1 h2 ⊢
  rw [← h0, ← h1, ← h2]

/-- Raw BLAKE2b-512 XMD stages. Callers must establish `Admitted` before using
this result as the protocol expansion. -/
def expand (d m : List UInt8) : Expansion := expandWith Blake2b512.unpersonalized d m

theorem expand_eq_model (d m : List UInt8) :
    expand d m = expandWith (Blake2b512.Model.hash Blake2b512.zeroPersonalization) d m := by
  unfold expand
  rw [show Blake2b512.unpersonalized = Blake2b512.Model.hash Blake2b512.zeroPersonalization from
    funext (Blake2b512.hash_eq_model Blake2b512.zeroPersonalization)]

/-- The byte-level source equations. Each digest depends on the specified
bytes and earlier witnesses, not on the executable expansion. -/
structure Expands (d m : List UInt8) (e : Expansion) : Prop where
  admitted : Admitted d m
  dst : e.dst = d ++ "-pallas_XMD:BLAKE2b_SSWU_RO_".toUTF8.data.toList
  b0 : e.b0 = Blake2b512.Model.hash Blake2b512.zeroPersonalization
    (List.replicate 128 0 ++ m ++ [0, 128] ++ [0] ++ e.dst ++ [UInt8.ofNat e.dst.length]).toByteArray
  b1 : e.b1 = Blake2b512.Model.hash Blake2b512.zeroPersonalization
    (e.b0.val.data.toList ++ [1] ++ e.dst ++ [UInt8.ofNat e.dst.length]).toByteArray
  b2 : e.b2 = Blake2b512.Model.hash Blake2b512.zeroPersonalization
    (List.zipWith (· ^^^ ·) e.b0.val.data.toList e.b1.val.data.toList ++ [2] ++ e.dst ++
      [UInt8.ofNat e.dst.length]).toByteArray
  u0 : e.u0.val = os2ip e.b1.val.data.toList % Statement.pallasQ
  u1 : e.u1.val = os2ip e.b2.val.data.toList % Statement.pallasQ

private theorem eq_toByteArray_of_bytes {a : ByteArray} {bs : List UInt8}
    (h : a.data.toList = bs) : a = bs.toByteArray := by
  rw [ByteArray.ext_iff, ← Array.toList_inj, h, List.data_toByteArray, List.toList_toArray]

theorem expand_refines {d m : List UInt8} (h : Admitted d m) : Expands d m (expand d m) := by
  rw [expand_eq_model]
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals generalize Blake2b512.Model.hash Blake2b512.zeroPersonalization = f
  · simp [expandWith, domainTag, dstSuffix_ascii]
  · simpa only [expandWith, dstPrime, List.append_assoc] using
      congrArg f (eq_toByteArray_of_bytes (b0Message_bytes m (dstPrime (domainTag d))))
  · simpa only [expandWith, dstPrime, List.append_assoc] using
      congrArg f (eq_toByteArray_of_bytes (b1Message_bytes (expandWith f d m).b0 (dstPrime (domainTag d))))
  · simpa only [expandWith, dstPrime, List.append_assoc] using
      congrArg f (eq_toByteArray_of_bytes
        (b2Message_bytes (expandWith f d m).b0 (expandWith f d m).b1 (dstPrime (domainTag d))))
  · exact digestToBase_val (expandWith f d m).b1
  · exact digestToBase_val (expandWith f d m).b2

theorem Expands.unique {d m : List UInt8} {a b : Expansion} (ha : Expands d m a) (hb : Expands d m b) :
    a = b := by
  have hd : a.dst = b.dst := ha.dst.trans hb.dst.symm
  have h0 : a.b0 = b.b0 := ha.b0.trans (by simpa only [hd] using hb.b0.symm)
  have h1 : a.b1 = b.b1 := ha.b1.trans (by simpa only [hd, h0] using hb.b1.symm)
  have h2 : a.b2 = b.b2 := ha.b2.trans (by simpa only [hd, h0, h1] using hb.b2.symm)
  have hu0 : a.u0 = b.u0 := Fin.ext (ha.u0.trans (by simpa only [h1] using hb.u0.symm))
  have hu1 : a.u1 = b.u1 := Fin.ext (ha.u1.trans (by simpa only [h2] using hb.u1.symm))
  cases a
  cases b
  exact Expansion.mk.injEq .. |>.mpr ⟨hd, h0, h1, h2, hu0, hu1⟩

theorem expands_iff {d m : List UInt8} {e : Expansion} :
    Expands d m e ↔ Admitted d m ∧ e = expand d m := by
  constructor
  · intro h
    exact ⟨h.admitted, h.unique (expand_refines h.admitted)⟩
  · rintro ⟨h, rfl⟩
    exact expand_refines h

theorem admitted_iff_existsUnique (d m : List UInt8) :
    Admitted d m ↔ ∃ e : Expansion, Expands d m e ∧ ∀ e', Expands d m e' → e' = e := by
  constructor
  · intro h
    exact ⟨expand d m, expand_refines h, fun _ he => he.unique (expand_refines h)⟩
  · rintro ⟨_, h, _⟩
    exact h.admitted

end Zcash.Primitives.Pallas.GroupHash
