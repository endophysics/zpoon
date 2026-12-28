module

public import Zcash.Validation.Historical.ScriptEcdsa
public import Zcash.Pools.Transparent.Script.VM.SigningSpec
public import Zcash.Pools.Transparent.Script.VM.Replay
public import Zcash.Primitives.ChaCha20Poly1305.EthLib.Base
public import Zcash.Primitives.EthLib.Cryptography.Proofs.Secp256k1.Ecdsa
public import Zcash.Primitives.EthLib.Cryptography.Proofs.Secp256k1.Encoding

@[expose] public section

namespace Zcash.Validation.Historical.ScriptEcdsa

open Zcash.Pools.Transparent.Script
open EthLib.Cryptography.Secp256k1

/-- The overlapping byte-order helpers are definitionally identical to the
already qualified AEAD port from the same upstream revision. -/
theorem prior_byte_order :
    EthLib.Base.ByteOrder.ofLE (n := n) =
      Zcash.Primitives.ChaCha20Poly1305.EthLib.Base.ByteOrder.ofLE (n := n) ∧
    EthLib.Base.ByteOrder.toLE =
      Zcash.Primitives.ChaCha20Poly1305.EthLib.Base.ByteOrder.toLE :=
  ⟨rfl, rfl⟩

theorem prior_byte_access :
    EthLib.Base.bytesOfVector (n := n) =
      Zcash.Primitives.ChaCha20Poly1305.EthLib.Base.bytesOfVector (n := n) ∧
    EthLib.Base.byteAtOrZero =
      Zcash.Primitives.ChaCha20Poly1305.EthLib.Base.byteAtOrZero ∧
    EthLib.Base.xorByteArray =
      Zcash.Primitives.ChaCha20Poly1305.EthLib.Base.xorByteArray :=
  ⟨rfl, rfl, by
    funext a b
    unfold EthLib.Base.xorByteArray Zcash.Primitives.ChaCha20Poly1305.EthLib.Base.xorByteArray
    suffices ∀ i acc, EthLib.Base.xorByteArray.go b i acc =
        Zcash.Primitives.ChaCha20Poly1305.EthLib.Base.xorByteArray.go b i acc from this 0 a
    intro i acc
    induction i, acc using EthLib.Base.xorByteArray.go.induct b with
    | case1 i acc h ih =>
      rw [EthLib.Base.xorByteArray.go, Zcash.Primitives.ChaCha20Poly1305.EthLib.Base.xorByteArray.go,
        dite_eq_left h, dite_eq_left h]
      exact ih
    | case2 i acc h =>
      rw [EthLib.Base.xorByteArray.go, Zcash.Primitives.ChaCha20Poly1305.EthLib.Base.xorByteArray.go,
        dite_eq_right h, dite_eq_right h]⟩

/-- The selected scalar domain, independent of DER integer syntax. -/
def Scalar (v : Nat) : Prop := 0 < v ∧ v < Fn.modulus

/-- Big-endian Horner evaluation of the original octets, without reduction. -/
def unsigned (bytes : ByteArray) : Nat := bytes.data.toList.foldl (fun acc b => 256 * acc + b.toNat) 0

theorem be_eq_unsigned (bytes : ByteArray) : be bytes = unsigned bytes :=
  EthLib.Base.ByteOrder.ofBE_eq_foldl _

theorem unsigned_lt (bytes : ByteArray) : unsigned bytes < 256 ^ bytes.size := by
  rw [← be_eq_unsigned]
  change EthLib.Base.ByteOrder.ofBE bytes.data.toList < 256 ^ bytes.data.size
  rw [← Array.length_toList]
  exact EthLib.Base.ByteOrder.ofBE_lt _

private theorem byte_push_of_lt {bytes : ByteArray} {i : Nat} (tag : UInt8) (h : i < bytes.size) :
    byte (bytes.push tag) i = byte bytes i := by
  change ((bytes.data.push tag)[i]?.getD 0).toNat = (bytes.data[i]?.getD 0).toNat
  have hn : i ≠ bytes.data.size := Nat.ne_of_lt h
  rw [Array.getElem?_push, ite_eq_right hn]

/-- StrictDER tests the whole operand, not just its ASN.1 sequence. The hash
selector contributes exactly one octet to the operand's length and is not an
integer payload byte, including when either integer has length one. -/
theorem strictDER_push_iff (der : ByteArray) (tag : UInt8) :
    VM.StrictDER (der.push tag) ↔ DerSyntax der := by
  unfold VM.StrictDER DerSyntax
  simp only [ByteArray.size_push]
  constructor <;> intro h
  · obtain ⟨lo, hi, seq, len, hr, hall, rt, rpos, rp, rmin, st, spos, sp, smin⟩ := h
    have B (i : Nat) (ok : i < der.size) := byte_push_of_lt tag ok
    have br := B 3 (by omega)
    simp only [br] at hall st sp smin hr rpos rmin spos
    have bs := B (5 + byte der 3) (by omega)
    simp only [bs] at hall spos smin
    refine ⟨by omega, by omega, (B 0 (by omega)).symm.trans seq, ?_, by omega,
      by omega, (B 2 (by omega)).symm.trans rt, rpos, ?_, ?_, ?_, spos, ?_, ?_⟩
    · rw [← B 1 (by omega)]; omega
    · rwa [B 4 (by omega)] at rp
    · rcases rmin with short | notZero | padded
      · exact Or.inl short
      · exact Or.inr (Or.inl (by rwa [B 4 (by omega)] at notZero))
      · exact Or.inr (Or.inr (by rwa [B 5 (by omega)] at padded))
    · rwa [B _ (by omega)] at st
    · rwa [B _ (by omega)] at sp
    · rcases smin with short | notZero | padded
      · exact Or.inl short
      · exact Or.inr (Or.inl (by rwa [B _ (by omega)] at notZero))
      · by_cases short : byte der (5 + byte der 3) ≤ 1
        · exact Or.inl short
        · exact Or.inr (Or.inr (by rwa [B _ (by omega)] at padded))
  · obtain ⟨lo, hi, seq, len, hr, hall, rt, rpos, rp, rmin, st, spos, sp, smin⟩ := h
    have B (i : Nat) (ok : i < der.size) := byte_push_of_lt tag ok
    have br := B 3 (by omega)
    have bs := B (5 + byte der 3) (by omega)
    simp only [br, bs]
    refine ⟨by omega, by omega, (B 0 (by omega)).trans seq, ?_, by omega,
      by omega, (B 2 (by omega)).trans rt, rpos, ?_, ?_, ?_, spos, ?_, ?_⟩
    · rw [B 1 (by omega)]; omega
    · rwa [B _ (by omega)]
    · rcases rmin with short | notZero | padded
      · exact Or.inl short
      · exact Or.inr (Or.inl (by rwa [B _ (by omega)]))
      · exact Or.inr (Or.inr (by rwa [B _ (by omega)]))
    · rwa [B _ (by omega)]
    · rwa [B _ (by omega)]
    · rcases smin with short | notZero | padded
      · exact Or.inl short
      · exact Or.inr (Or.inl (by rwa [B _ (by omega)]))
      · by_cases short : byte der (5 + byte der 3) ≤ 1
        · exact Or.inl short
        · exact Or.inr (Or.inr (by rwa [B _ (by omega)]))

/-- Canonical DER requires the sequence and the two minimal nonnegative
integers. The two values are read from their original unmodified payloads. -/
def EncodesDer (der : ByteArray) (r s : Nat) : Prop :=
  DerSyntax der ∧ r = unsigned (der.extract 4 (4 + byte der 3)) ∧
    s = unsigned (der.extract (byte der 3 + 6) der.size)

theorem decodeDer_iff {der : ByteArray} {r s : Nat} :
    decodeDer der = some (r, s) ↔ EncodesDer der r s := by
  by_cases h : DerSyntax der <;> simp [decodeDer, EncodesDer, h, be_eq_unsigned, eq_comm]

/-- Relation between a raw key and the SEC1 form passed to the point decoder.
In a hybrid key only octet zero changes, after its parity check succeeds. -/
def Canonical (key sec : ByteArray) : Prop :=
  let hybrid := key.size = 65 ∧ (byte key 0 = 6 ∨ byte key 0 = 7)
  (¬ hybrid ∧ sec = key) ∨ (hybrid ∧ byte key 64 % 2 = byte key 0 % 2 ∧ sec = key.set! 0 4)

theorem canonicalKey_iff {key sec : ByteArray} :
    canonicalKey key = some sec ↔ Canonical key sec := by
  by_cases h : key.size = 65 ∧ (byte key 0 = 6 ∨ byte key 0 = 7) <;>
    by_cases p : byte key 64 % 2 = byte key 0 % 2 <;>
      simp [canonicalKey, Canonical, h, p, Option.some.injEq, eq_comm (a := sec)]

/-- Exact SEC1 admissibility, extended to the two parity-bound hybrid forms. -/
def EncodesKey (key : ByteArray) (q : Point) : Prop :=
  q.isOnCurve = true ∧ q ≠ Point.infinity ∧
    (Canonical key q.encodeCompressed ∨ Canonical key q.encodeUncompressed)

theorem decodeKey_iff {key : ByteArray} {q : Point} :
    decodeKey key = some q ↔ EncodesKey key q := by
  constructor
  · intro h
    cases c : canonicalKey key with
    | none => simp [decodeKey, c] at h
    | some sec =>
      have parsed : Point.decode sec = .ok q := by
        cases d : Point.decode sec <;> simp_all [decodeKey, Except.toOption]
      obtain ⟨on, notInf, cmp | unc⟩ := (Point.decode_eq_ok_iff ..).mp parsed
      · exact ⟨on, notInf, Or.inl (canonicalKey_iff.mp (cmp ▸ c))⟩
      · exact ⟨on, notInf, Or.inr (canonicalKey_iff.mp (unc ▸ c))⟩
  · rintro ⟨on, notInf, cmp | unc⟩
    · simp [decodeKey, canonicalKey_iff.mpr cmp, Point.decode_encodeCompressed on notInf, Except.toOption]
    · simp [decodeKey, canonicalKey_iff.mpr unc, Point.decode_encodeUncompressed on notInf, Except.toOption]

/-- Coordinate decoding rejects widths and integers outside the base field. -/
theorem fieldOfBytes_iff {octets : ByteArray} {x : Fp} :
    EthLib.Cryptography.Sec1.fieldOfBytes? sec1 octets = some x ↔
      octets.size = 32 ∧ x.val = unsigned octets := by
  by_cases h : octets.size = 32
  · simp only [EthLib.Cryptography.Sec1.fieldOfBytes?, sec1, h, ite_true, true_and,
      EthLib.Base.ByteOrder.ofBE?]
    rw [show EthLib.Base.ByteOrder.ofBE octets.data.toList = unsigned octets from be_eq_unsigned _]
    split
    · simp [← Fin.val_inj, eq_comm]
    · exact ⟨by simp, fun ht => False.elim (by omega)⟩
  · simp [EthLib.Cryptography.Sec1.fieldOfBytes?, sec1, h]

/-- Compressed recovery is complete for the indicated coordinate and parity. -/
theorem decompress_iff {x : Fp} {odd : Bool} {q : Point} :
    Point.decompress x odd = .ok q ↔
      ∃ y : Fp, q = Point.affine x y ∧ Fp.toZMod y * Fp.toZMod y =
        Fp.toZMod x * Fp.toZMod x * Fp.toZMod x + 7 ∧ decide (y.val % 2 = 1) = odd := by
  simp only [decompress_eq_ok_iff, Point.isOnCurve_affine]

/-- Every admitted key is a nonidentity member of the order-n group. -/
theorem decodeKey_group {key : ByteArray} {q : Point} (h : decodeKey key = some q) :
    Point.toPoint q ≠ 0 ∧ Fn.modulus • Point.toPoint q = 0 := by
  obtain ⟨on, notInf, _⟩ := decodeKey_iff.mp h
  exact ⟨fun z => notInf ((Point.toPoint_eq_zero on).mp z), nsmul_order _⟩

/-- SEC 1 verification stated entirely in the independently defined Mathlib
curve group and scalar field. Having affine coordinates excludes infinity. -/
def Equation (q : Point) (e r s : Nat) : Prop :=
  Scalar r ∧ Scalar s ∧ q ≠ Point.infinity ∧ q.isOnCurve = true ∧
  ∃ x y : Fp, (Point.affine x y).isOnCurve = true ∧
    Point.toPoint (.affine x y) =
      ((e : ZMod Fn.modulus) / (s : ZMod Fn.modulus)) • Point.toPoint Point.generator +
      ((r : ZMod Fn.modulus) / (s : ZMod Fn.modulus)) • Point.toPoint q ∧ x.val % Fn.modulus = r

/-- A verification request is over the already produced digest. No digest
oracle, native validity, general curve laws, or primality are assumed. -/
def Valid (key der digest : ByteArray) : Prop :=
  digest.size = 32 ∧ ∃ q r s, EncodesKey key q ∧ EncodesDer der r s ∧ Equation q (unsigned digest) r s

theorem verify_iff {key der digest : ByteArray} : verify key der digest = true ↔ Valid key der digest := by
  by_cases width : digest.size = 32
  · simp only [verify, verifyChecked, width, dite_true, Except.toOption, Option.getD_some, Valid, true_and]
    simp only [← decodeKey_iff, ← decodeDer_iff]
    cases ds : decodeDer der with
    | none => simp [verifySized, ds]
    | some rs =>
      obtain ⟨r, s⟩ := rs
      cases dk : decodeKey key with
      | none => simp [verifySized, ds, dk]
      | some q =>
        have msg : Ecdsa.hashToInt (⟨digest.data, width⟩ : Vector UInt8 32) = unsigned digest :=
          be_eq_unsigned digest
        simpa [verifySized, ds, dk, Ecdsa.verify, msg, Ecdsa.domain, Equation, Scalar] using
          (Ecdsa.laws.verify_eq_true_iff (q := q) (e := unsigned digest) (r := r) (s := s))
  · simp [verify, verifyChecked, Valid, width, Except.toOption]

theorem verify_false_iff {key der digest : ByteArray} : verify key der digest = false ↔ ¬ Valid key der digest := by
  rw [← verify_iff]
  cases verify key der digest <;> simp

theorem verifyChecked_iff {key der digest : ByteArray} {b : Bool} :
    verifyChecked key der digest = .ok b ↔ digest.size = 32 ∧ verify key der digest = b := by
  by_cases h : digest.size = 32 <;> simp [verifyChecked, verify, h, Except.toOption]

theorem verifyChecked_width {key der digest : ByteArray} (h : digest.size ≠ 32) :
    verifyChecked key der digest = .error (.digest digest.size) := by simp [verifyChecked, h]

/-- Full-range SEC 1 verification is unchanged when a valid-range S is normalized. -/
theorem normalizeS_eq (q : Point) (digest : Vector UInt8 32) (r : Nat) {s : Nat} (hs : Scalar s) :
    Ecdsa.verify q digest r (if s ≤ Fn.modulus / 2 then s else Fn.modulus - s) =
      Ecdsa.verify q digest r s := by
  split
  · rfl
  · exact Ecdsa.verify_neg_s _ _ _ hs

theorem localAnswer_verify {t : VM.Trial} {digest : ByteArray} (width : digest.size = 32) (b : Bool) :
    localAnswer (.verify t digest b) = some (.verify t digest (verify t.candidate.key t.der digest)) := by
  simp [localAnswer, verify, verifyChecked, width, Except.toOption]

/-- A local answer preserves the event's entire site, trial and digest. Its
meaning holds without any assumption about the supplied hash interpretation. -/
theorem localAnswer_meaning {request reply : VM.Event} (base : VM.Primitives)
    (h : localAnswer request = some reply) : VM.Meaning (interpretation base) reply := by
  cases request with
  | attempt => simp [localAnswer] at h
  | hash => simp [localAnswer] at h
  | verify t d b =>
    by_cases w : d.size = 32
    · rw [localAnswer_verify w] at h
      cases h
      rfl
    · simp [localAnswer, verifyChecked, w, Except.toOption] at h

/-- At the actual VM signing boundary a verify event is preceded by its
original whole-operand DER, key syntax and policy checks. -/
theorem checked_trial {ctx : VM.Context} {c : VM.Candidate} {t : VM.Trial} {digest : ByteArray}
    {b : Bool} {result : Except VM.Failure Bool}
    (h : VM.Checked ctx c [.attempt c, .verify t digest b] result) :
    t = VM.makeTrial c ∧ c.operand = t.der.push t.tag ∧ DerSyntax t.der ∧
      VM.KeySyntax c.key ∧ VM.PolicyTag ctx t.tag ∧ ¬ VM.MissingSingle ctx t.tag ∧
      digest.size = 32 ∧ result = .ok b := by
  cases h with
  | verify _ der key suffix policy available width =>
    exact ⟨rfl, suffix, (strictDER_push_iff ..).mp (suffix ▸ der), key, policy, available, width, rfl⟩

/-- The same constructor handles true and false, selecting the continuation
before the rest of the trace is determined. -/
theorem runs_verify_local {α : Type} {t : VM.Trial} {digest : ByteArray} {k : Bool → VM.Plan α}
    {tail : List VM.Event} {out : Except VM.Failure α} (width : digest.size = 32)
    (run : VM.Runs (k (verify t.candidate.key t.der digest)) tail out) :
    VM.Runs (.verify t k) (.verify t digest (verify t.candidate.key t.der digest) :: tail) out :=
  .verify width run

/-- Replay the actual continuation of the local result, including a false
result followed by further trials or a Script failure. Hash and digest
meanings are left with their existing owners. -/
theorem replay_verify_local {α : Type} {t : VM.Trial} {digest : ByteArray} {k : Bool → VM.Plan α}
    {tail : List VM.Event} (width : digest.size = 32) :
    VM.replay (.verify t k) (.verify t digest (verify t.candidate.key t.der digest) :: tail) =
      VM.replay (k (verify t.candidate.key t.der digest)) tail := by
  simp [VM.replay, width]

end Zcash.Validation.Historical.ScriptEcdsa
