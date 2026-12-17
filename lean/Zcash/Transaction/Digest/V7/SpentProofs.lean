module

public import Zcash.Transaction.Digest.V7.ContextProofs
public import Zcash.Transaction.Digest.V7.TreeProofs

@[expose] public section

namespace Zcash.Transaction.Digest.V7
open Zcash.Encoding.Fields Zcash.Transaction.V7 Zcash.Types

/-! Read back the three *unhashed* spent messages. Equal aggregate sums
are insufficient. No injectivity of a cryptographic primitive is assumed. -/

private theorem cut {a b x y : ByteArray} (size : a.size = b.size) (same : a ++ x = b ++ y) :
    a = b ∧ x = y := by
  constructor
  · calc
      a = (a ++ x).extract 0 a.size := (ByteArray.extract_append_eq_left rfl).symm
      _ = b := by rw [same]; exact ByteArray.extract_append_eq_left size
  · calc
      x = (a ++ x).extract a.size (a ++ x).size :=
        (ByteArray.extract_append_eq_right rfl (by simp)).symm
      _ = y := by rw [same]; exact ByteArray.extract_append_eq_right size (by simp)

private theorem signed_inj {a b : Int} (ha : I64InRange a) (hb : I64InRange b)
    (same : Meaning.signed a = Meaning.signed b) : a = b := by
  change appendI64 .empty a = appendI64 .empty b at same
  have left := readI64_appendI64 .empty a ha
  dsimp only at left
  rw [same] at left
  exact (Prod.mk.inj (Except.ok.inj (left.symm.trans (readI64_appendI64 .empty b hb)))).1

private theorem word_inj {width a b : Nat} (ha : a < 256 ^ width) (hb : b < 256 ^ width)
    (same : Meaning.le width a = Meaning.le width b) : a = b := by
  have left := readLE_appendLE .empty width a ha
  unfold Meaning.le at same
  rw [same] at left
  exact (Prod.mk.inj (Except.ok.inj (left.symm.trans (readLE_appendLE .empty width b hb)))).1

private theorem script_cut {a b x y : ByteArray} (ha : a.size ≤ maxCompactSize64)
    (hb : b.size ≤ maxCompactSize64) (same : Meaning.sized a ++ x = Meaning.sized b ++ y) :
    a = b ∧ x = y := by
  simp only [Meaning.sized, Meaning.cs, ByteArray.append_assoc] at same
  have left := (readCompactSize64_iff ..).mpr (appendCompactSize64_spec_with_suffix .empty _ (a ++ x) ha)
  have right := (readCompactSize64_iff ..).mpr (appendCompactSize64_spec_with_suffix .empty _ (b ++ y) hb)
  rw [← ByteArray.size_append, same] at left
  rw [← ByteArray.size_append] at right
  have size := (Prod.mk.inj (Except.ok.inj (left.symm.trans right))).1
  rw [size] at same
  exact cut size (cut rfl same).2

private theorem pq_inj {a b : Transparent.PQOutput} (ha : I64InRange a.value) (hb : I64InRange b.value)
    (same : Meaning.pq a = Meaning.pq b) : a = b := by
  have front := cut (by simp [Meaning.le, Meaning.signed, appendLE_size]) (show
    Meaning.signed a.value ++ Meaning.le 1 a.format.toNat ++ Meaning.le 1 a.scheme.toNat ++ a.commitment.toWireBytes =
    Meaning.signed b.value ++ Meaning.le 1 b.format.toNat ++ Meaning.le 1 b.scheme.toNat ++ b.commitment.toWireBytes from same)
  have mid := cut (by simp [Meaning.le, Meaning.signed, appendLE_size]) front.1
  have head := cut (by simp [Meaning.le, Meaning.signed, appendLE_size]) mid.1
  have value := signed_inj ha hb head.1
  have format := UInt8.toNat_inj.mp (word_inj (width := 1) a.format.toNat_lt b.format.toNat_lt head.2)
  have scheme := UInt8.toNat_inj.mp (word_inj (width := 1) a.scheme.toNat_lt b.scheme.toNat_lt mid.2)
  have commitment : a.commitment = b.commitment := BitVec.eq_of_toNat_eq
    (word_inj (width := 32) a.commitment.isLt b.commitment.isLt front.2)
  cases a; cases b
  simp only [Transparent.PQOutput.mk.injEq]
  exact ⟨value, format, scheme, commitment⟩

private theorem legacy_readback {xs ys : List LegacySpentCoin}
    (hx : ∀ c ∈ xs, I64InRange c.output.value ∧ c.output.scriptPubKey.size ≤ maxCompactSize64)
    (hy : ∀ c ∈ ys, I64InRange c.output.value ∧ c.output.scriptPubKey.size ≤ maxCompactSize64)
    (points : xs.map (·.outpoint) = ys.map (·.outpoint))
    (values : Meaning.each (fun c => Meaning.signed c.output.value) xs =
      Meaning.each (fun c => Meaning.signed c.output.value) ys)
    (scripts : Meaning.each (fun c => Meaning.sized c.output.scriptPubKey) xs =
      Meaning.each (fun c => Meaning.sized c.output.scriptPubKey) ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using points
  | cons a xs ih =>
    cases ys with
    | nil => simp at points
    | cons b ys =>
      simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, List.cons.injEq, Meaning.each] at hx hy points values scripts
      have vals := cut (by simp [Meaning.signed, Meaning.le, appendLE_size]) values
      have sigs := script_cut hx.1.2 hy.1.2 scripts
      have tail := ih hx.2 hy.2 points.2 vals.2 sigs.2
      have value := signed_inj hx.1.1 hy.1.1 vals.1
      rcases a with ⟨_, ⟨_, _⟩⟩
      rcases b with ⟨_, ⟨_, _⟩⟩
      simp only [LegacySpentCoin.mk.injEq, Zcash.Transaction.Transparent.Wire.Output.mk.injEq, List.cons.injEq]
      exact ⟨⟨points.1, value, sigs.1⟩, tail⟩

private theorem pq_readback {xs ys : List PQSpentCoin}
    (hx : ∀ c ∈ xs, I64InRange c.output.value) (hy : ∀ c ∈ ys, I64InRange c.output.value)
    (points : xs.map (·.outpoint) = ys.map (·.outpoint))
    (bytes : Meaning.each (fun c => Meaning.pq c.output) xs = Meaning.each (fun c => Meaning.pq c.output) ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using points
  | cons a xs ih =>
    cases ys with
    | nil => simp at points
    | cons b ys =>
      simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, List.cons.injEq, Meaning.each] at hx hy points bytes
      have parts := cut (by simp [Meaning.pq, Meaning.signed, Meaning.le, Hash32.toWireBytes,
        Hash32.appendWireBytes, appendLE_size]) bytes
      have tail := ih hx.2 hy.2 points.2 parts.2
      have head := pq_inj hx.1 hy.1 parts.1
      cases a; cases b
      simp only [List.cons.injEq, PQSpentCoin.mk.injEq]
      exact ⟨⟨points.1, head⟩, tail⟩

/-- For the same transaction and occurrence, a change to any associated
spent field changes at least one actual child message for every signer. -/
theorem CoinsMatch.changed_message {v occurrence a b} (ha : CoinsMatch v occurrence a)
    (hb : CoinsMatch v occurrence b) (different : a ≠ b) (left right : List Signing) :
    (Build.sign a left).amounts.body ≠ (Build.sign b right).amounts.body ∨
    (Build.sign a left).scripts.body ≠ (Build.sign b right).scripts.body ∨
    (Build.sign a left).pqSpent.body ≠ (Build.sign b right).pqSpent.body := by
  apply spent_dependency
  by_cases values : Meaning.amounts a = Meaning.amounts b
  case neg => exact Or.inl values
  right
  by_cases scripts : Meaning.scripts a = Meaning.scripts b
  case neg => exact Or.inl scripts
  right
  intro outputs
  have legacy := legacy_readback ha.2.2.2.1 hb.2.2.2.1 (ha.2.1.trans hb.2.1.symm) values scripts
  have pq := pq_readback ha.2.2.2.2 hb.2.2.2.2 (ha.2.2.1.trans hb.2.2.1.symm) outputs
  apply different
  cases a; cases b
  exact (Coins.mk.injEq ..).mpr ⟨ha.1.trans hb.1.symm, legacy, pq⟩

end Zcash.Transaction.Digest.V7
