module

public import Zcash.Pools.Sprout.Statement.Ed25519.Decode

@[expose] public section

namespace Zcash.Pools.Sprout.Statement.Ed25519

/-- Canonical compression, distinct from the permissive decoder. The y
coordinate is its canonical field representative; x = 0 has sign zero. -/
def encode (q : Point) : Nat := q.y.val + 2 ^ 255 * (q.x.val % 2)

theorem encode_eq (q : Point) : encode q = q.y.val + 2 ^ 255 * (q.x.val % 2) := rfl

private theorem y_lt_width (q : Point) : q.y.val < 2 ^ 255 :=
  q.y.isLt.trans (by decide)

theorem encode_lt (q : Point) : encode q < 2 ^ 256 := by
  have hy := y_lt_width q
  rcases Nat.mod_two_eq_zero_or_one q.x.val with h | h <;> rw [encode, h] <;> omega

theorem encode_low (q : Point) : encode q % 2 ^ 255 = q.y.val := by
  rw [encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (y_lt_width q)]

theorem encode_sign (q : Point) : encode q / 2 ^ 255 = q.x.val % 2 := by
  rw [encode, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (y_lt_width q), zero_add]

theorem decodes_encode {q : Point} (hq : q.onCurve) : Decodes (encode q) q := by
  exact ⟨encode_lt q, (by rw [encode_low, Nat.mod_eq_of_lt q.y.isLt]), hq, Or.inr (encode_sign q).symm⟩

@[simp] theorem decode_encode {q : Point} (hq : q.onCurve) : decode (encode q) = some q :=
  decode_eq_some_iff.mpr (decodes_encode hq)

theorem encode_injective_onCurve {q r : Point} (hq : q.onCurve) (hr : r.onCurve)
    (he : encode q = encode r) : q = r :=
  decodes_unique (he ▸ decodes_encode hq) (decodes_encode hr)

/-- A decodable word round-trips exactly only if its unreduced low bits fit in
one field element and a zero x coordinate is encoded with zero sign. -/
theorem encode_eq_raw_iff {raw : Nat} {q : Point} (hq : Decodes raw q) :
    encode q = raw ↔ raw % 2 ^ 255 < p ∧ (q.x.val ≠ 0 ∨ raw / 2 ^ 255 = 0) := by
  constructor
  · rintro rfl
    rw [encode_low, encode_sign]
    refine ⟨q.y.isLt, ?_⟩
    by_cases hz : q.x.val = 0
    · exact Or.inr (by simp [hz])
    · exact Or.inl hz
  · rintro ⟨hy, hz⟩
    have hy' : q.y.val = raw % 2 ^ 255 := hq.2.1.trans (Nat.mod_eq_of_lt hy)
    have hx : q.x.val % 2 = raw / 2 ^ 255 := by
      rcases hq.2.2.2 with h | h
      · rw [h, Nat.zero_mod, hz.resolve_left (not_not_intro h)]
      · exact h
    rw [encode, hy', hx, Nat.mod_add_div]

end Zcash.Pools.Sprout.Statement.Ed25519
