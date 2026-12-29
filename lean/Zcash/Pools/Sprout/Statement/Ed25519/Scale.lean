module

public import Zcash.Pools.Sprout.Statement.Ed25519.Arithmetic

@[expose] public section

namespace Zcash.Pools.Sprout.Statement.Ed25519

/-- The generic complete Edwards instance supplies binary double-and-add.
The scalar is an arbitrary natural number, with no reduction modulo `ell`. -/
def scale (n : Nat) (q : GroupPoint) : GroupPoint := n • q

@[simp] theorem scale_zero (q : GroupPoint) : scale 0 q = groupIdentity := by
  rw [scale, zero_nsmul, zero_eq_groupIdentity]

@[simp] theorem scale_one (q : GroupPoint) : scale 1 q = q := one_nsmul _

theorem scale_double (n : Nat) (q : GroupPoint) :
    scale (2 * n) q = add (scale n q) (scale n q) := by
  simp only [scale, add, two_mul, add_nsmul]

theorem scale_odd (n : Nat) (q : GroupPoint) :
    scale (2 * n + 1) q = add (add (scale n q) (scale n q)) q := by
  simp only [scale, add, two_mul, add_nsmul, one_nsmul]

theorem scales_self (n : Nat) (q : GroupPoint) : Scales n q.val (scale n q).val := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      rw [scale_zero]
      exact .zero _ q.property
    have hl := Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide : 1 < 2)
    have hh := ih (n / 2) hl
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have h : n = 2 * (n / 2) := by omega
      have hs := Scales.even (by omega : 0 < n / 2) hh (adds_self (scale (n / 2) q) _)
      rwa [← scale_double, ← h] at hs
    · have h : n = 2 * (n / 2) + 1 := by omega
      have hs := Scales.odd hh (adds_self (scale (n / 2) q) _)
        (adds_self (add (scale (n / 2) q) (scale (n / 2) q)) q)
      rwa [← scale_odd, ← h] at hs

private theorem scales_sound {n : Nat} {q r : Point} (h : Scales n q r) :
    ∀ hq : q.onCurve, (scale n ⟨q, hq⟩).val = r := by
  induction h with
  | zero q h => intro hq; rw [scale_zero]; rfl
  | even hn _ ha ih =>
    intro hq
    rw [← ih hq] at ha
    rw [scale_double]
    exact (adds_iff _ _ _).mp ha
  | odd _ ha hb ih =>
    intro hq
    rw [← ih hq] at ha
    rw [← (adds_iff _ _ _).mp ha] at hb
    rw [scale_odd]
    exact (adds_iff _ _ _).mp hb

/-- Scalar multiplication refines the statement in both directions. -/
theorem scales_iff (n : Nat) (q : GroupPoint) (r : Point) :
    Scales n q.val r ↔ (scale n q).val = r :=
  ⟨fun h => scales_sound h q.property, fun h => h ▸ scales_self n q⟩

theorem Scales.onCurve {n : Nat} {q r : Point} (h : Scales n q r) : q.onCurve := by
  induction h with
  | zero _ h => exact h
  | even _ _ _ ih | odd _ _ _ ih => exact ih

theorem Scales.functional {n : Nat} {q r r' : Point} (h : Scales n q r) (h' : Scales n q r') :
    r = r' := (scales_sound h h.onCurve).symm.trans (scales_sound h' h.onCurve)

end Zcash.Pools.Sprout.Statement.Ed25519
