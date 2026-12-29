module

import Zcash.Experimental.NU8.Parallel.SpendBatch.Quantified
import Mathlib.Data.ZMod.Basic

namespace Zcash.Experimental.NU8.Parallel.SpendBatch.Tests

/-- Toy signed conservation in a prime-order additive group, independent of
    the production signature algebra. Nonzero draws need not be distinct. -/
private def balances {n : Nat} (x : Draws n 2) : Prop :=
  ((x 0).val : ZMod n) - (x 1).val = 0

private theorem toy_balances {n : Nat} {x : Draws n 2} (h : balances x) : x 0 = x 1 := by
  cases n with
  | zero => exact Fin.elim0 (x 0)
  | succ n =>
    have eq := sub_eq_zero.mp h
    apply Fin.ext
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (x 0).isLt, Nat.mod_eq_of_lt (x 1).isLt] using
      congrArg ZMod.val eq

example : (∃ x : Draws 5 2, (x 0).val ≠ 0 ∧ (x 1).val ≠ 0 ∧ balances x) ∧
    ¬ ∃ x : Draws 5 2, Admitted (Fin.elim0 : Draws 5 0) x ∧ balances x := by
  refine ⟨⟨fun _ => 1, by decide, by decide, sub_self _⟩, ?_⟩
  rintro ⟨x, adm, balanced⟩
  exact (by decide : (0 : Fin 2) ≠ 1) (adm.2 (toy_balances balanced))

private def toyAcceptedPairs (distinct : Bool) : List (Nat × Nat) :=
  (List.range 5).flatMap fun (a : Nat) => (List.range 5).filterMap fun (b : Nat) =>
    if a ≠ 0 ∧ b ≠ 0 ∧ (distinct = true → a ≠ b) ∧ ((a : ZMod 5) - (b : ZMod 5) = 0)
    then some (a, b) else none

example : toyAcceptedPairs false = [(1, 1), (2, 2), (3, 3), (4, 4)] ∧
    toyAcceptedPairs true = [] := by decide

/-- There is no second fill after admitting a value and seeing it again in
    a later chunk of the same group. The rejection reports allocated bytes. -/
example (s : Opportunity) (q : s.Raw) {j : Fin s.drawCount} {i : Fin s.prior.size}
    (dup : q j = s.prior.values i) :
    s.evaluate q ⟨.available, .exact⟩ = ⟨.error .drawCheck, some (16 * s.drawCount)⟩ := by
  classical
  have bad : ¬ Admitted s.prior.values q := fun admits => (admits.1 j).2 i dup
  simp [Opportunity.evaluate, bad]

/-- A known malformed suffix does not bypass the provider's operational
    failure when the preceding prefix still needs an allocation. -/
example (s : Opportunity) (q : s.Raw) (hasPrefix : s.drawCount ≠ 0)
    (malformed : ∃ m ∈ s.members, ¬ m.EncodingValid) :
    s.evaluate q ⟨.fillFailure, .exact⟩ = ⟨.error .fillFailure, some 0⟩ ∧
      (s.evaluate q ⟨.available, .exact⟩).verdict ≠ .ok true := by
  classical
  exact ⟨by simp [Opportunity.evaluate, hasPrefix], s.malformed_ne_positive malformed⟩

end Zcash.Experimental.NU8.Parallel.SpendBatch.Tests
