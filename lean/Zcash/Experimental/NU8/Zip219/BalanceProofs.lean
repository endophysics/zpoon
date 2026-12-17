module

public import Zcash.Experimental.NU8.Zip219.BalanceExec

@[expose] public section

namespace Zcash.Experimental.NU8.Zip219

open Zcash.Network.Historical Zcash.Validation.Historical

private theorem loop_iff (consensus : Consensus) (xs : List Facts) :
    ∀ (i : Nat) (start : Int) (after : List Int), SourceMoney consensus start →
      (balanceLoop consensus i start xs = .ok after ↔ BalanceSteps consensus start xs after) := by
  induction xs with
  | nil =>
      intro i start after parent
      simp only [balanceLoop, Except.ok.injEq]
      constructor
      · intro h; subst after; exact .nil _
      · intro h; cases h; rfl
  | cons x xs ih =>
      intro i start after parent
      have delta : x.flow.delta = -x.balance := Zcash.Accounting.PoolEffects.Flow.ofBalance_delta _
      have parentSigned : SourceSignedMoney consensus start := by
        simp only [SourceMoney] at parent
        simp only [SourceSignedMoney]
        omega
      have addOk (operand : SourceSignedMoney consensus x.balance)
          (range : SourceMoney consensus (start + x.flow.delta)) :
          checkedSignedAdd consensus start x.flow.delta = some (start + x.flow.delta) := by
        simp only [checkedSignedAdd, signedMoneyRange, Bool.and_eq_true, decide_eq_true_eq,
          SourceSignedMoney] at parentSigned operand ⊢
        simp only [SourceMoney] at range
        rw [delta] at range ⊢
        simp only [ite_eq_left_iff]
        omega
      constructor
      · intro accepted
        simp only [balanceLoop] at accepted
        split at accepted
        · simp at accepted
        · rename_i operandBool
          split at accepted
          · simp at accepted
          · rename_i next hnext
            split at accepted
            · simp at accepted
            · rename_i rangeBool
              have operand : SourceSignedMoney consensus x.balance := by
                simpa [signedMoneyRange, SourceSignedMoney] using operandBool
              have range : SourceMoney consensus next := by
                simpa [moneyRange, SourceMoney] using rangeBool
              have eqnext : next = start + x.flow.delta := by
                unfold checkedSignedAdd at hnext
                dsimp only at hnext
                split at hnext <;> simp_all
              cases hrest : balanceLoop consensus (i + 1) next xs with
              | error e => simp [hrest, Except.map] at accepted
              | ok tail =>
                  simp [hrest, Except.map] at accepted
                  subst after
                  exact .cons operand range eqnext ((ih _ _ _ range).mp hrest)
      · intro steps
        cases steps with
        | cons operand range recurrence rest =>
            subst_vars
            have ob : signedMoneyRange consensus x.balance = true := by
              simpa [signedMoneyRange, SourceSignedMoney] using operand
            have rb : moneyRange consensus (start + x.flow.delta) = true := by
              simpa [moneyRange, SourceMoney] using range
            have hb := (ih (i + 1) _ _ range).mpr rest
            simp [balanceLoop, ob, addOk operand range, rb, hb, Except.map]

theorem transition_iff (consensus : Consensus) (start : Int) (xs : List Facts)
    (after : List Int) : transition consensus start xs = .ok after ↔ Transition consensus start xs after := by
  by_cases parent : SourceMoney consensus start
  · have hb : moneyRange consensus start = true := by simpa [moneyRange, SourceMoney] using parent
    simpa [transition, hb, Transition, parent] using loop_iff consensus xs 0 start after parent
  · have hb : moneyRange consensus start = false := by
      cases h : moneyRange consensus start with
      | false => rfl
      | true => exact False.elim (parent (by simpa [moneyRange, SourceMoney] using h))
    simp [transition, hb, Transition, parent]

private theorem steps_nonIncreasing {consensus : Consensus} {start : Int} {xs : List Facts}
    {after : List Int} (steps : BalanceSteps consensus start xs after)
    (signs : ∀ x ∈ xs, 0 ≤ x.balance) : NonIncreasingSteps consensus start xs after := by
  induction steps with
  | nil => exact .nil _
  | @cons start x xs next after operand range recurrence rest ih =>
      have sign := signs x (by simp)
      have rec' : next = start - x.balance := by
        simpa [Facts.flow, Zcash.Accounting.PoolEffects.Flow.ofBalance_delta, Int.sub_eq_add_neg] using recurrence
      exact .cons range rec' (by omega) (ih (by intro y hy; exact signs y (by simp [hy])))

private theorem steps_final {consensus : Consensus} {start : Int} {xs : List Facts}
    {after : List Int} (steps : NonIncreasingSteps consensus start xs after)
    (parent : SourceMoney consensus start) :
    after.getLastD start = start - (xs.map Facts.balance).sum ∧
      SourceMoney consensus (after.getLastD start) ∧ after.getLastD start ≤ start := by
  induction steps with
  | nil => simp [parent]
  | @cons start x xs next after range recurrence decreasing rest ih =>
      have h := ih range
      cases after with
      | nil =>
          cases rest
          simp only [List.getLastD_cons, List.getLastD_nil, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, Int.sub_zero] at *
          exact ⟨by omega, range, decreasing⟩
      | cons a as =>
          simp only [List.getLastD_cons, List.map_cons, List.sum_cons] at *
          exact ⟨by omega, h.2.1, by omega⟩

theorem Transition.nonIncreasing {consensus : Consensus} {start : Int} {xs : List Facts}
    {after : List Int} (transition : Transition consensus start xs after)
    (signs : ∀ x ∈ xs, 0 ≤ x.balance) : NonIncreasing consensus start xs after := by
  obtain ⟨parent, steps⟩ := transition
  have monotone := steps_nonIncreasing steps signs
  exact ⟨parent, monotone, steps_final monotone parent⟩

end Zcash.Experimental.NU8.Zip219
