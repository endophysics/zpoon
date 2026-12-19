module

public import Zcash.Experimental.NU8.Authorization.PQ.VM

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.PQ.VM

private def Metered (limit start : Nat) (p : Plan) : Prop :=
  ∀ events n, Runs p events (.ok n) →
    n ≤ limit ∧ n = start + verifyEvents events ∧ acceptedEvents events

private theorem failed {limit start e} : Metered limit start (.done (.error e)) := by
  intro events n path
  cases path

private theorem terminal {limit count} (ok : count ≤ limit) : Metered limit count (.done (.ok count)) := by
  intro events n path
  cases path
  exact ⟨ok, rfl, by simp [acceptedEvents]⟩

private theorem stopped {limit count} (ok : count ≤ limit) (s) : Metered limit count (finish count s) := by
  unfold finish
  split
  · exact failed
  · split
    · split
      · exact terminal ok
      · exact failed
    · exact failed

private theorem resumed {limit count next} (tail : ∀ s, Metered limit count (next count s)) (result) :
    Metered limit count (proceed next count result) := by
  cases result with
  | error => exact failed
  | ok s =>
    simp only [proceed]
    split
    · exact failed
    · exact tail _

private theorem shift (events : List Event) (n : Nat) :
    events.foldl (fun k event => match event with | .verify .. => k + 1 | _ => k) (n + 1) =
      events.foldl (fun k event => match event with | .verify .. => k + 1 | _ => k) n + 1 := by
  induction events generalizing n with
  | nil => rfl
  | cons e es ih => cases e <;> exact ih _

private theorem charged {limit count site key sig yes}
    (rest : Metered limit (count+1) yes) :
    Metered limit count (.verify site key sig (fun accepted =>
      if !accepted then .done (.error .verify) else yes)) := by
  intro events n path
  cases path with
  | verify tail =>
    rename_i events accepted
    cases accepted with
    | false => cases tail
    | true =>
      obtain ⟨cap, cost, allTrue⟩ := rest events n tail
      refine ⟨cap, ?_, ?_⟩
      · rw [cost]
        change count + 1 + verifyEvents events = count + _
        rw [show verifyEvents (.verify site key sig true :: events) = verifyEvents events + 1 from
          shift events 0]
        omega
      · simpa [acceptedEvents] using allTrue

private theorem dispatched {limit count next} (bound : count ≤ limit)
    (tail : ∀ n, n ≤ limit → ∀ s, Metered limit n (next n s)) (pc op step) :
    Metered limit count (dispatch next limit count pc op step) := by
  cases step with
  | done result => exact resumed (tail count bound) result
  | hash d input resume =>
    intro events n path
    cases path with
    | hash width after =>
      simp only [width, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at after
      obtain ⟨cap, cost, allTrue⟩ := resumed (tail count bound) _ _ _ after
      exact ⟨cap, cost, by simpa [acceptedEvents] using allTrue⟩
  | check key sig resume =>
    simp only [dispatch]
    split
    · split
      · exact failed
      · exact resumed (tail count bound) _
    split
    · exact failed
    split
    · exact failed
    split
    · exact failed
    exact charged (resumed (tail (count+1) (by omega)) _)

private theorem loop_metered (ctx limit body fuel count) (bound : count ≤ limit) (s) :
    Metered limit count (loop ctx limit body fuel count s) := by
  induction fuel generalizing s count with
  | zero =>
    simp only [loop]
    split
    · exact stopped bound _
    · exact failed
  | succ fuel ih =>
    simp only [loop]
    split
    · exact stopped bound _
    · split
      · exact failed
      · exact dispatched bound ih _ _ _

/-- The budget is enforced by dispatch itself, not an after-the-fact filter
on an arbitrary list of replies. Equal signature bytes incur distinct steps. -/
theorem execute_success {c length opened events n}
    (run : Runs (execute c length opened) events (.ok n)) :
    n ≤ budget length ∧ n = verifyEvents events ∧ acceptedEvents events := by
  simp only [execute] at run
  split at run
  · cases run
  split at run
  · cases run
  simpa only [Nat.zero_add] using loop_metered c (budget length) _ _ 0 (Nat.zero_le _) _ _ _ run

end Zcash.Experimental.NU8.Authorization.PQ.VM
