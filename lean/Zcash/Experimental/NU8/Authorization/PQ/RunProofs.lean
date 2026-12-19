module

public import Zcash.Experimental.NU8.Authorization.PQ.InstructionProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.PQ.VM
open Zcash.Pools.Transparent
open Script (Instruction)

private theorem fits_of_ok {s} (ok : stackFailure s = none) : Fits s := by
  unfold stackFailure at ok
  split at ok
  · contradiction
  next items =>
    split at ok
    · contradiction
    next bytes => exact ⟨Nat.le_of_not_gt items, Nat.le_of_not_gt bytes⟩

private theorem resume_ok {next count result es n}
    (ok : Runs (proceed next count result) es (.ok n)) :
    ∃ t, result = .ok t ∧ Fits t ∧ Runs (next count t) es (.ok n) := by
  cases result with
  | error => cases ok
  | ok t =>
    simp only [proceed] at ok
    split at ok
    · cases ok
    next bound => exact ⟨t, rfl, fits_of_ok bound, ok⟩

/-- The suffix begins at the exact continuation after this instruction.
    In particular an empty signature cannot consume an event and a nonempty
    signature cannot survive a false reply, even for CHECKPQSIGADD. -/
private theorem dispatch_ok {ctx limit body s i count step next events n}
    (desc : Describes ctx limit body s i count step)
    (run : Runs (dispatch next limit count i.start i.opcode step) events (.ok n)) :
    ∃ first rest m t, events = first ++ rest ∧ Allowed s i ∧ Effect ctx limit body s i count first m t ∧
      Fits t ∧ Runs (next m t) rest (.ok n) := by
  cases step with
  | done result =>
    obtain ⟨t, rfl, bound, tail⟩ := resume_ok run
    exact ⟨[], events, count, t, rfl, desc.1, desc.2, bound, tail⟩
  | hash d input k =>
    cases run with
    | hash width after =>
      rename_i y rest
      simp only [width, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at after
      obtain ⟨t, eq, bound, tail⟩ := resume_ok after
      cases eq
      exact ⟨[_], _, count, _, rfl, (desc _ width).1, (desc _ width).2, bound, tail⟩
  | check key sig k =>
    simp only [dispatch] at run
    split at run
    next empty =>
      split at run
      · cases run
      next pk =>
        obtain ⟨t, eq, bound, tail⟩ := resume_ok run
        have answer : Answer limit count i key sig false [] count :=
          .empty (by simpa using pk) (by simpa [ByteArray.isEmpty] using empty)
        obtain ⟨allowed, effect⟩ := desc _ _ _ _ answer eq
        exact ⟨[], _, count, _, rfl, allowed, effect, bound, tail⟩
    split at run
    · cases run
    next budget =>
    split at run
    · cases run
    next pk =>
    split at run
    · cases run
    next width =>
    cases run with
    | verify after =>
      rename_i rest accepted
      cases accepted with
      | false => cases after
      | true =>
        obtain ⟨t, eq, bound, tail⟩ := resume_ok after
        obtain ⟨allowed, effect⟩ := desc true _ _ _ (.signed (by omega) (by simpa using pk)
          (by simpa using width)) eq
        exact ⟨[_], _, count + 1, _, rfl, allowed, effect, bound, tail⟩

private def Ended (ctx : Context) (limit : Nat) (body : ByteArray) (s : State)
    (count : Nat) (events : List Event) (n : Nat) : Prop :=
  ∃ last, Steps ctx limit body s count events last n ∧ last.pc = body.size ∧
    last.branches = [] ∧ (∃ x, last.stack = [x] ∧ Script.VM.truth x = true) ∧ Fits last

private theorem finish_ok {ctx limit body s count events n} (bound : Fits s)
    (endOfBody : (s.pc == body.size) = true) (run : Runs (finish count s) events (.ok n)) :
    Ended ctx limit body s count events n := by
  have atEnd := beq_iff_eq.mp endOfBody
  unfold finish at run
  split at run
  · cases run
  next balanced =>
    split at run
    next x top =>
      split at run
      next truth =>
        cases run
        exact ⟨s, .stop atEnd, atEnd, by simpa using balanced, ⟨x, top, truth⟩, bound⟩
      · cases run
    · cases run

private theorem loop_ok {ctx limit body fuel count s events n} (bound : Fits s)
    (run : Runs (loop ctx limit body fuel count s) events (.ok n)) :
    Ended ctx limit body s count events n := by
  induction fuel generalizing count s events with
  | zero =>
    simp only [loop] at run
    split at run
    next atEnd => exact finish_ok bound atEnd run
    · cases run
  | succ fuel ih =>
    simp only [loop] at run
    split at run
    next atEnd => exact finish_ok bound atEnd run
    split at run
    · cases run
    next i step =>
      obtain ⟨first, rest, m, t, rfl, allowed, effect, post, tail⟩ :=
        dispatch_ok (advance_sound ctx limit body s i count) run
      obtain ⟨last, path, clean⟩ := ih post tail
      exact ⟨last, .next ((Script.step_spec ..).mp step) allowed effect post path, clean⟩

/-- A successful plan induces one completely framed execution, from the
    original arguments to a balanced one-true-item stack. -/
theorem execute_body {ctx length opened events n}
    (run : Runs (execute ctx length opened) events (.ok n)) :
    ∃ last, BodyRun ctx length opened events last n := by
  simp only [execute] at run
  split at run
  · cases run
  next size =>
    split at run
    · cases run
    next entry =>
      have start := fits_of_ok entry
      obtain ⟨last, steps, complete, balanced, clean, bounded⟩ := loop_ok start run
      exact ⟨last, Nat.le_of_not_gt size, start, steps, complete, balanced, clean, bounded⟩

end Zcash.Experimental.NU8.Authorization.PQ.VM
