module

public import Zcash.Validation.Historical.CompletionProofs
import all Zcash.Validation.Historical.Exec

@[expose] public section

namespace Zcash.Validation.Historical

/-- The selected final state rules admit no successor of this exact folded
completion. This says nothing about exhaustion or about an untrusted
receipt vector: callers supply the actual source-derived completion. -/
def InvalidCompletion (prepared : Prepared) (completion : Completion) : Prop :=
  ¬ ∃ after, SourceCompletionRules prepared completion after

/-- The signature-operation limit is tested first on the actual completion.
The premise is a strict, independent bound, not an unsuccessful validator. -/
theorem acceptPrepared_sigops_refusal {prepared completion}
    (excess : Zcash.Types.maxBlockSigops < completion.sigops) :
    acceptPrepared prepared completion = .error .sigops := by
  simp [acceptPrepared, require, Nat.not_le_of_lt excess, bind, Except.bind]

private theorem noSigopsBind {a : Except RejectReason α} {next : α → Except RejectReason β}
    (prior : a ≠ .error .sigops) (later : ∀ x, next x ≠ .error .sigops) :
    (a >>= next) ≠ .error .sigops := by
  cases a with
  | error cause => simpa [bind, Except.bind] using prior
  | ok x => simpa [bind, Except.bind] using later x

private theorem noSigopsRequire {test : Bool} {cause : RejectReason} (other : cause ≠ .sigops) :
    (require test cause : Except RejectReason Unit) ≠ .error .sigops := by
  cases test <;> simp [require, other]

private theorem noSigopsGuard {test : Bool} {cause : RejectReason} {next : Unit → Except RejectReason α}
    (other : cause ≠ .sigops) (thenDo : next () ≠ .error .sigops) :
    (require test cause >>= next) ≠ .error .sigops :=
  noSigopsBind (noSigopsRequire other) (fun u => by cases u; exact thenDo)

private theorem noSigopsTrace {state : State} {tx intermediates triples traces} :
    checkTrace.go state tx intermediates triples traces ≠ .error .sigops := by
  induction triples generalizing tx intermediates traces with
  | nil => cases traces <;> simp [checkTrace.go]
  | cons triple rest ih =>
    obtain ⟨index,ordinal,joinSplit⟩ := triple
    cases traces <;> simp only [checkTrace.go]
    all_goals repeat' first | exact ih | contradiction | split | simp only [ne_eq, Except.error.injEq, reduceCtorEq, not_false_eq_true]

private theorem noSigopsSprout {prepared completion} :
    sproutCompletionChecks prepared completion ≠ .error .sigops := by
  unfold sproutCompletionChecks
  split
  · exact noSigopsRequire (by decide)
  · unfold checkTrace
    exact noSigopsTrace

private theorem noSigopsHistory {prepared completion} :
    completedHistory prepared completion ≠ .error .sigops := by
  unfold completedHistory
  split
  · split <;> first | (intro h; cases h) | (split <;> intro h <;> cases h)
  · exact noSigopsBind (noSigopsRequire (by decide)) (fun _ => by simp [pure, Except.pure])

private theorem noSigopsCoinbase {prepared} :
    completionCoinbase prepared ≠ .error .sigops := by
  unfold completionCoinbase
  split <;> intro h <;> cases h

private theorem noSigopsTurnstile {prepared sprout sapling} :
    turnstileChecks prepared sprout sapling ≠ .error .sigops := by
  unfold turnstileChecks
  split
  · apply noSigopsBind (noSigopsRequire (by decide))
    intro _
    split <;> repeat' first | exact noSigopsRequire (by decide) | (split) | (intro h; cases h)
  · intro h
    cases h

/-- `.sigops` is reserved for the arithmetic bound at the start of the actual
installer. A reported `.sigops` recovers the independent inequality. -/
theorem acceptPrepared_sigops_iff {prepared completion} :
    acceptPrepared prepared completion = .error .sigops ↔
      Zcash.Types.maxBlockSigops < completion.sigops := by
  refine ⟨?_,acceptPrepared_sigops_refusal⟩
  intro failed
  apply Classical.byContradiction
  intro no
  have within := Nat.le_of_not_gt no
  have first : (require (decide (completion.sigops ≤ Zcash.Types.maxBlockSigops)) .sigops :
      Except RejectReason Unit) ≠ .error .sigops := by simp [require, within, pure, Except.pure]
  have final : acceptPrepared prepared completion ≠ .error .sigops := by
    unfold acceptPrepared
    dsimp only
    apply noSigopsBind first
    intro _
    refine noSigopsBind noSigopsSprout (fun _ => ?_)
    refine noSigopsGuard (by decide) ?_
    refine noSigopsGuard (by decide) ?_
    refine noSigopsGuard (by decide) ?_
    refine noSigopsGuard (by decide) ?_
    refine noSigopsGuard (by decide) ?_
    refine noSigopsGuard (by decide) ?_
    refine noSigopsBind noSigopsHistory (fun _ => ?_)
    refine noSigopsBind noSigopsCoinbase (fun _ => ?_)
    refine noSigopsGuard (by decide) ?_
    refine noSigopsGuard (by decide) ?_
    refine noSigopsGuard (by decide) ?_
    refine noSigopsGuard (by decide) ?_
    refine noSigopsBind noSigopsTurnstile (fun _ => ?_)
    refine noSigopsGuard (by decide) ?_
    refine noSigopsGuard (by decide) ?_
    refine noSigopsGuard (by decide) ?_
    refine noSigopsGuard (by decide) ?_
    refine noSigopsGuard (by decide) ?_
    intro h
    cases h
  exact final failed

/-- Rejecting a folded completion is unavoidable if a source completion rule
fails. A specific cause requires additional reached-order facts. -/
theorem InvalidCompletion.refused {prepared completion} (invalid : InvalidCompletion prepared completion) :
    ∃ reason, acceptPrepared prepared completion = .error reason := by
  cases checked : acceptPrepared prepared completion with
  | error reason => exact ⟨reason, rfl⟩
  | ok child => exact (invalid ⟨child, acceptPrepared_success_completion_rules _ _ _ checked⟩).elim

end Zcash.Validation.Historical
