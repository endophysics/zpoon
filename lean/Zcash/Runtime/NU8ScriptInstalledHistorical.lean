module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Chain.Historical.BranchExec
import all Zcash.Chain.Historical.ScriptLocalExec
import all Zcash.Chain.Historical.SproutExec
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8PedersenHistorical
import all Zcash.Runtime.NU8HistoricalStagedIO
import all Zcash.Runtime.NU8RedJubjubPublication
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.SaplingGroth16.LocalFinish
public import Zcash.Runtime.NU8RedJubjubPublication
public import Zcash.Chain.Historical.ScriptInstalled

public section

namespace Zcash.Runtime.NU8ScriptInstalled

open Zcash.Experimental.NU8 Acceptance
open Zcash.Chain.Historical Zcash.Runtime.Historical Zcash.Validation.Historical
open NU8HistoricalStagedIO (Returns transport_bind pure_returns)
open NU8RedJubjub (productionValidators)

private theorem staged_step {ε α β : Type} {x : BranchProbe.Transport (Except ε α)}
    {f : α → ExceptT ε BranchProbe.Transport β} {result : β}
    (h : Returns ((ExceptT.mk x >>= f).run) (.ok result)) : ∃ a, Returns (f a).run (.ok result) := by
  obtain ⟨step,_,tail⟩ := transport_bind (x := x) h
  cases step with
  | error e => cases pure_returns tail
  | ok a => exact ⟨a,tail⟩

private theorem bound_receipts {mode blake history note sapling j n scope rows sprout bound}
    (h : Returns (MixedBlockValidation.finishBoundM mode blake history note sapling j n scope rows sprout)
      (.ok bound)) :
    bound.val.receipts = rows := by
  unfold MixedBlockValidation.finishBoundM at h
  repeat (obtain ⟨_,h⟩ := staged_step h)
  exact (congrArg (fun a : MixedBlockValidation.BoundAccepted scope => a.val.receipts)
    (Except.ok.inj (pure_returns h))).symm

private theorem finished_receipts {blake history note sapling j n scope rows sprout result}
    (h : Returns (MixedBlockValidation.finishM blake history note sapling j n scope rows sprout) (.ok result)) :
    result.receipts = rows := by
  unfold MixedBlockValidation.finishM MixedBlockValidation.finishForM at h
  obtain ⟨bound, finished, projected⟩ := transport_bind
    (x := MixedBlockValidation.finishBoundM .native blake history note sapling j n scope rows sprout) h
  cases bound with
  | error => cases pure_returns projected
  | ok bound =>
    have same : bound.val = result := Except.ok.inj (pure_returns projected)
    exact same ▸ bound_receipts finished

private theorem local_finished_receipts {keys blake history note sapling j n scope rows sprout result}
    (h : Returns (SaplingGroth16.finishLocalM keys blake history note sapling j n scope rows sprout)
      (.ok result)) :
    result.result.receipts = rows := by
  unfold SaplingGroth16.finishLocalM at h
  split at h
  · cases pure_returns h
  split at h
  · cases pure_returns h
  · obtain ⟨bound, finished, projected⟩ := transport_bind
      (x := MixedBlockValidation.finishBoundM .localOnly blake history note sapling j n scope rows sprout) h
    cases bound with
    | error => cases pure_returns projected
    | ok bound =>
      have same := congrArg SaplingGroth16.LocalAccepted.result (Except.ok.inj (pure_returns projected))
      exact same ▸ bound_receipts finished

private theorem validated_receipts {b c x ok profile}
    (h : Returns (Branch.validateScriptsM b profile c x) (.ok ok)) :
    profile.check ok.result.receipts = true := by
  unfold Branch.validateScriptsM at h
  obtain ⟨entry,_,h⟩ := transport_bind h
  cases entry with
  | error e => cases pure_returns h
  | ok scope =>
    obtain ⟨calls,_,h⟩ := transport_bind h
    by_cases gate : profile.check calls.receipts = true
    · simp only [gate,↓reduceIte] at h
      obtain ⟨result,finish,h⟩ := transport_bind h
      obtain ⟨⟨⟩,_,h⟩ := transport_bind h
      cases result with
      | error e => cases pure_returns h
      | ok result =>
        have same := congrArg Branch.Checked.result (Except.ok.inj (pure_returns h))
        rwa [← same, finished_receipts finish]
    · simp only [gate] at h
      cases pure_returns h

private theorem validated_sprout_receipts {b c x ok profile}
    (h : Returns (Branch.validateSproutM b profile c x) (.ok ok)) :
    profile.check ok.result.receipts = true := by
  unfold Branch.validateSproutM at h
  obtain ⟨entry,_,h⟩ := transport_bind h
  cases entry with
  | error => cases pure_returns h
  | ok scope =>
    cases ready : MixedBlockValidation.prepareSprout scope with
    | error => simp only [ready] at h; cases pure_returns h
    | ok prepared =>
      simp only [ready] at h
      obtain ⟨calls,_,h⟩ := transport_bind h
      by_cases gate : profile.check calls.receipts = true
      · simp only [gate,↓reduceIte] at h
        obtain ⟨result,finish,h⟩ := transport_bind h
        obtain ⟨⟨⟩,_,h⟩ := transport_bind h
        cases result with
        | error => cases pure_returns h
        | ok result =>
          have same := congrArg Branch.Checked.result (Except.ok.inj (pure_returns h))
          unfold MixedBlockValidation.finishSproutM at finish
          split at finish
          case h_1 => cases pure_returns finish
          case h_2 => rwa [← same, finished_receipts finish]
      · simp only [gate] at h
        cases pure_returns h

private theorem validated_local_receipts {keys b c x ok profile sprout}
    (h : Returns (Branch.validateLocalM keys b profile sprout c x) (.ok ok)) :
    profile.check ok.result.receipts = true := by
  unfold Branch.validateLocalM at h
  obtain ⟨entry,_,h⟩ := transport_bind h
  cases entry with
  | error => cases pure_returns h
  | ok scope =>
    dsimp only at h
    split at h
    case' h_1 => cases pure_returns h
    obtain ⟨calls,_,h⟩ := transport_bind h
    by_cases gate : profile.check calls.receipts = true
    · simp only [gate,↓reduceIte] at h
      obtain ⟨result,finish,h⟩ := transport_bind h
      cases result with
      | error e =>
        cases e with
        | authorization => cases pure_returns h
        | validation =>
          obtain ⟨⟨⟩,_,h⟩ := transport_bind h
          cases pure_returns h
      | ok accepted =>
        obtain ⟨⟨⟩,_,h⟩ := transport_bind h
        have same := congrArg Branch.Checked.result (Except.ok.inj (pure_returns h))
        rw [← same]
        change profile.check accepted.result.receipts = true
        rwa [local_finished_receipts finish]
    · simp only [gate] at h
      cases pure_returns h

/-- The selected preactivation runtime uses the historical Script guard,
including its raw/effective transaction-format dispatch. This theorem only
extracts the actual guard; ordinary historical provider obligations remain. -/
theorem historical_attempt_checked {old bound realize sprout c x ok}
    (enabled : old.script.enabled = true)
    (ran : Returned (BranchProbe.attemptWith old bound realize sprout none c x) (.ok ok)) :
    old.script.check ok.result.receipts = true := by
  obtain ⟨b,_,validated⟩ := NU8PedersenHistorical.attemptReturned ran
  cases mode : old.localSapling with
  | none =>
    cases sprout
    · exact validated_receipts (b := realize b)
        (by simpa only [mode, enabled, Bool.false_eq_true, ↓reduceIte] using validated)
    · exact validated_sprout_receipts (b := realize b) (by simpa only [mode, ↓reduceIte] using validated)
  | some keys => exact validated_local_receipts (b := realize b) (by simpa only [mode] using validated)

/-- Actual historical edge of the mixed production selector: neither the
logging reads nor the tree wrappers supply the checked Script receipt. -/
theorem historical_publication_checked {old p traces memo book budget session c x ok}
    (enabled : old.script.enabled = true)
    (ran : Returned ((productionValidators old p traces memo book budget).historical session c x) (.ok ok)) :
    old.script.check ok.result.receipts = true := by
  cases NU8PedersenHistorical.historical_returned (old := old) (p := p) (traces := traces) (memo := memo)
      (limit := book.current.generation + budget) (check := NU8Acceptance.attempt) (actions := none) ran with
  | compatibility _ _ _ entered =>
    exact historical_attempt_checked (old := {old with localSapling := p.localSapling}) enabled entered
  | selected _ entered => exact historical_attempt_checked (old := old) enabled entered

/-- In a combined route preactivation rows have no Script truth premise
for reached events either. The historical projection and signing mode are
those of the existing historical consumer, not a V7 adapter. -/
theorem historical_publication_truth {old p traces memo book budget session c x ok}
    (profile : old.script = ScriptLocal.combined)
    (ran : Returned ((productionValidators old p traces memo book budget).historical session c x) (.ok ok)) :
    ScriptExecution.Truthful ScriptLocal.primitives ok.result.receipts := by
  have checked := historical_publication_checked (by rw [profile]; rfl) ran
  exact ScriptLocal.combined_truth (profile ▸ checked)

end Zcash.Runtime.NU8ScriptInstalled
