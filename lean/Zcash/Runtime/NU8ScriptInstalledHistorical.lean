module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Chain.Historical.ScriptLocalExec
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8PedersenHistorical
import all Zcash.Runtime.NU8HistoricalStagedIO
import all Zcash.Runtime.NU8RedJubjubPublication
import all Zcash.Validation.Historical.MixedBlockValidationExec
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

private theorem finished_receipts {blake history note sapling j n scope rows result}
    (h : Returns (MixedBlockValidation.finishM blake history note sapling j n scope rows) (.ok result)) :
    result.receipts = rows := by
  unfold MixedBlockValidation.finishM at h
  repeat (obtain ⟨_,h⟩ := staged_step h)
  exact (congrArg MixedBlockValidation.Accepted.receipts (Except.ok.inj (pure_returns h))).symm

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

/-- The selected preactivation runtime uses the historical Script guard,
including its raw/effective transaction-format dispatch. This theorem only
extracts the actual guard; ordinary historical provider obligations remain. -/
theorem historical_attempt_checked {old bound realize c x ok}
    (enabled : old.script.enabled = true)
    (ran : Returned (BranchProbe.attemptWith old bound realize (localSprout := false) c x) (.ok ok)) :
    old.script.check ok.result.receipts = true := by
  obtain ⟨b,_,validated⟩ := NU8PedersenHistorical.attemptReturned ran
  exact validated_receipts (b := realize b) (by simpa only [enabled,↓reduceIte] using validated)

/-- Actual historical edge of the mixed production selector: neither the
logging reads nor the tree wrappers supply the checked Script receipt. -/
theorem historical_publication_checked {old p traces memo book budget session c x ok}
    (enabled : old.script.enabled = true)
    (ran : Returned ((productionValidators old p traces memo book budget).historical session c x) (.ok ok)) :
    old.script.check ok.result.receipts = true := by
  obtain ⟨s,t,ran⟩ := ran
  unfold productionValidators NU8Selection.validators at ran
  dsimp only at ran
  obtain ⟨_,_,ran⟩ := NU8RedJubjub.default_tree ran
  cases hm : p.localPedersen <;> cases memo <;>
    simp only [hm,Bool.false_eq_true,Option.isSome_none,Option.isSome_some,↓reduceIte] at ran
  all_goals
    obtain ⟨action,_,_,ran⟩ := returned_bind ran
    obtain ⟨sapling,_,_,ran⟩ := returned_bind ran
    obtain ⟨out,_,entered,ran⟩ := returned_bind ran
    have same : out = .ok ok := by
      cases action <;> cases sapling
      all_goals
        repeat (obtain ⟨_,_,_,ran⟩ := returned_bind ran)
        exact (EST.Out.ok.inj ran).1
    subst out
    exact historical_attempt_checked (old := {old with sapling := old.sapling}) enabled ⟨_,_,entered⟩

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
