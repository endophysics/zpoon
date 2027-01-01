module

public import Zcash.Runtime.Historical.WorkerCompletion
import all Zcash.Runtime.Historical.WorkerCompletion
import all Zcash.Runtime.Historical.WorkerCompletionSource
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Validation.Historical.Ironwood.LocalFinish
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerCompletion

open WorkerPreparation Zcash.Chain.Historical.Branch
open Zcash.Validation.Historical
open Zcash.Primitives

/-- The selected local route retains one capture invariant through every
pure or faithful primitive reply, including a consensus refusal. -/
private theorem alignedExcept {live} {act : Transport (Except ε α)} {x : Except ε α}
    {f : α → ExceptT ε Transport β} {g : α → ExceptT ε Id β}
    (first : Aligned live act x)
    (next : ∀ a, x = .ok a → Aligned live (f a).run (g a).run) :
    Aligned live ((ExceptT.mk act >>= f).run) ((ExceptT.mk x >>= g).run) := by
  intro s alive
  obtain ⟨t, started, ready⟩ := first s alive
  cases step : x with
  | error e =>
    exact ⟨t, by
      change EST.bind act.run (ExceptT.bindCont (ExceptT.bindCont f)) s = _
      simp only [EST.bind, step, started, ExceptT.bindCont]
      rfl, ready⟩
  | ok a =>
    obtain ⟨u, done, endState⟩ := next a step t ready
    exact ⟨u, by
      change EST.bind act.run (ExceptT.bindCont (ExceptT.bindCont f)) s = _
      simp only [EST.bind, step, started, ExceptT.bindCont]
      exact done, endState⟩

private theorem alignedValue {live} {x : Except ε α}
    {f : α → ExceptT ε Transport β} {g : α → ExceptT ε Id β}
    (next : ∀ a, x = .ok a → Aligned live (f a).run (g a).run) :
    Aligned live ((ExceptT.mk (pure x) >>= f).run) ((ExceptT.mk x >>= g).run) :=
  alignedExcept (Aligned.pure x) next

set_option maxHeartbeats 1500000 in
/-- Exact execution of the shared staged finisher for an already-woven
local capture. Unlike success-only alignment, a final consensus error is
a returned observation, not an impossible or unentered branch. -/
private theorem Turns.finishBoundAligned {live p calls mode job scope}
    (turns : Turns live live p calls mode job scope)
    (scriptOk : ScriptExecution.checkM (m := Id) (Blake2b256.Batch.ideal p.blake) job
      scope.commitments.projection scope.prepared calls.receipts = .ok ())
    (sprout : Option (MixedBlockValidation.SproutReady scope)) :
    Aligned live (MixedBlockValidation.finishBoundM mode calls.blake calls.history calls.note calls.sapling
      job calls.noteJob scope calls.receipts sprout)
    (MixedBlockValidation.finishBoundM (m := Id) mode (Blake2b256.Batch.ideal p.blake)
      (BranchStagedIO.historyExchange p.blake) (NoteTreeStaged.idealExchange p.sinsemilla)
      (SaplingTreeStaged.idealExchange p.pedersen) job calls.noteJob scope calls.receipts sprout) := by
  unfold MixedBlockValidation.finishBoundM MixedBlockValidation.withHistoryPlanM
  apply alignedExcept turns.header
  intro checked hHeader
  apply alignedExcept (turns.sapling.map (·.mapError MixedBlockValidation.Error.saplingTreeTransport))
  intro tree hTree
  apply alignedValue
  intro computed hComputed
  apply alignedValue
  intro notes boundNotes
  apply alignedExcept (turns.modern.map (·.mapError MixedBlockValidation.Error.saplingInputs))
  intro _ hModern
  have script : Aligned live (ScriptExecution.checkM calls.blake job scope.commitments.projection
      scope.prepared calls.receipts) (ScriptExecution.checkM (m := Id) (Blake2b256.Batch.ideal p.blake) job
      scope.commitments.projection scope.prepared calls.receipts) := by
    intro s ready
    rw [scriptOk]
    exact turns.script () s scriptOk ready
  apply alignedExcept (script.map (·.mapError MixedBlockValidation.Error.scriptExecution))
  intro _ hScript
  apply alignedExcept (turns.legacy.map (·.mapError MixedBlockValidation.Error.saplingV4Inputs))
  intro _ hLegacy
  apply alignedExcept (turns.joinSplit.map (·.mapError MixedBlockValidation.Error.joinSplitInputs))
  intro _ hJoinSplit
  apply alignedExcept ((turns.note notes boundNotes).map (·.mapError MixedBlockValidation.Error.noteTreeTransport))
  intro built hBuilt
  apply alignedValue
  intro modern hBuiltModern
  apply alignedValue
  intro compared hCompared
  apply alignedValue
  intro completed hCompleted
  apply alignedValue
  intro parent hParent
  have started : historyPlanFor p mode job calls.noteJob scope calls.receipts sprout = .ok parent := by
    unfold modernStage at hModern
    unfold legacyStage at hLegacy
    unfold historyPlanFor MixedBlockValidation.withHistoryPlanM
    simp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont, ExceptT.pure, pure,
      hHeader, id_map, hTree, hComputed, boundNotes, hModern, hScript, hLegacy, hJoinSplit, hBuilt,
      hBuiltModern, hCompared, hCompleted, hParent]
  have serve := turns.history sprout
  simp only [historyDemand, started, historyDemandFrom] at serve
  apply alignedExcept ((history_run job .parent HistoryStaged.maxRounds parent (by
    intro call q entered fits
    apply serve call q _ fits
    split
    · exact entered
    · exact List.mem_append_left _ entered)).map (·.mapError MixedBlockValidation.Error.historyTransport))
  intro next hNext
  have nextStarted : HistoryStaged.run (m := Id) (BranchStagedIO.historyExchange p.blake) job .parent parent = .ok next := by
    change (HistoryStaged.run (m := Id) (BranchStagedIO.historyExchange p.blake) job .parent parent).mapError
      MixedBlockValidation.Error.historyTransport = .ok next at hNext
    cases h : HistoryStaged.run (m := Id) (BranchStagedIO.historyExchange p.blake) job .parent parent with
    | error e => simp [h, Except.mapError] at hNext
    | ok a => exact congrArg Except.ok (by simpa [h, Except.mapError] using hNext)
  unfold HistoryStaged.run at nextStarted
  simp only [historyPhase_result, nextStarted] at serve
  apply alignedExcept ((history_run job .next HistoryStaged.maxRounds next (by
    intro call q entered fits
    exact serve call q (List.mem_append_right _ entered) fits)).map (·.mapError MixedBlockValidation.Error.historyTransport))
  intro installed _
  apply alignedValue
  intro installedState _
  exact Aligned.pure _

theorem Turns.finishPreauthorizedError {live p calls job scope} {providers : Providers}
    {token : Ironwood.Preauthorized providers.checkAction providers.actionMode scope}
    {error keys} (turns : Turns live live p calls providers.receiptMode job scope)
    {ready : MixedBlockValidation.SproutReady scope}
    (full : providers.actionMode = .fullLocal) (selected : providers.localSapling = some keys)
    (mode : providers.actionMode.receiptMode providers.localSapling.isSome = providers.receiptMode)
    (scriptOk : ScriptExecution.checkM (m := Id) (Blake2b256.Batch.ideal p.blake) job scope.commitments.projection
      scope.prepared calls.receipts = .ok ())
    (noRefusal : MixedBlockValidation.checkSproutRefusalFor providers.receiptMode scope calls.receipts = .ok ())
    (accepted : ∃ checked, SaplingGroth16.checkLocal keys scope = .ok checked)
    (invalid : boundModel p providers.receiptMode job calls.noteJob scope calls.receipts (some ready) = .error error) :
    Aligned live (Ironwood.finishPreauthorizedM providers.checkAction providers.actionMode providers.localSapling
      calls.blake calls.history calls.note calls.sapling job calls.noteJob scope token calls.receipts (some ready))
      (.error (.validation error)) := by
  obtain ⟨inventory, sapling⟩ := accepted
  unfold Ironwood.finishPreauthorizedM Ironwood.finishWithActionM
  have authorized {m : Ironwood.ProofMode} (tk : Ironwood.Preauthorized providers.checkAction m scope)
      (isFull : m = .fullLocal) : ∃ action, tk.action = .ok action := by
    subst m
    cases tk with
    | full inventory _ => exact ⟨some inventory,rfl⟩
    | deferred notFull => exact (notFull rfl).elim
  obtain ⟨action, actionAt⟩ := authorized token full
  have checked : Ironwood.checkSapling providers.localSapling scope = .ok (some ⟨keys,inventory⟩) := by
    simp [Ironwood.checkSapling, selected, sapling, Except.mapError, Except.map]
  have guard : Ironwood.sproutGuard providers.receiptMode scope calls.receipts (some ready) = .ok () := by
    simp [Ironwood.sproutGuard, noRefusal, Except.mapError]
  rw [checked, actionAt]
  simp only [mode, guard]
  have exercise := turns.finishBoundAligned scriptOk (some ready)
  change boundModel _ _ _ _ _ _ _ = Except.error error at invalid
  have followed := exercise.map (Ironwood.complete providers.actionMode (some ⟨keys,inventory⟩) action)
  convert followed using 1
  rw [← show boundModel p providers.receiptMode job calls.noteJob scope calls.receipts (some ready) =
    MixedBlockValidation.finishBoundM (m := Id) providers.receiptMode (Blake2b256.Batch.ideal p.blake)
      (BranchStagedIO.historyExchange p.blake) (NoteTreeStaged.idealExchange p.sinsemilla)
      (SaplingTreeStaged.idealExchange p.pedersen) job calls.noteJob scope calls.receipts (some ready) from rfl, invalid]
  rfl

end Zcash.Runtime.Historical.BranchProbe.WorkerCompletion
