module

public import Zcash.Runtime.Historical.WorkerAuthorization
public import Zcash.Runtime.Historical.WorkerScriptReplay
import all Zcash.Runtime.Historical.WorkerScriptReplay
import all Zcash.Runtime.Historical.WorkerAuthorization

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerScriptDelivery

open WorkerAuthorization WorkerCompletion WorkerReplay
open Zcash.Runtime.Historical.WorkerScriptCapture Zcash.Runtime.Historical.WorkerScriptVM
open Zcash.Runtime.Historical.WorkerScriptReplay (Indexed SameScriptRows)
open Zcash.Validation.Historical Zcash.Primitives Zcash.Primitives.Historical

/-- Selected capture starts at cursor zero, and this one finisher stage
moves it to the end of the exact signed transcript. Added local-state rows
are covered only when they leave the checked Script projection unchanged. -/
theorem script_turn {hash : Blake2b256.Interpretation}
    (inventory : ReceiptInventory (VMFact sha raw projection prepared prim job profile localSha)
      projection prepared false original receipts replies hashes)
    (clean : inventory.SurvivorsClean)
    (sites : WorkerScriptReplay.ScriptSites projection original)
    (legal : WorkerScriptReplay.SuccessfulDrives (VMFact sha raw projection prepared prim job profile localSha) original)
    (cells : HistoricalCaptureCells live) (capture : ScriptTrace.Capture)
    (rowEq : capture.receipts = receipts) (replyEq : capture.replies = replies)
    (sameRows : SameScriptRows capture.receipts scopeRows)
    (hashEq : hash = Blake2b256.Model.hash)
    (fallback : List Blake2b256.Batch.Request → Transport (List Blake2b256.Batch.Reply)) :
    PositiveAt (Indexed cells capture 0) (Indexed cells capture capture.replies.size)
      (ScriptExecution.checkM (capture.exchange fallback) job projection prepared scopeRows)
      (ScriptExecution.checkM (m := Id) (Blake2b256.Batch.ideal hash) job projection prepared scopeRows) := by
  intro result s accepted entry
  have erased := inventory.replaceOriginalScripts (fun _ => none) clean
  refine accepted ▸ WorkerScriptReplay.replay erased ?_ ?_ ?_ cells capture rowEq replyEq
    sameRows hashEq fallback entry
  · intro r mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rfl
  · intro r mem
    obtain ⟨old, listed, rfl⟩ := List.mem_map.mp mem
    exact sites old listed
  · intro r mem
    obtain ⟨old, listed, rfl⟩ := List.mem_map.mp mem
    exact legal old listed

/-- The finisher's local-profile gate is about freshly captured events, not
prior transcripts that the capture replaced. -/
theorem profile_checked
    (inventory : ReceiptInventory (VMFact sha raw projection prepared prim job profile localSha)
      projection prepared failed original receipts replies hashes)
    (clean : inventory.SurvivorsClean)
    (source : WorkerScriptReplay.ProfileAgreement profile prim) : profile.check receipts = true := by
  refine WorkerScriptReplay.profileChecked (inventory.replaceOriginalScripts (fun _ => none) clean) ?_ source
  intro r mem
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  rfl

/-- The inspection bind consumes the same cells after the independent
finite-stage finisher, including when its authorizer locally wove tree rows. -/
theorem inspect_turn {p fallback capture rounds noteJob rows}
    (cells : HistoricalCaptureCells live) (result : MixedBlockValidation.Accepted) (s : WorkerReplay.World)
    (entry : Indexed cells capture capture.replies.size s) :
    WorkerPreparation.TransportAt ((callsFor p fallback capture rounds noteJob rows).inspect (.ok result)) () s live :=
  WorkerScriptReplay.inspectAccepted cells entry

/-- Actual captured Script occurrences, not successful execution of the
whole finisher. The physical flag and position refer to this capture;
only its selected Script projection may survive local state weaving. -/
inductive Captured (hash : Blake2b256.Interpretation) (profile : ScriptLocal.Profile)
    (scope : MixedBlockValidation.Prepared) (job : Nat) (rows : List Receipt) :
    (List Blake2b256.Batch.Request → Transport (List Blake2b256.Batch.Reply)) →
      (Except MixedBlockValidation.Error MixedBlockValidation.Accepted → Transport Unit) →
      (WorkerReplay.World → Prop) → (WorkerReplay.World → Prop) → (WorkerReplay.World → Prop) → Prop
  | replay {sha raw prim localSha original captured replies hashes live} {next : WorkerReplay.World → Prop}
      (inventory : ReceiptInventory
        (VMFact sha raw scope.commitments.projection scope.prepared prim job profile localSha)
        scope.commitments.projection scope.prepared false original captured replies hashes)
      (clean : inventory.SurvivorsClean)
      (sites : WorkerScriptReplay.ScriptSites scope.commitments.projection original)
      (legal : WorkerScriptReplay.SuccessfulDrives
        (VMFact sha raw scope.commitments.projection scope.prepared prim job profile localSha) original)
      (meaning : WorkerScriptReplay.ProfileAgreement profile prim)
      (cells : HistoricalCaptureCells live) (capture : ScriptTrace.Capture)
      (rowEq : capture.receipts = captured) (replyEq : capture.replies = replies)
      (same : SameScriptRows capture.receipts rows) (exactHash : hash = Blake2b256.Model.hash)
      (fallback : List Blake2b256.Batch.Request → Transport (List Blake2b256.Batch.Reply))
      (p : Providers) (rounds : IO.Ref (Array Lean.Json)) (noteJob : Nat)
      (retire : ∀ t, live t → next t) :
      Captured hash profile scope job rows (capture.exchange fallback)
        (callsFor p fallback capture rounds noteJob rows).inspect
        (Indexed cells capture 0) (Indexed cells capture capture.replies.size) next
  | locallyProduced {live} {next : WorkerReplay.World → Prop}
      (checked : profile.check rows = true)
      (cells : HistoricalCaptureCells live) (capture : ScriptTrace.Capture)
      (vacant : capture.replies = #[]) (exactHash : hash = Blake2b256.Model.hash)
      (fallback : List Blake2b256.Batch.Request → Transport (List Blake2b256.Batch.Reply))
      (p : Providers) (rounds : IO.Ref (Array Lean.Json)) (noteJob : Nat)
      (retire : ∀ t, live t → next t) :
      Captured hash profile scope job rows (localScriptBlake (capture.exchange fallback))
        (callsFor p fallback capture rounds noteJob capture.receipts).inspect
        (Indexed cells capture 0) (Indexed cells capture 0) next

/-- Provider-disabled capture has only the vacant cursor and inspection
leaves. The synthesized rows use the pure signing lane even if the
residual `fallback` cannot answer any Script request. -/
theorem Captured.ofLocalState {p : Providers} {scope job rows live next fallback rounds noteJob}
    (selected : p.state.verdicts = true) (checked : p.script.check rows = true)
    (cells : HistoricalCaptureCells live) (capture : ScriptTrace.Capture)
    (empty : capture.replies = #[]) (retire : ∀ t, live t → next t) :
    let calls := completedCalls p.state (callsFor p fallback capture rounds noteJob capture.receipts) rows
    Captured Blake2b256.hash p.script scope job rows calls.blake calls.inspect
      (Indexed cells capture 0) (Indexed cells capture 0) next := by
  have enabled : p.state.enabled = true := by simp [LocalState.Mode.enabled, selected]
  have source := Captured.locallyProduced (scope := scope) (job := job)
    checked cells capture empty ConcreteBlake.hash_model fallback p rounds noteJob retire
  cases trees : p.state.trees <;>
    simpa only [completedCalls, enabled, stateExchanges, selected, trees, Bool.false_eq_true, ↓reduceIte,
      callsFor_blake] using source

theorem Captured.turn {hash profile scope job rows send inspect before after next}
    (captured : Captured hash profile scope job rows send inspect before after next) :
    profile.check rows = true ∧
      PositiveAt before after (ScriptExecution.checkM send job scope.commitments.projection scope.prepared rows)
        (ScriptExecution.checkM (m := Id) (Blake2b256.Batch.ideal hash) job scope.commitments.projection
          scope.prepared rows) ∧
      ∀ result t, after t → WorkerPreparation.TransportAt (inspect (.ok result)) () t next := by
  cases captured with
  | replay inventory clean sites legal meaning cells capture rowEq replyEq same exactHash fallback p rounds noteJob retire =>
    refine ⟨?_, script_turn inventory clean sites legal cells capture rowEq replyEq same exactHash fallback, ?_⟩
    · rw [← same.profileCheck, rowEq]
      exact profile_checked inventory clean meaning
    · intro result t entry
      obtain ⟨u,ran,alive⟩ := inspect_turn (p := p) (fallback := fallback) (rounds := rounds)
        (noteJob := noteJob) (rows := rows) cells result t entry
      exact ⟨u,ran,retire u alive⟩
  | locallyProduced checked cells capture vacant exactHash fallback p rounds noteJob retire =>
    refine ⟨checked, ?_, ?_⟩
    · intro result s accepted entry
      exact ⟨s, accepted ▸ WorkerScriptReplay.localReplay exactHash (capture.exchange fallback) job
        scope.commitments.projection scope.prepared rows s, entry⟩
    · intro result s entry
      have exhausted : Indexed cells capture capture.replies.size s := by simpa only [vacant, Array.size_empty] using entry
      obtain ⟨t, ran, alive⟩ := inspect_turn (p := p) (fallback := fallback) (rounds := rounds)
        (noteJob := noteJob) (rows := capture.receipts) cells result s exhausted
      exact ⟨t,ran,retire t alive⟩

end Zcash.Runtime.Historical.BranchProbe.WorkerScriptDelivery
