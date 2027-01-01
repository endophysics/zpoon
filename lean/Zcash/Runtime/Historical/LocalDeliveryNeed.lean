module

public import Zcash.Runtime.Historical.LocalDelivery
import all Zcash.Runtime.Historical.WorkerPreparation
import all Zcash.Runtime.Historical.WorkerCompletion
import all Zcash.Validation.Historical.MixedBlockValidationExec

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerAttempt.LocalDelivery

open WorkerPreparation WorkerResources WorkerCompletion
open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open Zcash.Primitives Zcash.Primitives.Historical

/-- The selected preparation uses the exact primitive demand generator with
the issued coordinate, but no backend handle or provider frame. -/
def preparationDemand (p : Interpreters) (job : Nat) (input : Input) :
    PrepSchedule (Except MixedBlockCommitments.Staged.Error MixedBlockCommitments.Result) :=
  MixedBlockCommitments.Staged.decodeExactM (shaTurn p) (blakeTurn p) job ⟨input.raw,0,input.raw.size⟩

theorem preparationDemand_actual (p : Interpreters) (b : Backend Transport) (input : Input) :
    preparationDemand p b.job input = demand p b input := rfl

/-- The measured local digest schedule is the one for the original source.
The generated count carries no requirement to serialize native frames. -/
theorem preparationDemand_source {p providers equihash replay} {c : Controller} {x after}
    (plan : LocalPlan p providers equihash replay c.active.state x after) (b : Backend Transport)
    (room : b.job < HistoryStaged.jobBound) :
    ∃ commitments, (preparationDemand p b.job x.source).value = .ok commitments ∧
      MixedBlockCommitments.Source p.sha p.blake ⟨x.source.raw,0,x.source.raw.size⟩ commitments := by
  have source := MixedBlockValidation.prepare_success_source _ _ _ _ _ _ plan.prepared
  obtain ⟨_,commitments,_,_,value,original,_⟩ :=
    scheduled_from_accepted p b (c := c) (x := x.source) source room
  exact ⟨commitments,value,original⟩

private def historyTraffic (rs : List HistoryRequest) : Traffic :=
  rs.foldr (fun (_, req) rest =>
    (⟨1, req.input.size, 1, 0, req.input.size⟩ : Traffic).serial rest) {}

/-- The staged completion digest lanes, with the same control-dependent
primitive requests. Local Sapling uses its own in-process proof/signature
checks, so the two residual Sapling digest schedules are empty in that mode. -/
@[no_expose]
def completionTraffic (p : Interpreters) (mode : MixedBlockValidation.ReceiptMode) (job noteJob : Nat)
    (scope : MixedBlockValidation.Prepared) (rows : List Receipt) (sprout : Option (MixedBlockValidation.SproutReady scope)) :
    Traffic :=
  let blake := blakeTurn p
  let header := MixedBlockValidation.checkHeaderM blake job scope
  let modern := modernStage mode blake job scope rows
  let scripts := ScriptExecution.checkM blake job scope.commitments.projection scope.prepared rows
  let legacy := legacyStage mode blake job scope rows
  let joinSplit := JoinSplitPlan.checkM (fun rs => pure (MixedBlockValidation.joinSplitSha rs))
    blake job scope.prepared scope.commitments.projection rows
  (header.traffic true).serial ((modern.traffic true).serial ((scripts.traffic true).serial
    ((legacy.traffic true).serial ((joinSplit.traffic true).serial
      (historyTraffic (historyDemand p mode job noteJob scope rows sprout))))))

private def countTurn (value : α) : StateM Nat α := fun n => (value, n + 1)

/-- The counted operations follow the actual tree programs, including
root/frontier reconstruction around append, not just the new leaves. -/
@[no_expose]
def saplingRounds (p : Interpreters) (noteJob : Nat) (scope : MixedBlockValidation.Prepared) : Nat :=
  (SaplingTreeStaged.run (fun req => countTurn (SaplingTreeStaged.idealExchange p.pedersen req))
    (MixedBlockValidation.saplingContext noteJob scope)
    (SaplingTreeValidation.plan scope.prepared scope.commitments.projection) 0).2

@[no_expose]
def noteRounds (p : Interpreters) (mode : MixedBlockValidation.ReceiptMode) (noteJob : Nat)
    (scope : MixedBlockValidation.Prepared) (rows : List Receipt) : Nat :=
  match notePlan mode scope rows with
  | .error _ => 0 -- The tree scheduler is not entered if there is no plan.
  | .ok notes => (NoteTreeStaged.run (fun req => countTurn (NoteTreeStaged.idealExchange p.sinsemilla req))
      (MixedBlockValidation.noteContext noteJob scope) (NoteTreeValidation.plan notes.inputs notes.native) 0).2

/-- Logical demand for the reached attempt, not an allocator-size claim or
a new consensus gate. Counts for primitive work, backing and retained rows
remain in separate units. Retained publication additionally measures the
actual report fragments at their reached spool cut. -/
structure Need where
  original : InputInventory
  predecessor : ParentInventory
  successor : ParentInventory
  transactions : Nat
  largestTransaction : Nat
  predecessorHistoryPeaks : Nat
  successorHistoryPeaks : Nat
  resolvedCoins : Nat
  resolvedScripts : Nat
  selectedJobs : List Job
  internalRows : Nat
  preparation : Traffic
  completion : Traffic
  saplingTreeRounds : Nat
  noteTreeRounds : Nat

/-- Derive the inventory from the selected original occurrence and its
actual parent, including resolved scripts even when the external receipt
vector is empty. This is a specification, not a prepass in the worker. -/
def need {p providers equihash replay parent x after}
    (plan : LocalPlan p providers equihash replay parent x after) (job noteJob : Nat) : Need :=
  let prepared := plan.scope.prepared
  let resolved := prepared.scriptContexts.foldl (fun (count, bytes) coins =>
    (count + coins.length, coins.foldl (fun n coin => n + coin.scriptPubKey.size) bytes)) (0, 0)
  let longest := plan.scope.commitments.projection.view.transactions.foldl (fun n tx => max n tx.span.length) 0
  ⟨inputInventory [x], parentInventory parent, parentInventory after, prepared.block.transactions.length,
    longest, (parent.history.map (·.peaks.size)).getD 0, (after.history.map (·.peaks.size)).getD 0,
    resolved.1, resolved.2, prepared.jobs, plan.finishedRows.length,
    (preparationDemand p job x.source).traffic true,
    completionTraffic p providers.receiptMode job noteJob plan.scope plan.finishedRows plan.sprout,
    saplingRounds p noteJob plan.scope, noteRounds p providers.receiptMode noteJob plan.scope plan.finishedRows⟩

private theorem localTraffic_wire (turns : List PrepTurn) : (PrepTurn.total true turns).wire = 0 := by
  induction turns with
  | nil => rfl
  | cons step tail ih =>
    cases step <;> simp [PrepTurn.total, PrepTurn.traffic, Traffic.serial, ih]

private theorem historyTraffic_wire (reqs : List HistoryRequest) : (historyTraffic reqs).wire = 0 := by
  induction reqs with
  | nil => rfl
  | cons head tail ih =>
    cases head
    change max 0 (historyTraffic tail).wire = 0
    rw [ih, Nat.max_self]

/-- An empty wire is not empty work, and neither local digest demand is
charged a native serializer's frame budget. -/
theorem need_local_wire {p providers equihash replay parent x after}
    (plan : LocalPlan p providers equihash replay parent x after) (job noteJob : Nat) :
    (need plan job noteJob).preparation.wire = 0 ∧ (need plan job noteJob).completion.wire = 0 := by
  refine ⟨localTraffic_wire _, ?_⟩
  simp only [need, completionTraffic, Traffic.serial, ScheduleOf.traffic, localTraffic_wire, historyTraffic_wire, Nat.max_self]

end Zcash.Runtime.Historical.BranchProbe.WorkerAttempt.LocalDelivery
