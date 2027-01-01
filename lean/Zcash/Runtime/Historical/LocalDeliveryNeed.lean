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

/-- Resolved inputs are charged even when the caller supplied no receipts.
The bytes are those of the spent outputs, not the spending transaction. -/
def resolvedScripts (contexts : List (List Output)) : Nat :=
  contexts.foldl (fun n coins => coins.foldl (fun m coin => m + coin.scriptPubKey.size) n) 0

/-- Count actual authorization sites, not just bundle jobs. Script work is
metered by resolved scripts separately. -/
def authorizationSites (block : Block) : Nat × Nat :=
  block.transactions.foldl (fun (proofs, signatures) tx =>
    let joins := tx.joinSplits.length
    let spends := tx.saplingSpends.length
    let outputs := tx.saplingCommitments.length
    let modern := tx.orchard.isSome.toNat + tx.ironwood.isSome.toNat
    let actions := Zcash.Pools.Orchard.Historical.actionCount tx.orchard +
      Zcash.Pools.Orchard.Historical.actionCount tx.ironwood
    (proofs + joins + spends + outputs + modern,
      signatures + (if joins = 0 then 0 else 1) + spends +
        (if spends + outputs = 0 then 0 else 1) + actions + modern)) (0, 0)

/-- Reserve recovery work per original shielded coinbase output, not once
per bundle. The serialized Action count is an upper bound even when a
recovery route skips a disabled pool. -/
def recoverySites (block : Block) : Nat :=
  block.transactions.head?.elim 0 fun tx =>
    tx.saplingCommitments.length + Zcash.Pools.Orchard.Historical.actionCount tx.orchard +
      Zcash.Pools.Orchard.Historical.actionCount tx.ironwood

/-- Source-facing logical units. `scratch` is a peak reservation; other
coordinates are cumulative within a command. `retained` counts logical
backing (which may share physical storage). `output` is replay payload,
not the total framed transport size, which is measured at the sink.
None of these counters is a consensus gate or a physical heap/time bound. -/
structure Capacity where
  work : Nat := 0
  spentScripts : Nat := 0
  scratch : Nat := 0
  retained : Nat := 0
  diagnostics : Nat := 0
  spool : Nat := 0
  output : Nat := 0
  deriving DecidableEq

def Capacity.Covers (need available : Capacity) : Prop :=
  need.work ≤ available.work ∧ need.spentScripts ≤ available.spentScripts ∧
  need.scratch ≤ available.scratch ∧ need.retained ≤ available.retained ∧
  need.diagnostics ≤ available.diagnostics ∧ need.spool ≤ available.spool ∧ need.output ≤ available.output

instance (need available : Capacity) : Decidable (need.Covers available) := by
  unfold Capacity.Covers
  infer_instance

def Capacity.serial (first rest : Capacity) : Capacity :=
  ⟨first.work + rest.work, first.spentScripts + rest.spentScripts, max first.scratch rest.scratch,
    first.retained + rest.retained, first.diagnostics + rest.diagnostics, first.spool + rest.spool,
    first.output + rest.output⟩

def Capacity.total (costs : List Capacity) : Capacity :=
  costs.foldr Capacity.serial {}

def Capacity.spend (available first : Capacity) : Capacity :=
  ⟨available.work - first.work, available.spentScripts - first.spentScripts, available.scratch,
    available.retained - first.retained, available.diagnostics - first.diagnostics,
    available.spool - first.spool, available.output - first.output⟩

/-- Reserving a command admits its next occurrence and the residual
reservation after that occurrence. The peak workspace is available again. -/
theorem Capacity.Covers.split {first rest available : Capacity} (fits : (first.serial rest).Covers available) :
    first.Covers available ∧ rest.Covers (available.spend first) := by
  simp only [Covers,serial,spend] at fits ⊢
  obtain ⟨work,scripts,scratch,retained,diagnostics,spool,output⟩ := fits
  have peak := Nat.max_le.mp scratch
  exact ⟨⟨by omega,by omega,peak.1,by omega,by omega,by omega,by omega⟩,
    ⟨by omega,by omega,peak.2,by omega,by omega,by omega,by omega⟩⟩

def scriptFootprint (contexts : List (List Output)) : Capacity :=
  let bytes := resolvedScripts contexts
  { spentScripts := bytes, scratch := bytes, retained := bytes }

theorem Capacity.spool_short {need : Capacity} (nonempty : 0 < need.spool) :
    ¬ need.Covers {need with spool := need.spool - 1} :=
  fun paid => by have h := paid.2.2.2.2.2.1; dsimp at h; omega

def inventoryBacking (p : ParentInventory) (historyPeaks : Nat) : Nat :=
  p.utxos + p.scripts + p.anchors + p.nullifiers + p.frontiers + p.provenance + p.headerWindow + historyPeaks

def backing (state : State) : Nat :=
  inventoryBacking (parentInventory state) ((state.history.map (·.peaks.size)).getD 0)

/-- Each existing edge retains its immutable original and parent/successor
views. This counts logical backing, not copies of shared persistent nodes. -/
def pathBacking (path : Path) : Nat :=
  path.records.foldl (fun n e => n + 1 + e.source.raw.size + e.result.receipts.length + backing e.before +
      resolvedScripts e.result.prepared.scriptContexts)
    (backing path.state)

/-- Logical demand for the reached attempt, not an allocator-size claim or
a new consensus gate. Counts for primitive work, backing and retained rows
remain in separate units. Retained publication additionally measures the
actual report fragments at their reached spool cut. -/
structure Need where
  original : InputInventory
  predecessor : ParentInventory
  successor : ParentInventory
  transactions : Nat
  headerBytes : Nat
  largestTransaction : Nat
  predecessorHistoryPeaks : Nat
  successorHistoryPeaks : Nat
  resolvedCoins : Nat
  scriptBacking : Capacity
  selectedJobs : List Job
  internalRows : Nat
  proofs : Nat
  signatures : Nat
  recoveries : Nat
  sproutAppendLeaves : Nat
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
  let coins := prepared.scriptContexts.foldl (fun count coins => count + coins.length) 0
  let scripts := scriptFootprint prepared.scriptContexts
  let longest := plan.scope.commitments.projection.view.transactions.foldl (fun n tx => max n tx.span.length) 0
  let sites := authorizationSites prepared.block
  ⟨inputInventory [x], parentInventory parent, parentInventory after, prepared.block.transactions.length,
    plan.scope.commitments.projection.view.header.span.length, longest,
    (parent.history.map (·.peaks.size)).getD 0, (after.history.map (·.peaks.size)).getD 0,
    coins, scripts, prepared.jobs, plan.finishedRows.length, sites.1, sites.2, recoverySites prepared.block,
    2 * prepared.sproutCommitments,
    (preparationDemand p job x.source).traffic true,
    completionTraffic p providers.receiptMode job noteJob plan.scope plan.finishedRows plan.sprout,
    saplingRounds p noteJob plan.scope, noteRounds p providers.receiptMode noteJob plan.scope plan.finishedRows⟩

/-- Logical capacity for one full-local occurrence. PHGR/Groth16 and
per-bundle Sapling/Action sites are retained even on an empty external
schedule. The shared digest and tree schedules are counted at the canonical
in-range coordinates; identifier room itself is a separate condition. -/
def occurrenceCapacity {p providers equihash replay parent x after}
    (plan : LocalPlan p providers equihash replay parent x after) : Capacity :=
  let n := need plan 0 0
  let hashes := n.preparation.serial n.completion
  let parentBytes := inventoryBacking n.predecessor n.predecessorHistoryPeaks
  let childBytes := inventoryBacking n.successor n.successorHistoryPeaks
  { work := n.original.sourceBytes + n.headerBytes + n.transactions + n.resolvedCoins + n.selectedJobs.length +
      n.proofs + n.signatures + n.recoveries + n.sproutAppendLeaves +
      hashes.calls + hashes.bytes + n.saplingTreeRounds + n.noteTreeRounds
    spentScripts := n.scriptBacking.spentScripts
    scratch := parentBytes + childBytes + n.original.sourceBytes + n.largestTransaction +
      n.original.previousScripts + n.scriptBacking.scratch + n.internalRows + hashes.width + hashes.blakeInput
    retained := 1 + n.original.sourceBytes + n.original.suppliedRows + n.original.previousScripts +
      n.scriptBacking.retained + n.internalRows + childBytes
    diagnostics := 1 + n.internalRows + n.proofs + n.signatures + n.recoveries }

theorem occurrenceCapacity_spentScripts {p providers equihash replay parent x after}
    (plan : LocalPlan p providers equihash replay parent x after) :
    (occurrenceCapacity plan).spentScripts = resolvedScripts plan.scope.prepared.scriptContexts := rfl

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
