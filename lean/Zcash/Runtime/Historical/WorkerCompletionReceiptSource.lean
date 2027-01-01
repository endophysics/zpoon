module

import all Zcash.Validation.Historical.JoinSplitPlan.SourceProofs
public import Zcash.Chain.Historical.BranchExec
public import Zcash.Validation.Historical.CompletionProofs
public import Zcash.Validation.Historical.SigopsProofs
public import Zcash.Validation.Historical.JoinSplitPlan.ReceiptProofs
public import Zcash.Validation.Historical.IronwoodRecoveryProofs
public import Zcash.Validation.Historical.SaplingRecoveryProofs
public import Zcash.Pools.Orchard.Recovery.KeysProofs
public import Zcash.Pools.Sapling.Recovery.KeysProofs

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Primitives.Historical
open Zcash.Pools.Orchard.Historical (actionCount)

private theorem recovered_indices_iff (index : Nat) (outputs : List RecoveredOutput) :
    consecutiveRecoveredIndices index outputs = true ↔ SourceRecoveredIndices index outputs := by
  induction outputs generalizing index with
  | nil => simp [consecutiveRecoveredIndices, SourceRecoveredIndices]
  | cons output outputs ih => simp [consecutiveRecoveredIndices, SourceRecoveredIndices, ih]

private theorem sourceShape_checked {prepared : Prepared} {job : Job} {receipt : Receipt}
    (shape : SourceReceiptShape prepared job receipt) : successfulReceiptFor prepared job receipt = true := by
  cases kind : job.kind <;>
    simp_all [successfulReceiptFor, emptyReceiptData, noTreeResult, noModernTrees,
      actionSignatureData, zeroCryptoCounts, SourceReceiptShape, SuccessfulNativeReceipt,
      SourceEmptyReceiptData, SourceNoTreeResult, SourceNoModernResult, SourceActionSignatureData,
      SourceZeroCryptoCounts, actionCount, and_assoc]
  all_goals
    cases lookup : prepared.block.transactions[job.txIndex]? with
    | none => simp_all
    | some transaction =>
      cases orchard : transaction.orchard <;> cases ironwood : transaction.ironwood <;>
        simp_all [recovered_indices_iff, SourceRecoveredIndices]

/-- The semantic fold determines the executable fold and excludes even a
failed prefix, not just a particular terminal tree refusal. -/
theorem SourceReceiptCompletion.finishFacts {prepared : Prepared} {jobs : List Job} {receipts : List Receipt}
    {sigops : Nat} {completion : Completion}
    (source : SourceReceiptCompletion prepared jobs receipts sigops completion) :
    completeReceipts prepared jobs receipts sigops = .ok completion ∧
      exactFailedPrefix prepared jobs receipts = false := by
  induction jobs generalizing receipts sigops completion with
  | nil =>
    cases receipts with
    | nil => exact ⟨congrArg Except.ok source.symm, rfl⟩
    | cons => cases source
  | cons job jobs ih =>
    cases receipts with
    | nil => cases source
    | cons row rest =>
      obtain ⟨shape, tail, tailSource, result⟩ := source
      obtain ⟨folded, notFailed⟩ := ih tailSource
      have rowOk := sourceShape_checked shape
      have rowPositive := shape.1.2.1
      refine ⟨?_, ?_⟩
      · cases kind : job.kind <;> simp only [kind] at result
        all_goals first
          | obtain ⟨root, frontier, rootEq, bytesEq, rfl⟩ := result
            simp [completeReceipts, rowOk, kind, rootEq, bytesEq, folded, Except.map]
          | obtain ⟨history, historyEq, rfl⟩ := result
            simp [completeReceipts, rowOk, kind, historyEq, folded, Except.map]
          | subst completion
            simp [completeReceipts, rowOk, kind, folded, Except.map]
      · cases rest <;> simp [exactFailedPrefix, failedReceiptFor, rowPositive, rowOk, notFailed]

end Zcash.Validation.Historical

namespace Zcash.Runtime.Historical.BranchProbe.WorkerCompletion

open Zcash.Chain.Historical.Branch (Interpreters)
open Zcash.Validation.Historical Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Upgrades.Historical

/-- Ordered resolved contexts cover all original transactions, with no
spending context for coinbase and exact input cardinality otherwise. -/
structure SigopsAlignment (scope : MixedBlockValidation.Prepared) : Prop where
  contexts : scope.prepared.scriptContexts.length = scope.commitments.projection.view.transactions.length
  aligned : ∀ i tx coins, scope.commitments.projection.view.transactions[i]? = some tx →
    scope.prepared.scriptContexts[i]? = some coins → coins.length = if i = 0 then 0 else tx.inputs.length

/-- Legacy counts are interpreted against the original ordered source plan. -/
structure SigopsSource (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) : Prop
    extends SigopsAlignment scope where
  replies : Sigops.Replies
    ⟨(scope.commitments.projection.view.transactions.zip scope.prepared.scriptContexts).mapIdx
      (fun i (tx, previous) => Sigops.transaction scope.commitments.projection.view.cursor.bytes i tx previous)⟩ receipts

theorem SigopsAlignment.build {scope} (source : SigopsAlignment scope) :
    Sigops.fromOriginal scope.commitments.projection scope.prepared = some
      ⟨(scope.commitments.projection.view.transactions.zip scope.prepared.scriptContexts).mapIdx
        (fun i (tx, previous) => Sigops.transaction scope.commitments.projection.view.cursor.bytes i tx previous)⟩ := by
  let txs := scope.commitments.projection.view.transactions
  let ctx := scope.prepared.scriptContexts
  let rows := (txs.zip ctx).mapIdx fun i (tx, previous) =>
    Sigops.transaction scope.commitments.projection.view.cursor.bytes i tx previous
  have aligned : (rows.all fun row => decide (row.previous.length = if row.index = 0 then 0 else row.inputs.length)) = true := by
    apply List.all_eq_true.mpr
    intro row mem
    obtain ⟨i, hit⟩ := List.getElem?_of_mem mem
    simp only [rows, List.getElem?_mapIdx] at hit
    cases pair : (txs.zip ctx)[i]? with
    | none => simp [pair] at hit
    | some pair' =>
      obtain ⟨tx, coins⟩ := pair'
      obtain ⟨atTx, atCoin⟩ := List.getElem?_zip_eq_some.mp pair
      have amount := source.aligned i tx coins atTx atCoin
      simp only [pair, Option.map_some, Option.some.injEq] at hit
      subst row
      simp [Sigops.transaction, amount]
  change Sigops.build _ txs ctx = some ⟨rows⟩
  simpa [Sigops.build, show ctx.length = txs.length from source.contexts, rows] using congrArg
    (fun b => if b then some (⟨rows⟩ : Sigops.Plan) else none) aligned

theorem SigopsSource.checked {scope receipts} (source : SigopsSource scope receipts) :
    Sigops.agrees scope.commitments.projection scope.prepared receipts = true := by
  simp [Sigops.agrees, source.toSigopsAlignment.build, (Sigops.checkReplies_iff _ _).mpr source.replies]

/-- The locally assembled schedule derives the legacy and additional counts
from one original inventory, rather than assuming a native count relation. -/
inductive SigopsEvidence (scope : MixedBlockValidation.Prepared) (rows : List Receipt) : Prop where
  | native : SigopsSource scope rows → SigopsEvidence scope rows
  | owned {plan : Sigops.Plan} :
      Sigops.fromOriginal scope.commitments.projection scope.prepared = some plan →
      Sigops.Replies plan rows → SigopsEvidence scope rows

theorem SigopsEvidence.checked {scope rows} (facts : SigopsEvidence scope rows) :
    Sigops.agrees scope.commitments.projection scope.prepared rows = true := by
  cases facts with
  | native source => exact source.checked
  | @owned plan inventory source => simp [Sigops.agrees, inventory, (Sigops.checkReplies_iff plan rows).mpr source]

/-- Exact, exclusive JoinSplit call association for the inventory fixed by the
original wire. Only the source grammar and row meanings are supplied. -/
structure JoinSplitSource (m : Interpreters) (scope : MixedBlockValidation.Prepared)
    (receipts : List Receipt) : Prop where
  original : ∃ cursor, MixedBlockProjection.Source m.sha m.blake cursor scope.commitments.projection
  replies : ∀ inventory, JoinSplitPlan.plan Sha256.hash m.blake scope.prepared
    scope.commitments.projection = .ok inventory →
      JoinSplitPlan.Matches inventory.calls (receipts.filter JoinSplitPlan.receiptSelected)

theorem JoinSplitSource.checked {m scope receipts} (source : JoinSplitSource m scope receipts) :
    ∃ inventory, JoinSplitPlan.check Sha256.hash m.blake scope.prepared
      scope.commitments.projection receipts = .ok inventory := by
  obtain ⟨_, original⟩ := source.original
  -- A JoinSplit call uses concrete SHA independently of the block's SHA interpretation.
  open JoinSplitPlan in
  have wire := SproutSource.mixed_wire original
  have members (view : Zcash.Transaction.Supported.View) (mem : view ∈ scope.commitments.projection.view.transactions) :
      Zcash.Transaction.Supported.ViewWireSpec view.cursor view view.next := by
    obtain ⟨index, atIndex⟩ := List.getElem?_of_mem mem
    exact (wire.transaction_at atIndex).1
  obtain ⟨targets, built⟩ := targets_progress scope.commitments.projection.view.transactions 0 members
  have all (target : Target) (mem : target ∈ targets) :
      ∃ row, derive Sha256.hash m.blake scope.prepared target = .ok row := by
    obtain ⟨_, _, _, _, auth⟩ := (targetsFrom_members built target).mp mem
    obtain ⟨message, computed⟩ := signing_progress Sha256.hash m.blake scope.prepared.era target auth
    refine ⟨⟨makeAuthorization scope.prepared target (target.authorization.materialize target.view.bytes) message,
      exactProofs m.blake scope.prepared target⟩, ?_⟩
    simp [derive, computed, Except.map]
  obtain ⟨inventory, ok, _⟩ := collect_ok targets all
  have plan : JoinSplitPlan.plan Sha256.hash m.blake scope.prepared scope.commitments.projection = .ok inventory := by
    rw [plan_eq_collect]
    simp [JoinSplitPlan.targets, built, ok, Except.bind]
  exact ⟨inventory, JoinSplitPlan.check_iff.mpr ⟨plan, source.replies inventory plan⟩⟩

namespace Ironwood

open Zcash.Pools.Orchard

/-- Exact ordered notes with source primitive replies; no successful recovery
checker is needed to bind a receipt's serialized trace to the note. -/
inductive Rows (p : Recovery.Primitives) (raw : ByteArray) (digest : Zcash.Types.Hash32) (branch : Nat) :
    Nat → List WireV5.Action.View → List Recovery.Trace → List RecoveredOutput → Prop where
  | nil : Rows p raw digest branch i [] [] []
  | cons : IronwoodRecovery.Entry p raw digest branch i action trace output note →
      (Recovery.plan (action.materialize raw)).ExactTrace p note trace.calls →
      Rows p raw digest branch (i + 1) actions traces outputs →
      Rows p raw digest branch i (action :: actions) (trace :: traces) (output :: outputs)

private theorem trace_replay {p : Recovery.Primitives} {program : Recovery.Plan α} {a calls}
    (source : program.ExactTrace p a calls) : program.replay calls = .ok a := by
  induction program generalizing calls with
  | done b => cases calls <;> simp_all [Recovery.Plan.ExactTrace, Recovery.Plan.replay]
  | failed e => simp [Recovery.Plan.ExactTrace] at source
  | request op next ih =>
    cases calls with
    | nil => simp [Recovery.Plan.ExactTrace] at source
    | cons c cs =>
      obtain ⟨bound, _, tail⟩ := source
      simpa only [Recovery.Plan.replay, bound, and_self, ↓reduceIte] using ih c.output tail

private theorem Rows.checked {p raw digest branch i acts traces outputs}
    (rows : Rows p raw digest branch i acts traces outputs) :
    IronwoodRecovery.checkRows raw digest branch i acts traces outputs = .ok () := by
  induction rows with
  | nil => rfl
  | cons entry trace _ ih =>
    simpa [IronwoodRecovery.checkRows, Recovery.check, entry.block, entry.epoch, entry.index, entry.original,
      trace_replay trace, entry.sdk, entry.projected] using ih

structure Source (p : Recovery.Primitives) (scope : MixedBlockValidation.Prepared)
    (receipts : List Receipt) (outputs : List RecoveredOutput) : Prop where
  exclusive : ∀ r ∈ receipts, r.job.kind ≠ .ironwoodCoinbaseRecovery → r.ironwoodRecovery = []
  selected : match IronwoodRecovery.selected scope.commitments.projection with
    | none => IronwoodRecovery.jobs scope.prepared = [] ∧ IronwoodRecovery.responses receipts = [] ∧ outputs = []
    | some v => ∃ r, IronwoodRecovery.responses receipts = [r] ∧
      scope.prepared.era.hasIronwood = true ∧ v.branchId.toNat = branchId scope.prepared.era ∧
      IronwoodRecovery.jobs scope.prepared = [r.job] ∧ r.job = IronwoodRecovery.expected scope.prepared ∧
      r.ok = true ∧ r.recoveredOutputs = outputs ∧
      Rows p v.bytes scope.prepared.block.rawSha256 v.branchId.toNat 0 v.ironwood.actions r.ironwoodRecovery outputs

theorem Source.checked {p scope receipts outputs} (source : Source p scope receipts outputs) :
    IronwoodRecovery.check scope.commitments.projection scope.prepared receipts outputs = .ok () := by
  have exclusive : (receipts.any fun r => r.job.kind != .ironwoodCoinbaseRecovery && !r.ironwoodRecovery.isEmpty) = false := by
    rw [List.any_eq_false]
    intro r mem
    by_cases kind : r.job.kind = .ironwoodCoinbaseRecovery
    · rw [kind]; exact Bool.noConfusion
    · simp [source.exclusive r mem kind]
  simp only [IronwoodRecovery.check, exclusive, Bool.false_eq_true, ↓reduceIte]
  have selected := source.selected
  cases picked : IronwoodRecovery.selected scope.commitments.projection with
  | none => rw [picked] at selected; simp [selected.1, selected.2.1, selected.2.2]
  | some v =>
    rw [picked] at selected
    obtain ⟨r, returned, active, branch, planned, job, ok, matched, rows⟩ := selected
    have replay := rows.checked
    rw [branch] at replay
    simp [returned, active, branch, planned, job, ok, matched, replay]

end Ironwood

namespace Sapling

open Zcash.Pools.Sapling
open ActionAuthorization (TxView)
open SaplingAuthorization (componentOf format)

inductive Rows (p : Recovery.Primitives) (v : TxView) (digest : Zcash.Types.Hash32) :
    Nat → List WireV5.Output.View → List Recovery.Trace → List RecoveredOutput → Prop where
  | nil : Rows p v digest i [] [] []
  | cons : SaplingRecovery.Entry p v digest i row trace output note →
      (Recovery.plan (row.materialize v.bytes)).ExactTrace p note trace.calls →
      Rows p v digest (i + 1) rows traces outputs →
      Rows p v digest i (row :: rows) (trace :: traces) (output :: outputs)

set_option linter.constructorNameAsVariable false in
private theorem Rows.checked {p v digest i actions traces outputs}
    (rows : Rows p v digest i actions traces outputs) :
    SaplingRecovery.checkRows v digest i actions traces outputs = .ok () := by
  induction rows with
  | nil => rfl
  | cons entry trace _ ih =>
    simpa [SaplingRecovery.checkRows, SaplingRecovery.checkRow, SaplingRecovery.RowAssociated, Recovery.check,
      entry.block, entry.branch, entry.version, entry.ordinal, entry.start, entry.original, trace.replay,
      entry.plaintext, entry.projected, bind, Except.bind] using ih

structure Source (scope : MixedBlockValidation.Prepared) (receipts : List Receipt)
    (outputs : List RecoveredOutput) : Prop where
  exclusive : ∀ r ∈ receipts, r.job.kind ≠ .coinbaseRecovery → r.saplingRecovery = []
  selected : match SaplingRecovery.selected scope.commitments.projection with
    | none => ∀ r ∈ receipts, r.saplingRecovery = []
    | some v => if (componentOf v).outputs = [] then
        SaplingRecovery.jobs scope.prepared = [] ∧ SaplingRecovery.responses receipts = [] ∧ outputs = []
      else ∃ p r, SaplingRecovery.responses receipts = [r] ∧
        scope.prepared.effective.sapling.coinbaseNotes = true ∧ scope.prepared.effective.sapling.plaintextVersion = 2 ∧
        v.branch = branchId scope.prepared.era ∧ SaplingRecovery.jobs scope.prepared = [r.job] ∧
        r.job = SaplingRecovery.expected scope.prepared ∧ r.ok = true ∧ r.recoveredOutputs = outputs ∧
        Rows p v scope.prepared.block.rawSha256 0 (componentOf v).outputs r.saplingRecovery outputs

theorem Source.checked {scope receipts outputs} (source : Source scope receipts outputs) :
    SaplingRecovery.check scope.commitments.projection scope.prepared receipts outputs = .ok () := by
  have exclusive : (receipts.any fun r => r.job.kind != .coinbaseRecovery && !r.saplingRecovery.isEmpty) = false := by
    rw [List.any_eq_false]
    intro r mem
    by_cases kind : r.job.kind = .coinbaseRecovery
    · rw [kind]; exact Bool.noConfusion
    · simp [source.exclusive r mem kind]
  simp only [SaplingRecovery.check, exclusive, Bool.false_eq_true, ↓reduceIte]
  have selected := source.selected
  cases picked : SaplingRecovery.selected scope.commitments.projection with
  | none => rw [picked] at selected; simpa [List.all_eq_true] using selected
  | some v =>
    rw [picked] at selected
    by_cases empty : (componentOf v).outputs = []
    · simp only [empty, ↓reduceIte] at selected ⊢
      simp [selected.1, selected.2.1, selected.2.2]
    · simp only [empty, ↓reduceIte] at selected ⊢
      obtain ⟨p, r, returned, notes, version, branch, planned, job, ok, matchRows, rows⟩ := selected
      simp [returned, notes, version, branch, planned, job, ok, matchRows, rows.checked]

end Sapling
end Zcash.Runtime.Historical.BranchProbe.WorkerCompletion
