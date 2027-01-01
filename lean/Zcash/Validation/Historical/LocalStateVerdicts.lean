module

public import Zcash.Validation.Historical.LocalStateTrees
public import Zcash.Validation.Historical.LocalHeaderProofs
public import Zcash.Validation.Historical.LocalScriptProofs
public import Zcash.Validation.Historical.LocalCommitmentProofs
public import Zcash.Validation.Historical.LocalOrchardRecoveryProofs
public import Zcash.Validation.Historical.SigopsProofs
import all Zcash.Validation.Historical.MixedBlockValidationProofs

@[expose] public section

namespace Zcash.Validation.Historical.LocalState

open Zcash.Primitives.Historical
open Zcash.Primitives.Blake2b256 (hash)
open Zcash.Pools.Orchard
open MixedBlockValidation (Accepted PreparedSource SproutReady)

attribute [local simp] bind pure Functor.map Except.bind Except.pure Except.map

/-- The legacy Sapling selector reads the original wire occurrence. After
selection the source obligation is the exact recovery relation on every
output interval, not success of the outer producer. -/
def SaplingInput (scope : MixedBlockValidation.Prepared) (job : Job) : Prop :=
  ∃ selected : {source : LocalSaplingRecovery.Occurrence //
      LocalSaplingRecovery.SelectedSource scope.commitments.projection scope.prepared job source},
    LocalSaplingRecovery.select scope.commitments.projection scope.prepared job = .ok selected ∧
    ∀ out ∈ selected.val.transaction.outputs, LocalSaplingRecovery.InTransaction selected.val out ∧
      ∃ note calls, (Zcash.Pools.Sapling.Recovery.Local.program selected.val.version
        (out.input selected.val.transaction.original.cursor.bytes)).ExactTrace
          Zcash.Pools.Sapling.Recovery.localPrimitives note calls

private theorem saplingRows_complete {source : LocalSaplingRecovery.Occurrence} {outputs}
    (domain : ∀ out ∈ outputs, LocalSaplingRecovery.InTransaction source out ∧
      ∃ note calls, (Zcash.Pools.Sapling.Recovery.Local.program source.version
        (out.input source.transaction.original.cursor.bytes)).ExactTrace
          Zcash.Pools.Sapling.Recovery.localPrimitives note calls) (start : Nat) :
    ∃ rows, LocalSaplingRecovery.runRows source start outputs = .ok rows := by
  induction outputs generalizing start with
  | nil => exact ⟨[], rfl⟩
  | cons out outputs ih =>
    obtain ⟨within, note, calls, trace⟩ := domain out (List.mem_cons_self ..)
    have recovered : Zcash.Pools.Sapling.Recovery.Local.recover source.version
        (out.input source.transaction.original.cursor.bytes) = .ok (note, calls) :=
      Zcash.Pools.Sapling.Recovery.Local.execute_trace.mpr ⟨calls, trace, rfl⟩
    obtain ⟨rows, made⟩ := ih (fun o mem => domain o (List.mem_cons_of_mem _ mem)) (start + 1)
    exact ⟨⟨start, out, note, calls⟩ :: rows, by simp [LocalSaplingRecovery.runRows, within, recovered, made]⟩

private theorem sapling_complete {scope job} (source : SaplingInput scope job) :
    ∃ w, LocalSaplingRecovery.produce scope.commitments.projection scope.prepared job = .ok w := by
  obtain ⟨selected, bound, domain⟩ := source
  obtain ⟨rows, made⟩ := saplingRows_complete domain 0
  exact ⟨⟨job, selected.val, rows⟩, by simp [LocalSaplingRecovery.produce, bound, made]⟩

/-- Ironwood's existing independent V3 relation. Its original Action list
is distinct from the earlier Orchard V2 recovery schedule. -/
def IronwoodInput (scope : MixedBlockValidation.Prepared) (job : Job) : Prop :=
  ∃ view, IronwoodRecovery.selected scope.commitments.projection = some view ∧
    LocalIronwoodRecovery.Bound scope job view ∧
    ∀ action ∈ view.ironwood.actions, LocalIronwoodRecovery.InCoinbase view action ∧
      ∃ note, Recovery.Related Recovery.LocalExec.primitives (action.materialize view.bytes) note

private theorem ironwoodRows_complete {view : Zcash.Transaction.V6.View} {actions}
    (domain : ∀ action ∈ actions, LocalIronwoodRecovery.InCoinbase view action ∧
      ∃ note, Recovery.Related Recovery.LocalExec.primitives (action.materialize view.bytes) note)
    (start : Nat) : ∃ rows, LocalIronwoodRecovery.runRows view start actions = .ok rows := by
  induction actions generalizing start with
  | nil => exact ⟨[], rfl⟩
  | cons action actions ih =>
    obtain ⟨within, note, valid⟩ := domain action (List.mem_cons_self ..)
    obtain ⟨calls, recovered⟩ := (Recovery.LocalExec.recover_iff Recovery.LocalExec.outsideProfile
      (action.materialize view.bytes) note).mpr valid
    obtain ⟨rows, made⟩ := ih (fun a mem => domain a (List.mem_cons_of_mem _ mem)) (start + 1)
    exact ⟨⟨start, action, note, calls⟩ :: rows, by simp [LocalIronwoodRecovery.runRows, within, recovered, made]⟩

private theorem ironwood_complete {scope job} (source : IronwoodInput scope job) :
    ∃ w, LocalIronwoodRecovery.produce scope job = .ok w := by
  obtain ⟨view, selected, bound, domain⟩ := source
  obtain ⟨rows, made⟩ := ironwoodRows_complete domain 0
  exact ⟨⟨job, view, rows⟩, by simp [LocalIronwoodRecovery.produce, selected, bound, made]⟩

/-- Independent facts for just the locally selected work. External work is
not a prerequisite for production; its success is handled at materialization. -/
structure Plan.InputSource (p : Plan) : Prop where
  canonical : CanonicalPlan p.scope.prepared
  trees : p.mode.trees = true → LocalTrees.InputSource p.scope
  slot : ∀ job ∈ p.jobs, match p.mode.owner job.kind with
    | .native | .tree => True
    | .saplingRecovery => SaplingInput p.scope job
    | .ironwoodRecovery => IronwoodInput p.scope job
    | .orchardRecovery => LocalOrchardRecovery.InputSource p.scope job
    | .header => LocalHeader.InputSource p.scope job
    | .scripts => LocalScript.InputSource p.scope job
    | .commitment => LocalCommitment.InputSource p.scope job

private theorem tree_slot {p : Plan} {tree : LocalTrees.Result p.scope}
    (canonical : CanonicalPlan p.scope.prepared) (made : LocalTrees.produce p.scope = .ok tree)
    {job} (listed : job ∈ p.jobs) (owned : LocalTrees.owns job.kind = true) :
    ∃ row, tree.receipt job = some row := by
  have found : job ∈ p.jobs.filter (LocalTrees.owns ∘ Job.kind) := List.mem_filter.mpr ⟨listed, owned⟩
  rw [p.filterState LocalTrees.owns rfl rfl rfl rfl rfl] at found
  have source : LocalTrees.HistorySource p.scope.prepared tree.roots tree.history :=
    LocalTrees.buildHistory_sound (LocalTrees.produce_steps made).history
  exact LocalTrees.history_receipt_complete source canonical (List.mem_filter.mp found).1 owned

/-- Assemble the exact execution packet from source conditions on the
original selected slots, before any residual reply has been received. -/
theorem Plan.produce_complete {p : Plan} (source : p.InputSource) : ∃ out, p.produce = .ok out := by
  obtain ⟨trees, tree⟩ : ∃ trees : Option (LocalTrees.Result p.scope),
      if p.mode.trees then ∃ value, LocalTrees.produce p.scope = .ok value ∧ trees = some value
      else trees = none := by
    cases selected : p.mode.trees with
    | false => exact ⟨none, rfl⟩
    | true =>
      obtain ⟨tree, made⟩ := LocalTrees.produce_complete (source.trees selected)
      exact ⟨some tree, by simpa only [selected, ↓reduceIte] using ⟨tree, made, rfl⟩⟩
  refine Plan.produce_of_slots tree fun job listed => ?_
  have domain := source.slot job listed
  cases owned : p.mode.owner job.kind <;> rw [owned] at domain
  · exact ⟨⟨job, none⟩, rfl, by rw [owned]⟩
  · obtain ⟨selected, kind⟩ := (Mode.treeOwner p.mode job.kind).mp owned
    obtain ⟨value, made, found⟩ := by simpa only [selected, ↓reduceIte] using tree
    obtain ⟨row, receipt⟩ := tree_slot source.canonical made listed kind
    exact ⟨⟨job, some (.tree row)⟩, rfl, by rw [owned]; exact ⟨value, row, found, receipt, rfl⟩⟩
  all_goals
    first
    | obtain ⟨w, made⟩ := sapling_complete domain
      exact ⟨⟨job, some (.sapling w)⟩, rfl, by rw [owned]; exact ⟨w, made, rfl⟩⟩
    | obtain ⟨w, made⟩ := ironwood_complete domain
      exact ⟨⟨job, some (.ironwood w)⟩, rfl, by rw [owned]; exact ⟨w, made, rfl⟩⟩
    | obtain ⟨w, made⟩ := LocalOrchardRecovery.produce_complete domain
      exact ⟨⟨job, some (.orchard w)⟩, rfl, by rw [owned]; exact ⟨w, made, rfl⟩⟩
    | obtain ⟨w, made⟩ := LocalHeader.produce_complete domain
      exact ⟨⟨job, some (.header w)⟩, rfl, by rw [owned]; exact ⟨w, made, rfl⟩⟩
    | obtain ⟨w, made⟩ := LocalScript.produce_complete domain
      exact ⟨⟨job, some (.scripts w)⟩, rfl, by rw [owned]; exact ⟨w, made, rfl⟩⟩
    | obtain ⟨w, made⟩ := LocalCommitment.produce_complete domain
      exact ⟨⟨job, some (.commitment w)⟩, rfl, by rw [owned]; exact ⟨w, made, rfl⟩⟩

private theorem ironwood_rows_shape {view start actions rows}
    (source : LocalIronwoodRecovery.Rows view start actions rows) :
    SourceRecoveredIndices start (rows.map fun row => row.note.project row.index) ∧
      ∀ o ∈ (rows.map fun row => row.note.project row.index),
        o.recipient.size = 43 ∧ 0 ≤ o.value ∧ o.value < 2 ^ 64 ∧ o.plaintextVersion < 256 := by
  induction source with
  | nil => exact ⟨by trivial, by simp⟩
  | @cons i act actions note calls rows _ _ valid _ ih =>
    have shape := Recovery.related_encoding valid i
    refine ⟨⟨rfl, ih.1⟩, ?_⟩
    intro output mem
    simp only [List.map_cons, List.mem_cons] at mem
    rcases mem with rfl | later
    · refine ⟨shape.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
      · rw [shape.2.2.2.2.2.2.2.2.2.1]
        exact Int.natCast_nonneg _
      · rw [shape.2.2.2.2.2.2.2.2.2.1]
        exact Int.ofNat_lt.mpr shape.2.2.2.2.1
      · rw [shape.2.2.2.2.2.2.2.2.2.2]; decide
    · exact ih.2 output later

private theorem ironwood_head {sha blake i plans txs v}
    (source : MixedBlockProjection.TransactionSource sha blake i plans txs)
    (head : (plans.map MixedBlockProjection.PlannedTransaction.view).head? = some (.v6 v)) :
    ∃ tx, txs.head? = some tx ∧ tx.ironwood = V6Projection.sourceComponentBundle v.ironwood := by
  cases source with
  | nil => simp at head
  | @preV5 _ view domain _ _ _ _ _ _ _ =>
    cases view <;> first | contradiction | simp [MixedBlockProjection.PlannedTransaction.view] at head
  | v5 => simp [MixedBlockProjection.PlannedTransaction.view] at head
  | @v6 _ view _ tx _ _ record _ =>
    have same : view = v := by simpa [MixedBlockProjection.PlannedTransaction.view] using head
    subst view
    exact ⟨tx, rfl, record.ironwood⟩

private theorem ironwood_receipt_shape {sha blake before cursor receivedAt scope job w}
    (original : PreparedSource sha blake before cursor receivedAt scope)
    (source : LocalIronwoodRecovery.Source scope job w) : SourceReceiptShape scope.prepared job w.receipt := by
  obtain ⟨head, active⟩ := IronwoodRecovery.selected_some.mp source.selected
  obtain ⟨plan, txs, frame, framed, txSource, assembled⟩ := original.commitments.projection
  have framedBlock : Zcash.Block.Supported.ViewWireSpec cursor scope.commitments.projection.view
      {cursor with position := cursor.limit} := by rw [assembled]; exact frame
  have occurrence : scope.commitments.projection.view.transactions[0]? = some (.v6 w.view) := by
    simpa only [show ∀ xs : List Zcash.Transaction.Supported.View, xs[0]? = xs.head? from
      fun xs => by cases xs <;> rfl] using head
  obtain ⟨wire, _, _, _⟩ := framedBlock.v6_transaction_at occurrence
  obtain ⟨_, _, _, _, tail⟩ := wire.ironwood_source
  have present : ∃ t, w.view.ironwood.tail = some t := by
    cases found : w.view.ironwood.tail with
    | none => cases actions : w.view.ironwood.actions <;> simp_all
    | some t => exact ⟨t, rfl⟩
  have headPlan : (plan.transactions.map MixedBlockProjection.PlannedTransaction.view).head? = some (.v6 w.view) := by
    rw [framed]
    rw [assembled] at head
    exact head
  obtain ⟨tx, dto, pool⟩ := ironwood_head txSource headPlan
  have atTx : scope.prepared.block.transactions[job.txIndex]? = some tx := by
    have zero : job.txIndex = 0 := by rw [source.association.1]; rfl
    rw [zero, original.binding.2.1, assembled]
    change txs[0]? = some tx
    cases txs <;> exact dto
  obtain ⟨t, ht⟩ := present
  have count : Historical.actionCount tx.ironwood = w.view.ironwood.actions.length := by
    simp [pool, V6Projection.sourceComponentBundle, ht, Historical.actionCount]
  have kind : job.kind = .ironwoodCoinbaseRecovery := congrArg Job.kind source.association.1
  have len : w.receipt.recoveredOutputs.length = Historical.actionCount tx.ironwood := by
    rw [count]
    simpa [LocalIronwoodRecovery.Witness.receipt, LocalIronwoodRecovery.Witness.recoveredOutputs] using source.ordered.length
  obtain ⟨indices, values⟩ := ironwood_rows_shape source.ordered
  refine ⟨⟨source.receipt_job, rfl, rfl⟩, ?_⟩
  simp only [kind, LocalIronwoodRecovery.Witness.receipt, SourceNoModernResult, SourceZeroCryptoCounts,
    and_self, true_and]
  exact ⟨tx, atTx, len, indices, values⟩

/-- Every local row is an independently justified successful input to the
existing completion fold, not an external observation. -/
theorem Slot.Source.receipt_shape {p : Plan} {trees job slot result sha blake before cursor receivedAt}
    (prepared : PreparedSource sha blake before cursor receivedAt p.scope)
    (origin : Slot.Source p trees job slot) (owned : slot.localResult = some result) :
    SourceReceiptShape p.scope.prepared job result.receipt := by
  rcases origin with ⟨_, source⟩
  cases selected : p.mode.owner job.kind <;> rw [selected] at source
  · cases source.symm.trans owned
  · obtain ⟨value, row, _, found, same⟩ := source
    cases Option.some.inj (same.symm.trans owned)
    exact successful_receipt_shape _ _ _ (value.receipt_shape found).2.1
  · obtain ⟨w, made, same⟩ := source
    cases Option.some.inj (same.symm.trans owned)
    exact successful_receipt_shape _ _ _ (LocalSaplingRecovery.produce_sound made).receipt_shape
  · obtain ⟨w, made, same⟩ := source
    cases Option.some.inj (same.symm.trans owned)
    exact ironwood_receipt_shape prepared (LocalIronwoodRecovery.produce_sound made)
  · obtain ⟨w, made, same⟩ := source
    cases Option.some.inj (same.symm.trans owned)
    exact successful_receipt_shape _ _ _ (LocalOrchardRecovery.produce_sound made).receipt_shape
  · obtain ⟨w, made, same⟩ := source
    cases Option.some.inj (same.symm.trans owned)
    exact successful_receipt_shape _ _ _ (LocalHeader.produce_sound made).receipt_shape
  · obtain ⟨w, made, same⟩ := source
    cases Option.some.inj (same.symm.trans owned)
    exact successful_receipt_shape _ _ _ (LocalScript.produce_sound made).receipt_shape
  · obtain ⟨w, made, same⟩ := source
    cases Option.some.inj (same.symm.trans owned)
    exact successful_receipt_shape _ _ _ (LocalCommitment.produce_sound made).receipt_shape

/-- Shape completeness for the actual assembled vector, using exact shapes
only for residual observations; none of their meanings are synthesized. -/
theorem Plan.materialize_source_shapes {p : Plan} {out : Produced p} {residual packet sha blake before cursor receivedAt}
    (prepared : PreparedSource sha blake before cursor receivedAt p.scope)
    (produced : p.produce = .ok out) (woven : p.materialize out residual = .ok packet)
    (shapes : ExactNativeReceiptShapes p.scope.prepared p.residualJobs residual) :
    Aligned out.slots residual packet.receipts ∧ ExactNativeReceiptShapes p.scope.prepared p.jobs packet.receipts :=
  Plan.materialize_shapes produced woven shapes (Slot.Source.receipt_shape prepared)

/-- Before the installer runs, the source-domain local premises and exact
residual shapes already give a packet and its exact successful receipt fold.
No native meaning is required for a covered operation. -/
theorem Plan.complete_from_source {p : Plan} {residual sha blake before cursor receivedAt}
    (prepared : PreparedSource sha blake before cursor receivedAt p.scope)
    (source : p.InputSource)
    (shapes : ExactNativeReceiptShapes p.scope.prepared p.residualJobs residual) :
    ∃ out packet completed, p.produce = .ok out ∧ p.materialize out residual = .ok packet ∧
      Aligned out.slots residual packet.receipts ∧
      completeReceipts p.scope.prepared p.jobs packet.receipts 0 = .ok completed ∧
      SourceReceiptCompletion p.scope.prepared p.jobs packet.receipts 0 completed := by
  obtain ⟨out, produced⟩ := Plan.produce_complete source
  obtain ⟨packet, woven⟩ := Plan.materialize_complete produced shapes
  obtain ⟨aligned, all⟩ := Plan.materialize_source_shapes prepared produced woven shapes
  obtain ⟨completed, folded⟩ := p.complete_of_shapes all
  exact ⟨out, packet, completed, produced, woven, aligned, folded,
    completeReceipts_success_source_completion _ _ _ _ _ folded⟩

theorem Installed.headerAt {p packet result} (done : Installed p packet result)
    {i : Nat} {job : Job} (atJob : p.jobs[i]? = some job) (selected : p.mode.owner job.kind = .header) :
    ∃ w, LocalHeader.Source p.scope job w ∧ result.receipts[i]? = some w.receipt := by
  obtain ⟨slot, atSlot, _, source⟩ := done.produced.slots.at atJob
  rw [selected] at source
  obtain ⟨w, made, owned⟩ := source
  exact ⟨w, LocalHeader.produce_sound made, done.aligned.localAt atSlot owned⟩

theorem Installed.scriptsAt {p packet result} (done : Installed p packet result)
    {i : Nat} {job : Job} (atJob : p.jobs[i]? = some job) (selected : p.mode.owner job.kind = .scripts) :
    ∃ w, LocalScript.Source p.scope job w ∧ result.receipts[i]? = some w.receipt := by
  obtain ⟨slot, atSlot, _, source⟩ := done.produced.slots.at atJob
  rw [selected] at source
  obtain ⟨w, made, owned⟩ := source
  exact ⟨w, LocalScript.produce_sound made, done.aligned.localAt atSlot owned⟩

theorem Installed.commitmentAt {p packet result} (done : Installed p packet result)
    {i : Nat} {job : Job} (atJob : p.jobs[i]? = some job) (selected : p.mode.owner job.kind = .commitment) :
    ∃ w, LocalCommitment.Source p.scope job w ∧ result.receipts[i]? = some w.receipt := by
  obtain ⟨slot, atSlot, _, source⟩ := done.produced.slots.at atJob
  rw [selected] at source
  obtain ⟨w, made, owned⟩ := source
  exact ⟨w, LocalCommitment.produce_sound made, done.aligned.localAt atSlot owned⟩

private theorem fold_local_commitment {prepared jobs rows initial completed combined}
    (fold : SourceReceiptCompletion prepared jobs rows initial completed)
    (value : ∀ row ∈ rows, row.job.kind = .historyAuthCommitment → row.blockCommitment = some combined)
    (found : ∃ row ∈ rows, row.job.kind = .historyAuthCommitment) :
    completed.blockCommitment = some combined := by
  induction jobs generalizing rows initial completed with
  | nil =>
    cases rows with
    | nil => simp at found
    | cons => exact fold.elim
  | cons job jobs ih =>
    cases rows with
    | nil => exact fold.elim
    | cons row rows =>
      obtain ⟨shape, tail, later, update⟩ := fold
      have echoed := shape.1.1
      by_cases kind : job.kind = .historyAuthCommitment
      · simp only [kind] at update
        rw [update]
        exact value row (List.mem_cons_self ..) (congrArg Job.kind echoed |>.trans kind)
      · have kept : completed.blockCommitment = tail.blockCommitment := by
          cases k : job.kind <;> simp only [k] at update kind
          all_goals first
          | exact False.elim (kind True.intro)
          | rw [update]
          | obtain ⟨_, _, _, _, eq⟩ := update; rw [eq]
          | obtain ⟨_, _, eq⟩ := update; rw [eq]
        rw [kept]
        obtain ⟨r, mem, isCommitment⟩ := found
        have rest : r ∈ rows := (List.mem_cons.mp mem).resolve_left fun eq =>
          kind ((congrArg Job.kind echoed).symm.trans (eq ▸ isCommitment))
        exact ih later (fun row mem => value row (List.mem_cons_of_mem _ mem)) ⟨r, rest, isCommitment⟩

/-- The local proof suffices before finishing: the computed source-bound
commitment equals the original header claim and is exactly the value
selected by the compatibility fold. No comparison observation is needed. -/
theorem Plan.fold_commitment {p : Plan} {out : Produced p} {rows residual completed}
    (produced : Produced.Source p out)
    (aligned : Aligned out.slots residual rows)
    (fold : SourceReceiptCompletion p.scope.prepared p.jobs rows 0 completed)
    {i : Nat} {job : Job} (atJob : p.jobs[i]? = some job) (selected : p.mode.owner job.kind = .commitment) :
    ∃ w, LocalCommitment.Source p.scope job w ∧ rows[i]? = some w.receipt ∧
      MixedBlockValidation.checkHeader hash p.scope = .ok ⟨p.scope, some w.combined⟩ ∧
      completed.blockCommitment = some w.combined := by
  obtain ⟨slot, indexed, _, origin⟩ := produced.slots.at atJob
  rw [selected] at origin
  obtain ⟨w, made, localSlot⟩ := origin
  have source := LocalCommitment.produce_sound made
  have computed := source.checkHeader_readback
  have atRow : rows[i]? = some w.receipt := aligned.localAt indexed localSlot
  have originalKind : job.kind = .historyAuthCommitment := congrArg Job.kind source.bound.2.1
  have verdicts : p.mode.verdicts = true := by simpa [Mode.owner, originalKind] using selected
  have receivedKind : w.receipt.job.kind = .historyAuthCommitment :=
    (congrArg Job.kind source.job_eq).trans originalKind
  refine ⟨w, source, atRow, computed, fold_local_commitment fold ?_ ⟨w.receipt, List.mem_of_getElem? atRow, receivedKind⟩⟩
  intro row mem kind
  obtain ⟨j, hit⟩ := List.mem_iff_getElem?.mp mem
  have scheduled : p.jobs[j]? = some row.job := by
    rw [← receipt_jobs_eq fold.exactShapes]
    simp only [List.getElem?_map, hit, Option.map_some]
  obtain ⟨s, atSlot, _, slotSource⟩ := produced.slots.at scheduled
  rw [show p.mode.owner row.job.kind = .commitment by simp [Mode.owner, kind, verdicts]] at slotSource
  obtain ⟨w', made', owned⟩ := slotSource
  have exactRow : row = w'.receipt := Option.some.inj (hit.symm.trans (aligned.localAt atSlot owned))
  have same := Except.ok.inj (computed.symm.trans (LocalCommitment.produce_sound made').checkHeader_readback)
  have digest := congrArg MixedBlockValidation.HeaderChecked.combined same
  rw [exactRow, LocalCommitment.Witness.receipt_combined]
  exact digest.symm

/-- The returned completion commits the selected parent's pre-advance history
root, including on an epoch reset. The history append remains a separate job. -/
theorem Installed.commitmentInstalledAt {p packet result sinsemilla pedersen sprout}
    (done : Installed p packet result)
    (finished : MixedBlockValidation.finishFor p.authorization hash sinsemilla pedersen p.scope
      packet.receipts sprout = .ok result)
    {i : Nat} {job : Job} (atJob : p.jobs[i]? = some job) (selected : p.mode.owner job.kind = .commitment) :
    ∃ w, LocalCommitment.Source p.scope job w ∧ result.receipts[i]? = some w.receipt ∧
      result.checked.combined = some w.combined ∧ result.completion.blockCommitment = some w.combined := by
  obtain ⟨w, source, atRow⟩ := done.commitmentAt atJob selected
  obtain ⟨_, checked, _, _, _, _, guard, _⟩ :=
    MixedBlockValidation.finishFor_success_steps p.authorization hash p.scope packet.receipts result finished
  have same := Except.ok.inj (checked.symm.trans source.checkHeader_readback)
  have projected : result.checked.combined = some w.combined := congrArg MixedBlockValidation.HeaderChecked.combined same
  refine ⟨w, source, atRow, projected, ?_⟩
  simpa [projected] using guard

/-- The exact total in the installed completion is legacy input/output
counting plus each original Script occurrence's additional P2SH count. It
includes no count from any unrelated residual job, including proof jobs. -/
theorem Installed.sigops {p packet result blake sinsemilla pedersen sprout}
    (done : Installed p packet result)
    (finished : MixedBlockValidation.finishFor p.authorization blake sinsemilla pedersen p.scope
      packet.receipts sprout = .ok result) :
    ∃ plan, Sigops.fromOriginal p.scope.commitments.projection p.scope.prepared = some plan ∧
      Sigops.Replies plan result.receipts ∧ result.completion.sigops = plan.total := by
  obtain ⟨notes, _, _, _, _, _, _, planned, _⟩ :=
    MixedBlockValidation.finishFor_success_checks p.authorization blake p.scope packet.receipts result finished
  have count := (MixedBlockValidation.planNotesFor_success planned).2.2.2.1
  cases made : Sigops.fromOriginal p.scope.commitments.projection p.scope.prepared with
  | none => simp [Sigops.agrees, made] at count
  | some plan =>
    have replyProof : Sigops.Replies plan result.receipts := (Sigops.checkReplies_iff ..).mp (by
      simpa [Sigops.agrees, made, done.receipts_eq] using count)
    obtain ⟨fold, folded, installed⟩ := done.folded
    exact ⟨plan, rfl, replyProof, by rw [installed]; exact (Sigops.receipt_fold folded).1.trans (by simp [replyProof.sum])⟩

end Zcash.Validation.Historical.LocalState
