module

public import Zcash.Runtime.Historical.WorkerCompletionReceiptSource
public import Zcash.Pools.Sapling.Recovery.LocalCompleteness
public import Zcash.Validation.Historical.LocalStateVerdicts
import all Zcash.Validation.Historical.LocalTrees
import all Zcash.Validation.Historical.LocalStateRecovery
import all Zcash.Validation.Historical.LocalOrchardRecoveryProofs

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerCompletion.LocalSourceRecovery

open Zcash.Validation.Historical Zcash.Validation.Historical.LocalState
open Zcash.Primitives.Historical Zcash.Upgrades.Historical
open MixedBlockValidation (PreparedSource)
open SaplingAuthorization (componentOf format)
open Zcash.Pools.Sapling

/-- Ordered original ciphertext occurrences and the corresponding checked summaries.
Neither a receipt nor a serialized trace is part of this relation. -/
inductive Outputs (related : α → β → Prop) (project : β → Nat → RecoveredOutput) :
    Nat → List α → List RecoveredOutput → Prop where
  | nil : Outputs related project i [] []
  | cons : related occurrence note → Outputs related project (i + 1) rest outputs →
      Outputs related project i (occurrence :: rest) (project note i :: outputs)

private theorem Outputs.unique {related : α → β → Prop} {project : β → Nat → RecoveredOutput}
    (deterministic : ∀ {a n m}, related a n → related a m → n = m)
    {i occurrences a b} (left : Outputs related project i occurrences a)
    (right : Outputs related project i occurrences b) : a = b := by
  induction left generalizing b with
  | nil => cases right; rfl
  | cons note _ ih =>
      cases right with
      | cons other rest => rw [deterministic note other, ih rest]

private theorem Outputs.related_of_mem {related : α → β → Prop} {project : β → Nat → RecoveredOutput}
    {i occurrences summaries} (source : Outputs related project i occurrences summaries) {out : α}
    (mem : out ∈ occurrences) : ∃ note, related out note := by
  induction source with
  | nil => cases mem
  | cons related _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, related⟩
    · exact ih later

abbrev saplingView (scope : MixedBlockValidation.Prepared) :=
  scope.commitments.projection.view.transactions.head?.bind LocalSaplingRecovery.TransactionView.select

abbrev saplingVersion (scope : MixedBlockValidation.Prepared) : Zcash.Pools.Sapling.Recovery.Local.Version :=
  if scope.prepared.effective.sapling.plaintextVersion = 2 then .v2 else .v1

abbrev saplingOccurrence (scope : MixedBlockValidation.Prepared) (view : LocalSaplingRecovery.TransactionView) :
    LocalSaplingRecovery.Occurrence :=
  ⟨view, saplingVersion scope, branchId scope.prepared.era⟩

abbrev RelatedSaplingOutput (source : LocalSaplingRecovery.Occurrence)
    (out : LocalSaplingRecovery.OutputView) (note : Recovery.Note) : Prop :=
  Recovery.Local.Related Recovery.localPrimitives source.version
    (out.input source.transaction.original.cursor.bytes) note

abbrev SaplingNotes (source : LocalSaplingRecovery.Occurrence) :=
  Outputs (RelatedSaplingOutput source) Recovery.Note.project

abbrev SaplingOutputs (scope : MixedBlockValidation.Prepared) (outputs : List RecoveredOutput) : Prop :=
  match saplingView scope with
  | none => outputs = []
  | some v => Outputs (fun out => Recovery.Local.Related
      Recovery.localPrimitives (saplingVersion scope)
      (out.input v.original.cursor.bytes)) Recovery.Note.project 0 v.outputs outputs

/-- An original coinbase occurrence and independently specified plaintexts in
wire order. Neither the local selector nor any recovery trace is a premise. -/
def SaplingInputSource (scope : MixedBlockValidation.Prepared) (job : Job) : Prop :=
  ∃ (view : LocalSaplingRecovery.TransactionView) (notes : List RecoveredOutput),
    let source := saplingOccurrence scope view
    LocalSaplingRecovery.SelectedSource scope.commitments.projection scope.prepared job source ∧
    (∀ out ∈ view.outputs, LocalSaplingRecovery.InTransaction source out) ∧
    SaplingNotes source 0 view.outputs notes

private theorem saplingSelect {scope job view}
    (selected : LocalSaplingRecovery.SelectedSource scope.commitments.projection scope.prepared job
      (saplingOccurrence scope view)) :
    LocalSaplingRecovery.select scope.commitments.projection scope.prepared job =
      .ok ⟨saplingOccurrence scope view, selected⟩ := by
  have selectable : LocalSaplingRecovery.TransactionView.select view.original = some view := by
    cases view with
    | v4 => rfl
    | modern view => cases view <;> rfl
  obtain ⟨tx, projected, bound⟩ := selected.projected
  have original : scope.commitments.projection.view.transactions.head? = some view.original := selected.original
  unfold LocalSaplingRecovery.select
  split
  · rename_i v t head dto
    cases Option.some.inj (head.symm.trans original)
    cases Option.some.inj (dto.symm.trans projected)
    split
    · rename_i absent
      rw [selectable] at absent
      cases absent
    · rename_i v present
      cases Option.some.inj (present.symm.trans selectable)
      exact dite_eq_left bound
  · rename_i exclude
    exact (exclude _ _ original projected).elim

theorem SaplingInputSource.input {scope job} (source : SaplingInputSource scope job) :
    LocalState.SaplingInput scope job := by
  obtain ⟨view, _, selected, intervals, outputs⟩ := source
  refine ⟨⟨saplingOccurrence scope view, selected⟩, saplingSelect selected, ?_⟩
  intro out listed
  obtain ⟨note, related⟩ := outputs.related_of_mem listed
  obtain ⟨calls, trace⟩ := Recovery.Local.related_trace related
  exact ⟨intervals out listed, note, calls, trace⟩

/-- Realize the independently related output list, including any nonempty
prefix, at the exact original ordinal and with the specified summaries. -/
theorem SaplingNotes.runRows {source start occurrences notes} (outputs : SaplingNotes source start occurrences notes)
    (intervals : ∀ out ∈ occurrences, LocalSaplingRecovery.InTransaction source out) :
    ∃ rows, LocalSaplingRecovery.runRows source start occurrences = .ok rows ∧
      rows.map LocalSaplingRecovery.Row.project = notes := by
  induction outputs with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons out note start rest notes related _ ih =>
    obtain ⟨calls, recovered⟩ := Recovery.Local.recover_complete related
    obtain ⟨rows, made, projected⟩ := ih (fun o hit => intervals o (List.mem_cons_of_mem _ hit))
    exact ⟨⟨start, out, note, calls⟩ :: rows,
      by simp [LocalSaplingRecovery.runRows, intervals out List.mem_cons_self, recovered, made, Except.map],
      by simp [LocalSaplingRecovery.Row.project, projected]⟩

/-- A one-output original coinbase with an independently related plaintext
produces that exact note at ordinal zero, without assuming local recovery. -/
theorem produceSaplingSingle {scope job view out note}
    (selected : LocalSaplingRecovery.SelectedSource scope.commitments.projection scope.prepared job
      (saplingOccurrence scope view))
    (singleton : view.outputs = [out])
    (interval : LocalSaplingRecovery.InTransaction (saplingOccurrence scope view) out)
    (related : RelatedSaplingOutput (saplingOccurrence scope view) out note) :
    ∃ calls, LocalSaplingRecovery.produce scope.commitments.projection scope.prepared job =
      .ok ⟨job, saplingOccurrence scope view, [⟨0, out, note, calls⟩]⟩ := by
  obtain ⟨calls, recovered⟩ := Recovery.Local.recover_complete related
  refine ⟨calls, ?_⟩
  simp only [LocalSaplingRecovery.produce, saplingSelect selected, bind, Except.bind, Functor.map]
  change (LocalSaplingRecovery.runRows (saplingOccurrence scope view) 0 view.outputs).map _ = _
  rw [singleton]
  simp [LocalSaplingRecovery.runRows, interval, recovered, Except.map]

abbrev OrchardOutputs (scope : MixedBlockValidation.Prepared) (outputs : List RecoveredOutput) : Prop :=
  match LocalOrchardRecovery.selected scope.commitments.projection with
  | none => outputs = []
  | some v => Outputs (fun a => Zcash.Pools.Orchard.Recovery.V2.Related
      Zcash.Pools.Orchard.Recovery.V2.primitives (a.materialize v.bytes))
      Zcash.Pools.Orchard.Recovery.Note.project 0 v.orchard.actions outputs

abbrev IronwoodOutputs (scope : MixedBlockValidation.Prepared) (outputs : List RecoveredOutput) : Prop :=
  match IronwoodRecovery.selected scope.commitments.projection with
  | none => outputs = []
  | some v => Outputs (fun a => Zcash.Pools.Orchard.Recovery.Related
      Zcash.Pools.Orchard.Recovery.LocalExec.primitives (a.materialize v.bytes))
      Zcash.Pools.Orchard.Recovery.Note.project 0 v.ironwood.actions outputs

/-- The selected original coinbase determines all three recovery summaries.
They may be stated before local production and do not name a receipt packet. -/
structure OriginalOutputs (scope : MixedBlockValidation.Prepared)
    (sapling orchard ironwood : List RecoveredOutput) : Prop where
  sapling : SaplingOutputs scope sapling
  orchard : OrchardOutputs scope orchard
  ironwood : IronwoodOutputs scope ironwood

/-- The selected primitives and original output ordinals make the recovery
summaries functional, including V4 Sapling and Orchard's V2 plaintext rule. -/
theorem OriginalOutputs.unique {scope s₁ o₁ i₁ s₂ o₂ i₂}
    (left : OriginalOutputs scope s₁ o₁ i₁) (right : OriginalOutputs scope s₂ o₂ i₂) :
    s₁ = s₂ ∧ o₁ = o₂ ∧ i₁ = i₂ := by
  obtain ⟨s₁h, o₁h, i₁h⟩ := left
  obtain ⟨s₂h, o₂h, i₂h⟩ := right
  refine ⟨?_, ?_, ?_⟩
  · cases h : saplingView scope with
    | none =>
        simp only [SaplingOutputs, h] at s₁h s₂h
        exact s₁h.trans s₂h.symm
    | some v =>
        simp only [SaplingOutputs, h] at s₁h s₂h
        apply Outputs.unique (left := s₁h) (right := s₂h)
        intro a n m hn hm
        exact Except.ok.inj ((Zcash.Pools.Sapling.Recovery.Local.eval_iff_related ..).mpr hn |>.symm.trans
          ((Zcash.Pools.Sapling.Recovery.Local.eval_iff_related ..).mpr hm))
  · cases h : LocalOrchardRecovery.selected scope.commitments.projection with
    | none =>
        simp only [OrchardOutputs, h] at o₁h o₂h
        exact o₁h.trans o₂h.symm
    | some v =>
        simp only [OrchardOutputs, h] at o₁h o₂h
        apply Outputs.unique (left := o₁h) (right := o₂h)
        intro a n m hn hm
        obtain ⟨_, first⟩ := (Zcash.Pools.Orchard.Recovery.V2.recover_iff _ _).mpr hn
        obtain ⟨_, second⟩ := (Zcash.Pools.Orchard.Recovery.V2.recover_iff _ _).mpr hm
        exact congrArg Prod.fst (Except.ok.inj (first.symm.trans second))
  · cases h : IronwoodRecovery.selected scope.commitments.projection with
    | none =>
        simp only [IronwoodOutputs, h] at i₁h i₂h
        exact i₁h.trans i₂h.symm
    | some v =>
        simp only [IronwoodOutputs, h] at i₁h i₂h
        apply Outputs.unique (left := i₁h) (right := i₂h)
        exact Zcash.Pools.Orchard.Recovery.related_deterministic

private theorem saplingOutputs {source start occurrences rows}
    (h : LocalSaplingRecovery.SourceRows source start occurrences rows) :
    Outputs (fun out => Zcash.Pools.Sapling.Recovery.Local.Related
        Zcash.Pools.Sapling.Recovery.localPrimitives source.version
        (out.input source.transaction.original.cursor.bytes)) Zcash.Pools.Sapling.Recovery.Note.project
      start occurrences (rows.map LocalSaplingRecovery.Row.project) := by
  induction h with
  | nil => exact .nil
  | cons row _ ih =>
      simp only [List.map_cons, LocalSaplingRecovery.Row.project, row.index_eq]
      exact .cons row.related ih

private theorem orchardOutputs {v start occurrences rows}
    (h : LocalOrchardRecovery.Rows v start occurrences rows) :
    Outputs (fun a => Zcash.Pools.Orchard.Recovery.V2.Related
        Zcash.Pools.Orchard.Recovery.V2.primitives (a.materialize v.bytes))
      Zcash.Pools.Orchard.Recovery.Note.project start occurrences (rows.map fun r => r.note.project r.index) := by
  induction h with
  | nil => exact .nil
  | cons _ _ related _ ih => exact .cons related ih

private theorem ironwoodOutputs {v start occurrences rows}
    (h : LocalIronwoodRecovery.Rows v start occurrences rows) :
    Outputs (fun a => Zcash.Pools.Orchard.Recovery.Related
        Zcash.Pools.Orchard.Recovery.LocalExec.primitives (a.materialize v.bytes))
      Zcash.Pools.Orchard.Recovery.Note.project start occurrences (rows.map fun r => r.note.project r.index) := by
  induction h with
  | nil => exact .nil
  | cons _ _ related _ ih => exact .cons related ih

attribute [local irreducible] Zcash.Pools.Sapling.Recovery.Plan.ExactTrace

private theorem saplingRows (v : ActionAuthorization.TxView) (digest : Zcash.Types.Hash32)
    {start : Nat} {outs : List Zcash.Pools.Sapling.WireV5.Output.View} {rows : List LocalSaplingRecovery.Row}
    (h : LocalSaplingRecovery.SourceRows ⟨.modern v, .v2, v.branch⟩ start (outs.map .modern) rows) :
    Sapling.Rows Zcash.Pools.Sapling.Recovery.localPrimitives v digest start outs
      (rows.map (LocalSaplingRecovery.Row.trace ⟨.modern v, .v2, v.branch⟩ digest))
      (rows.map LocalSaplingRecovery.Row.project) := by
  induction outs generalizing start rows with
  | nil => cases h; exact .nil
  | cons out outs ih =>
      change LocalSaplingRecovery.SourceRows ⟨.modern v, .v2, v.branch⟩ start
        (.modern out :: outs.map .modern) rows at h
      cases h with
      | @cons _ _ row _ tail first rest =>
          have bytes : (LocalSaplingRecovery.TransactionView.modern v).original.cursor.bytes = v.bytes := by
            cases v <;> rfl
          have trace : (Zcash.Pools.Sapling.Recovery.plan (out.materialize v.bytes)).ExactTrace
              Zcash.Pools.Sapling.Recovery.localPrimitives row.note row.calls := by
            simpa only [LocalSaplingRecovery.OutputView.input, bytes,
              Zcash.Pools.Sapling.Recovery.Local.program] using first.trace
          exact .cons ⟨rfl, rfl, rfl, first.index_eq,
              by simp [LocalSaplingRecovery.Row.trace, first.output_eq, LocalSaplingRecovery.OutputView.span],
              by simp [LocalSaplingRecovery.Row.trace, first.output_eq, LocalSaplingRecovery.OutputView.span, bytes],
              by simpa only [LocalSaplingRecovery.OutputView.input, bytes,
                Zcash.Pools.Sapling.Recovery.Local.Related] using first.related,
              rfl, congrArg row.note.project first.index_eq⟩ trace (ih rest)

private theorem ironwoodRows {v start actions rows} (digest : Zcash.Types.Hash32)
    (h : LocalIronwoodRecovery.Rows v start actions rows) :
    Ironwood.Rows Zcash.Pools.Orchard.Recovery.LocalExec.primitives v.bytes digest v.branchId.toNat
      start actions (rows.map fun r => ⟨digest, v.branchId.toNat, r.index,
        r.action.span.extract v.bytes, r.calls, r.note.plaintext⟩)
      (rows.map fun r => r.note.project r.index) := by
  induction h with
  | nil => exact .nil
  | cons _ trace related _ ih => exact .cons ⟨rfl, rfl, rfl, rfl, related, rfl, rfl⟩ trace ih

private def cleanReceipt (r : Receipt) : Prop := r.saplingRecovery = [] ∧ r.ironwoodRecovery = []

private def exclusiveReceipt (r : Receipt) : Prop :=
  (r.job.kind ≠ .coinbaseRecovery → r.saplingRecovery = []) ∧
  (r.job.kind ≠ .ironwoodCoinbaseRecovery → r.ironwoodRecovery = [])

private theorem treeReceipt_clean {scope} {tree : LocalTrees.Result scope} {job row}
    (found : tree.receipt job = some row) : cleanReceipt row := by
  cases kind : job.kind <;> simp [LocalTrees.Result.receipt, kind] at found
  all_goals first
    | subst row; exact ⟨rfl, rfl⟩
    | cases h : tree.history <;> simp [h] at found
      subst row; exact ⟨rfl, rfl⟩

private theorem ownedReceipt_exclusive {p trees job slot result} (source : Slot.Source p trees job slot)
    (owned : slot.localResult = some result) : exclusiveReceipt result.receipt := by
  obtain ⟨_, source⟩ := source
  cases selected : p.mode.owner job.kind <;> rw [selected] at source
  · cases source.symm.trans owned
  · obtain ⟨_, row, _, found, same⟩ := source
    cases Option.some.inj (same.symm.trans owned)
    obtain ⟨sapling, ironwood⟩ := treeReceipt_clean found
    exact ⟨fun _ => sapling, fun _ => ironwood⟩
  · obtain ⟨w, made, same⟩ := source
    cases Option.some.inj (same.symm.trans owned)
    obtain ⟨_, _, binding⟩ := (LocalSaplingRecovery.produce_sound made).selected.projected
    have kind : job.kind = .coinbaseRecovery := congrArg Job.kind binding.1
    have jobEq := LocalSaplingRecovery.produce_receipt_job made
    exact ⟨fun wrong => False.elim (wrong (congrArg Job.kind jobEq |>.trans kind)), fun _ => rfl⟩
  · obtain ⟨w, made, same⟩ := source
    cases Option.some.inj (same.symm.trans owned)
    have bound := LocalIronwoodRecovery.produce_sound made
    have kind : job.kind = .ironwoodCoinbaseRecovery := congrArg Job.kind bound.association.1
    exact ⟨fun _ => rfl, fun wrong => False.elim (wrong (congrArg Job.kind bound.receipt_job |>.trans kind))⟩
  all_goals
    obtain ⟨_, _, same⟩ := source
    cases Option.some.inj (same.symm.trans owned)
    exact ⟨fun _ => rfl, fun _ => rfl⟩

private theorem packetExclusive {p trees jobs slots rows residual} (slotsSource : Slots p trees jobs slots)
    (aligned : Aligned slots residual rows) (clean : ∀ r ∈ residual, cleanReceipt r) :
    ∀ r ∈ rows, exclusiveReceipt r := by
  induction aligned generalizing jobs with
  | nil => simp
  | owned owned _ ih =>
      cases slotsSource with
      | cons first tail =>
          intro r mem
          rcases List.mem_cons.mp mem with rfl | later
          · exact ownedReceipt_exclusive first owned
          · exact ih tail clean r later
  | native _ _ ih =>
      cases slotsSource with
      | cons _ tail =>
          intro r mem
          rcases List.mem_cons.mp mem with rfl | later
          · obtain ⟨a, b⟩ := clean _ (List.mem_cons_self ..)
            exact ⟨fun _ => a, fun _ => b⟩
          · exact ih tail (fun r mem => clean r (List.mem_cons_of_mem _ mem)) r later

private abbrev poolJobs (p : Plan) (pool : RecoveryPool) : List Job :=
  p.scope.prepared.jobs.filter (fun j => decide (j.kind = pool.kind))

private abbrev poolReplies (rows : List Receipt) (pool : RecoveryPool) : List Receipt :=
  rows.filter (fun r => decide (r.job.kind = pool.kind))

private theorem planPoolJobs (p : Plan) (pool : RecoveryPool) :
    p.jobs.filter (fun j => decide (j.kind = pool.kind)) = poolJobs p pool :=
  p.filterState (fun kind => decide (kind = pool.kind)) (by cases pool <;> decide)
    (by cases pool <;> decide) (by cases pool <;> decide) (by cases pool <;> decide)
    (by cases pool <;> decide)

private theorem replyJobs {p rows fold} (folded : SourceReceiptCompletion p.scope.prepared p.jobs rows 0 fold)
    (pool : RecoveryPool) : (poolReplies rows pool).map Receipt.job = poolJobs p pool := by
  have association := receipt_jobs_eq folded.exactShapes
  rw [← planPoolJobs p pool, ← association, List.filter_map]
  rfl

private theorem replySingle {p rows fold job row} (folded : SourceReceiptCompletion p.scope.prepared p.jobs rows 0 fold)
    (pool : RecoveryPool) (only : poolJobs p pool = [job]) (atRow : row ∈ rows)
    (kind : row.job.kind = pool.kind) : poolReplies rows pool = [row] := by
  obtain ⟨selected, found, _⟩ := List.map_eq_singleton_iff.mp ((replyJobs folded pool).trans only)
  have keep : row ∈ poolReplies rows pool := List.mem_filter.mpr ⟨atRow, by simp [kind]⟩
  rw [found] at keep
  exact found.trans (congrArg (fun r => [r]) (List.mem_singleton.mp keep).symm)

private theorem foldFiltered {prepared jobs rows sigops fold}
    (folded : SourceReceiptCompletion prepared jobs rows sigops fold) (pool : RecoveryPool) :
    pool.outputs fold = ((poolReplies rows pool).head?.map (·.recoveredOutputs)).getD [] := by
  rw [LocalState.fold_recovery folded]
  induction jobs generalizing rows sigops fold with
  | nil => cases rows <;> first | rfl | cases folded
  | cons job jobs ih =>
      cases rows with
      | nil => cases folded
      | cons row rows =>
          obtain ⟨shape, tail, later, effect⟩ := folded
          by_cases selected : job.kind = pool.kind
          · simp [LocalState.recoveries, shape.1.1, selected]
          · simpa [LocalState.recoveries, shape.1.1, selected] using ih later

private theorem localSlot {p out job} (produced : Produced.Source p out)
    (pool : RecoveryPool) (listed : job ∈ poolJobs p pool) :
    ∃ (i : Nat) (slot : Slot),
      p.jobs[i]? = some job ∧ out.slots[i]? = some slot ∧ Slot.Source p out.trees job slot := by
  rw [← planPoolJobs p pool] at listed
  obtain ⟨i, atJob⟩ := List.getElem?_of_mem (List.mem_filter.mp listed).1
  obtain ⟨slot, atSlot, source⟩ := produced.slots.at atJob
  exact ⟨i, slot, atJob, atSlot, source⟩

private theorem originalCoinbaseJob {p : Plan} (canonical : CanonicalPlan p.scope.prepared)
    {cb : Transaction} {rest : List Transaction} (txs : p.scope.prepared.block.transactions = cb :: rest)
    (coinbase : isCoinbase cb = true) (pool : RecoveryPool)
    (enabled : match pool with
      | .sapling => (p.scope.prepared.era = .heartwood ∨ p.scope.prepared.era = .canopy ∨
          p.scope.prepared.era.hasOrchard = true) ∧ semanticHasSaplingBundle cb = true
      | .orchard => cb.orchard.isSome = true
      | .ironwood => cb.ironwood.isSome = true) :
    ∃ job, job ∈ poolJobs p pool := by
  let job := semanticBaseJob p.scope.prepared.before p.scope.prepared.block pool.kind 0 0
    [] ByteArray.empty ByteArray.empty [] none
  refine ⟨job, List.mem_filter.mpr ⟨?_, decide_eq_true rfl⟩⟩
  rw [canonical]
  unfold CanonicalNativePlan
  rw [txs]
  cases pool with
  | sapling =>
      have active : ((p.scope.prepared.era = .heartwood || p.scope.prepared.era = .canopy ||
          p.scope.prepared.era.hasOrchard) && isCoinbase cb && semanticHasSaplingBundle cb) = true := by
        simpa [coinbase, enabled.2, or_assoc] using enabled.1
      simp [job, RecoveryPool.kind, semanticTransactionJobs, active, List.mem_append]
  | orchard =>
      change cb.orchard.isSome = true at enabled
      simp [job, RecoveryPool.kind, semanticTransactionJobs, coinbase, enabled, List.mem_append]
  | ironwood =>
      change cb.ironwood.isSome = true at enabled
      simp [job, RecoveryPool.kind, semanticTransactionJobs, coinbase, enabled, List.mem_append]

private theorem headAsIndex (xs : List α) : xs[0]? = xs.head? := by cases xs <;> rfl

private theorem coinbaseRole {sha blake before cursor time scope}
    (prepared : PreparedSource sha blake before cursor time scope)
    {v : Zcash.Transaction.Supported.View} {cb : Transaction} {rest : List Transaction}
    (head : scope.commitments.projection.view.transactions.head? = some v)
    (txs : scope.commitments.projection.block.transactions = cb :: rest) :
    ∃ plan, plan.view = v ∧ MixedBlockProjection.TransactionSource sha blake 0 [plan] [cb] := by
  obtain ⟨plan, tx, view, dto, role⟩ := prepared.commitments.projection.transaction_at_role
    ((headAsIndex _).trans head)
  rw [txs] at dto
  cases Option.some.inj dto
  exact ⟨plan, view, role⟩

private theorem roleSapling {sha blake plan cb}
    (role : MixedBlockProjection.TransactionSource sha blake 0 [plan] [cb])
    {v : LocalSaplingRecovery.TransactionView} (view : plan.view = v.original) :
    cb.saplingCommitments = v.outputs.map LocalSaplingRecovery.OutputView.commitment := by
  cases role with
  | @preV5 _ tv domain _ _ _ _ _ fields _ =>
      cases v with
      | v4 w =>
          have same : tv = .v4 w := view
          subst tv
          rw [fields]
          simp only [LocalSaplingRecovery.TransactionView.outputs, List.map_map]
          rfl
      | modern w => cases w <;> cases (show tv = _ from view) <;> contradiction
  | @v5 _ tv _ _ _ _ _ _ _ _ fields _ =>
      cases v with
      | v4 w => cases view
      | modern w =>
          cases w with
          | v5 w =>
              have same : tv = w := by simpa [MixedBlockProjection.PlannedTransaction.view,
                LocalSaplingRecovery.TransactionView.original] using view
              subst tv
              rw [fields]
              simp only [LocalSaplingRecovery.TransactionView.outputs, List.map_map]
              rfl
          | v6 w => cases view
  | @v6 _ tv _ _ _ _ record _ =>
      cases v with
      | v4 w => cases view
      | modern w =>
          cases w with
          | v5 w => cases view
          | v6 w =>
              have same : tv = w := by simpa [MixedBlockProjection.PlannedTransaction.view,
                LocalSaplingRecovery.TransactionView.original] using view
              subst tv
              rw [record.saplingCommitments]
              simp only [LocalSaplingRecovery.TransactionView.outputs, List.map_map]
              rfl

private theorem roleOrchard {sha blake plan cb view}
    (role : MixedBlockProjection.TransactionSource sha blake 0 [plan] [cb]) (original : plan.view = .v5 view) :
    cb.orchard = (V5Projection.fields view).orchardBundle := by
  cases role with
  | @preV5 _ tv domain _ _ _ _ _ _ _ =>
      have same : tv = .v5 view := original
      subst tv
      contradiction
  | @v5 _ tv _ _ _ _ _ _ _ _ fields _ =>
      have same : tv = view := by simpa [MixedBlockProjection.PlannedTransaction.view] using original
      subst tv
      rw [fields]
      rfl
  | v6 => cases original

private theorem roleIronwood {sha blake plan cb view}
    (role : MixedBlockProjection.TransactionSource sha blake 0 [plan] [cb]) (original : plan.view = .v6 view) :
    cb.ironwood = V6Projection.sourceComponentBundle view.ironwood := by
  cases role with
  | @preV5 _ tv domain _ _ _ _ _ _ _ =>
      have same : tv = .v6 view := original
      subst tv
      contradiction
  | v5 => cases original
  | @v6 _ tv _ _ _ _ record _ =>
      have same : tv = view := by simpa [MixedBlockProjection.PlannedTransaction.view] using original
      subst tv
      exact record.ironwood

private theorem saplingView_head {scope v} (picked : saplingView scope = some v) :
    scope.commitments.projection.view.transactions.head? = some v.original := by
  cases h : scope.commitments.projection.view.transactions.head? with
  | none => simp [saplingView, h] at picked
  | some view =>
      have same : LocalSaplingRecovery.TransactionView.select view = some v := by
        simpa [saplingView, h] using picked
      exact congrArg some (LocalSaplingRecovery.TransactionView.select_original same)

private theorem saplingView_picked {scope v}
    (head : scope.commitments.projection.view.transactions.head? = some v.original) :
    saplingView scope = some v := by
  rw [saplingView, head]
  cases v with
  | v4 => rfl
  | modern v => cases v <;> rfl

/-- Reuse the transition's independent recovery summaries at the selected
coinbase, rather than specifying the same note plaintexts for a second time. -/
theorem SaplingInputSource.ofOutputs {scope job view notes}
    (selected : LocalSaplingRecovery.SelectedSource scope.commitments.projection scope.prepared job
      (saplingOccurrence scope view))
    (intervals : ∀ out ∈ view.outputs, LocalSaplingRecovery.InTransaction (saplingOccurrence scope view) out)
    (outputs : SaplingOutputs scope notes) : SaplingInputSource scope job := by
  refine ⟨view, notes, selected, intervals, ?_⟩
  simpa only [SaplingOutputs, saplingView_picked selected.original] using outputs

private theorem coinbase_isCoinbase {cb : Transaction} (shape : SourceCoinbaseShape cb) :
    isCoinbase cb = true := by
  obtain ⟨input, inputs, hash, index, _, _⟩ := shape
  simp [isCoinbase, inputs, Zcash.Types.OutPoint.isNull, hash, index, Zcash.Types.Hash32.zero]

private theorem sapling_empty {sha blake before cursor time p}
    (prepared : PreparedSource sha blake before cursor time p.scope)
    (absent : poolJobs p .sapling = []) {v} (selected : saplingView p.scope = some v) :
    v.outputs = [] := by
  obtain ⟨cb, rest, txs, shape, _, bundles, _⟩ := prepared.admission.coinbase
  obtain ⟨plan, view, role⟩ := coinbaseRole prepared (saplingView_head selected) txs
  have commits := roleSapling role view
  by_contra nonempty
  have hasOutputs : cb.saplingCommitments ≠ [] := by
    simpa [commits] using nonempty
  have phase : p.scope.prepared.era = .heartwood ∨ p.scope.prepared.era = .canopy ∨
      p.scope.prepared.era.hasOrchard = true := by
    rcases bundles.2.2.1 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact False.elim (hasOutputs h)
  have present : semanticHasSaplingBundle cb = true := by
    simp [semanticHasSaplingBundle, hasOutputs]
  obtain ⟨job, listed⟩ := originalCoinbaseJob prepared.binding.2.2.2
    ((congrArg Block.transactions prepared.binding.2.1).trans txs) (coinbase_isCoinbase shape)
    .sapling ⟨phase, present⟩
  rw [absent] at listed
  cases listed

private theorem orchard_job {sha blake before cursor time p}
    (prepared : PreparedSource sha blake before cursor time p.scope) {v}
    (selected : LocalOrchardRecovery.selected p.scope.commitments.projection = some v) :
    ∃ job, job ∈ poolJobs p .orchard := by
  obtain ⟨atHead, _, present⟩ := LocalOrchardRecovery.selected_head selected
  obtain ⟨cb, rest, txs, shape, _, _⟩ := prepared.admission.coinbase
  obtain ⟨plan, view, role⟩ := coinbaseRole prepared ((headAsIndex _).symm.trans atHead) txs
  have orchard := roleOrchard role view
  have enabled : cb.orchard.isSome = true := by
    cases tail : v.orchard.tail with
    | none => simp [tail] at present
    | some x => simp [orchard, V5Projection.Body.orchardBundle, V5Projection.fields, tail]
  exact originalCoinbaseJob prepared.binding.2.2.2
    ((congrArg Block.transactions prepared.binding.2.1).trans txs) (coinbase_isCoinbase shape) .orchard enabled

private theorem ironwood_job {sha blake before cursor time p}
    (prepared : PreparedSource sha blake before cursor time p.scope) {v}
    (selected : IronwoodRecovery.selected p.scope.commitments.projection = some v) :
    ∃ job, job ∈ poolJobs p .ironwood := by
  obtain ⟨head, active⟩ := IronwoodRecovery.selected_some.mp selected
  obtain ⟨cb, rest, txs, shape, _, _⟩ := prepared.admission.coinbase
  obtain ⟨plan, view, role⟩ := coinbaseRole prepared head txs
  have ironwood := roleIronwood role view
  obtain ⟨_, _, frame, _, _, assembled⟩ := prepared.commitments.projection
  have framed : Zcash.Block.Supported.ViewWireSpec cursor p.scope.commitments.projection.view
      { cursor with position := cursor.limit } := by rw [assembled]; exact frame
  obtain ⟨wire, _, _, _⟩ := framed.v6_transaction_at ((headAsIndex _).trans head)
  obtain ⟨_, _, _, _, present⟩ := wire.ironwood_source
  have enabled : cb.ironwood.isSome = true := by
    cases tail : v.ironwood.tail with
    | none => cases actions : v.ironwood.actions <;> simp_all
    | some x => simp [ironwood, V6Projection.sourceComponentBundle, tail]
  exact originalCoinbaseJob prepared.binding.2.2.2
    ((congrArg Block.transactions prepared.binding.2.1).trans txs) (coinbase_isCoinbase shape) .ironwood enabled

private theorem saplingResponse_filter (rows : List Receipt) :
    poolReplies rows .sapling = SaplingRecovery.responses rows := by
  apply congrArg (fun predicate => rows.filter predicate)
  funext r
  cases r.job.kind <;> rfl

private theorem ironwoodResponse_filter (rows : List Receipt) :
    poolReplies rows .ironwood = IronwoodRecovery.responses rows := by
  apply congrArg (fun predicate => rows.filter predicate)
  funext r
  cases r.job.kind <;> rfl

private theorem saplingJobs_filter (p : Plan) :
    poolJobs p .sapling = SaplingRecovery.jobs p.scope.prepared := by
  apply congrArg (fun predicate => p.scope.prepared.jobs.filter predicate)
  funext j
  cases j.kind <;> rfl

private theorem ironwoodJobs_filter (p : Plan) :
    poolJobs p .ironwood = IronwoodRecovery.jobs p.scope.prepared := by
  apply congrArg (fun predicate => p.scope.prepared.jobs.filter predicate)
  funext j
  cases j.kind <;> rfl

private theorem saplingSourceFromRow {scope rows job w}
    (source : LocalSaplingRecovery.SourceProduced scope.commitments.projection scope.prepared job w)
    (exclusive : ∀ r ∈ rows, r.job.kind ≠ .coinbaseRecovery → r.saplingRecovery = [])
    (returned : SaplingRecovery.responses rows = [w.receipt]) :
    Sapling.Source scope rows w.outputs := by
  obtain ⟨cb, _, binding⟩ := source.selected.projected
  obtain ⟨expected, scheduled, _, _, _, _, _, notes, version, branch, allowed, _, _, _, _, _,
    commitments, nonempty⟩ := binding
  have expectedReceipt : w.receipt.job = SaplingRecovery.expected scope.prepared := source.job_eq.trans expected
  have planned : SaplingRecovery.jobs scope.prepared = [w.receipt.job] :=
    scheduled.trans (congrArg (fun j => [j]) source.job_eq.symm)
  have digest := congrArg Job.rawSha256 expectedReceipt
  change w.job.rawSha256 = scope.prepared.block.rawSha256 at digest
  refine ⟨exclusive, ?_⟩
  cases w with
  | mk pj occurrence generated =>
    cases occurrence with
    | mk transaction sv sb =>
      cases transaction with
      | v4 v =>
          have old : SaplingRecovery.selected scope.commitments.projection = none := by
            simp [SaplingRecovery.selected, source.selected.original, LocalSaplingRecovery.TransactionView.original]
          rw [old]
          intro r mem
          by_cases kind : r.job.kind = .coinbaseRecovery
          · have kept : r ∈ SaplingRecovery.responses rows := List.mem_filter.mpr ⟨mem, by rw [kind]; rfl⟩
            rw [returned] at kept
            cases List.mem_singleton.mp kept
            rfl
          · exact exclusive r mem kind
      | modern v =>
          have supported : (LocalSaplingRecovery.TransactionView.modern v).original = v.supported := by
            cases v <;> rfl
          have selected := SaplingRecovery.selected_iff.mpr (supported ▸ source.selected.original)
          obtain ⟨branchEq, versionEq⟩ : v.branch = sb ∧ sv = .v2 := allowed
          subst sb sv
          have nonempty : (componentOf v).outputs ≠ [] := by
            intro empty
            apply nonempty
            simpa [LocalSaplingRecovery.TransactionView.outputs, empty] using commitments.symm
          simp only [selected, nonempty, ↓reduceIte]
          refine ⟨Zcash.Pools.Sapling.Recovery.localPrimitives, _, returned, notes, version, branch,
            planned, expectedReceipt, rfl, rfl, ?_⟩
          change pj.rawSha256 = scope.prepared.block.rawSha256 at digest
          simpa only [LocalSaplingRecovery.Produced.receipt, LocalSaplingRecovery.Produced.outputs, digest]
            using saplingRows v scope.prepared.block.rawSha256 source.rows

private theorem originalSaplingFromRow {scope job w}
    (source : LocalSaplingRecovery.SourceProduced scope.commitments.projection scope.prepared job w) :
    SaplingOutputs scope w.outputs := by
  obtain ⟨_, _, binding⟩ := source.selected.projected
  have version := binding.2.2.2.2.2.2.2.2.1
  have sameVersion : saplingVersion scope = w.source.version := by
    cases h : w.source.version <;> simp [saplingVersion, version, h, Zcash.Pools.Sapling.Recovery.Local.Version.tag]
  unfold SaplingOutputs
  rw [saplingView_picked source.selected.original, sameVersion]
  exact saplingOutputs source.rows

private theorem saplingPacket {sha blake before cursor time p out residual rows fold}
    (prepared : PreparedSource sha blake before cursor time p.scope)
    (recovery : p.mode.recovery = true) (produced : Produced.Source p out)
    (aligned : Aligned out.slots residual rows)
    (folded : SourceReceiptCompletion p.scope.prepared p.jobs rows 0 fold)
    (exclusive : ∀ r ∈ rows, r.job.kind ≠ .coinbaseRecovery → r.saplingRecovery = []) :
    Sapling.Source p.scope rows fold.recovered ∧ SaplingOutputs p.scope fold.recovered := by
  cases jobs : poolJobs p .sapling with
  | nil =>
      have replies := List.map_eq_nil_iff.mp ((replyJobs folded .sapling).trans jobs)
      have outputs : fold.recovered = [] := by
        simpa [RecoveryPool.outputs, replies] using foldFiltered folded .sapling
      refine ⟨⟨exclusive, ?_⟩, ?_⟩
      · cases selected : SaplingRecovery.selected p.scope.commitments.projection with
        | none =>
            intro r mem
            apply exclusive r mem
            intro kind
            have kept : r ∈ poolReplies rows .sapling := List.mem_filter.mpr ⟨mem, by simp [RecoveryPool.kind, kind]⟩
            rw [replies] at kept
            cases kept
        | some v =>
            have head := SaplingRecovery.selected_iff.mp selected
            have raw := saplingView_picked (v := .modern v) (by cases v <;> exact head)
            have empty := List.map_eq_nil_iff.mp (sapling_empty prepared jobs raw)
            simp only [empty, ↓reduceIte]
            exact ⟨(saplingJobs_filter p).symm.trans jobs,
              (saplingResponse_filter rows).symm.trans replies, outputs⟩
      · unfold SaplingOutputs
        cases selected : saplingView p.scope with
        | none => exact outputs
        | some v => simpa only [sapling_empty prepared jobs selected, outputs] using
            (Outputs.nil : Outputs _ _ 0 [] [])
  | cons job rest =>
      have listed : job ∈ poolJobs p .sapling := by simp [jobs]
      have kind : job.kind = .coinbaseRecovery := of_decide_eq_true (List.mem_filter.mp listed).2
      obtain ⟨i, slot, _, atSlot, _, source⟩ := localSlot produced .sapling listed
      rw [show p.mode.owner job.kind = .saplingRecovery by simp [Mode.owner, kind, recovery]] at source
      obtain ⟨w, made, owned⟩ := source
      have valid := LocalSaplingRecovery.produce_sound made
      obtain ⟨_, _, binding⟩ := valid.selected.projected
      have planned := (saplingJobs_filter p).trans binding.2.1
      have mem := List.mem_of_getElem? (aligned.localAt atSlot owned)
      have returned := replySingle folded .sapling planned mem (congrArg Job.kind valid.job_eq |>.trans kind)
      have outputs : fold.recovered = w.outputs := by
        simpa [RecoveryPool.outputs, returned, LocalResult.receipt] using foldFiltered folded .sapling
      rw [outputs]
      exact ⟨saplingSourceFromRow valid exclusive ((saplingResponse_filter rows).symm.trans returned),
        originalSaplingFromRow valid⟩

private theorem orchardPacket {sha blake before cursor time p out residual rows fold}
    (prepared : PreparedSource sha blake before cursor time p.scope)
    (recovery : p.mode.orchardRecovery = true) (produced : Produced.Source p out)
    (aligned : Aligned out.slots residual rows)
    (folded : SourceReceiptCompletion p.scope.prepared p.jobs rows 0 fold) :
    OrchardOutputs p.scope fold.orchardRecovered := by
  unfold OrchardOutputs
  cases selected : LocalOrchardRecovery.selected p.scope.commitments.projection with
  | none =>
      have absent : poolJobs p .orchard = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro job listed
        have kind : job.kind = .orchardCoinbaseRecovery := of_decide_eq_true (List.mem_filter.mp listed).2
        obtain ⟨i, slot, _, _, _, source⟩ := localSlot produced .orchard listed
        rw [show p.mode.owner job.kind = .orchardRecovery by simp [Mode.owner, kind, recovery]] at source
        obtain ⟨_, made, _⟩ := source
        have picked := (LocalOrchardRecovery.produce_sound made).selected
        rw [selected] at picked
        cases picked
      have replies := List.map_eq_nil_iff.mp ((replyJobs folded .orchard).trans absent)
      simpa [RecoveryPool.outputs, replies] using foldFiltered folded .orchard
  | some v =>
      obtain ⟨job, listed⟩ := orchard_job prepared selected
      have kind : job.kind = .orchardCoinbaseRecovery := of_decide_eq_true (List.mem_filter.mp listed).2
      obtain ⟨i, slot, _, atSlot, _, source⟩ := localSlot produced .orchard listed
      rw [show p.mode.owner job.kind = .orchardRecovery by simp [Mode.owner, kind, recovery]] at source
      obtain ⟨w, made, owned⟩ := source
      have valid := LocalOrchardRecovery.produce_sound made
      have same := Option.some.inj (valid.selected.symm.trans selected)
      subst v
      have mem := List.mem_of_getElem? (aligned.localAt atSlot owned)
      have returned := replySingle folded .orchard valid.association.jobs mem
        (congrArg Job.kind valid.receipt_job |>.trans kind)
      have outputs : fold.orchardRecovered = w.recoveredOutputs := by
        simpa [RecoveryPool.outputs, returned, LocalResult.receipt, LocalOrchardRecovery.Witness.receipt] using
          foldFiltered folded .orchard
      rw [outputs]
      exact orchardOutputs valid.ordered

private theorem ironwoodPacket {sha blake before cursor time p out residual rows fold}
    (prepared : PreparedSource sha blake before cursor time p.scope)
    (recovery : p.mode.recovery = true) (produced : Produced.Source p out)
    (aligned : Aligned out.slots residual rows)
    (folded : SourceReceiptCompletion p.scope.prepared p.jobs rows 0 fold)
    (exclusive : ∀ r ∈ rows, r.job.kind ≠ .ironwoodCoinbaseRecovery → r.ironwoodRecovery = []) :
    Ironwood.Source Zcash.Pools.Orchard.Recovery.LocalExec.primitives p.scope rows fold.ironwoodRecovered ∧
      IronwoodOutputs p.scope fold.ironwoodRecovered := by
  cases selected : IronwoodRecovery.selected p.scope.commitments.projection with
  | none =>
      have absent : poolJobs p .ironwood = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro job listed
        have kind : job.kind = .ironwoodCoinbaseRecovery := of_decide_eq_true (List.mem_filter.mp listed).2
        obtain ⟨i, slot, _, _, _, source⟩ := localSlot produced .ironwood listed
        rw [show p.mode.owner job.kind = .ironwoodRecovery by simp [Mode.owner, kind, recovery]] at source
        obtain ⟨_, made, _⟩ := source
        have picked := (LocalIronwoodRecovery.produce_sound made).selected
        rw [selected] at picked
        cases picked
      have replies := List.map_eq_nil_iff.mp ((replyJobs folded .ironwood).trans absent)
      have outputs : fold.ironwoodRecovered = [] := by
        simpa [RecoveryPool.outputs, replies] using foldFiltered folded .ironwood
      refine ⟨⟨exclusive, ?_⟩, ?_⟩
      · rw [selected]
        exact ⟨(ironwoodJobs_filter p).symm.trans absent, (ironwoodResponse_filter rows).symm.trans replies, outputs⟩
      · simpa only [IronwoodOutputs, selected] using outputs
  | some v =>
      obtain ⟨job, listed⟩ := ironwood_job prepared selected
      have kind : job.kind = .ironwoodCoinbaseRecovery := of_decide_eq_true (List.mem_filter.mp listed).2
      obtain ⟨i, slot, _, atSlot, _, source⟩ := localSlot produced .ironwood listed
      rw [show p.mode.owner job.kind = .ironwoodRecovery by simp [Mode.owner, kind, recovery]] at source
      obtain ⟨w, made, owned⟩ := source
      have valid := LocalIronwoodRecovery.produce_sound made
      have same := Option.some.inj (valid.selected.symm.trans selected)
      subst v
      have mem := List.mem_of_getElem? (aligned.localAt atSlot owned)
      obtain ⟨expected, jobs, active, branch, _, _⟩ := valid.association
      have returned := replySingle folded .ironwood ((ironwoodJobs_filter p).trans jobs) mem
        (congrArg Job.kind valid.receipt_job |>.trans kind)
      have outputs : fold.ironwoodRecovered = w.recoveredOutputs := by
        simpa [RecoveryPool.outputs, returned, LocalResult.receipt, LocalIronwoodRecovery.Witness.receipt] using
          foldFiltered folded .ironwood
      have digest : w.job.rawSha256 = p.scope.prepared.block.rawSha256 := by
        rw [show w.job = job from valid.receipt_job, expected]
        rfl
      rw [outputs]
      refine ⟨⟨exclusive, ?_⟩, ?_⟩
      · rw [selected]
        exact ⟨w.receipt, (ironwoodResponse_filter rows).symm.trans returned, active, branch,
          jobs.trans (congrArg (fun j => [j]) valid.receipt_job.symm),
          valid.receipt_job.trans expected, valid.receipt_ok, rfl,
          by simpa only [LocalIronwoodRecovery.Witness.receipt,
            LocalIronwoodRecovery.Witness.recoveredOutputs, digest] using
              ironwoodRows p.scope.prepared.block.rawSha256 valid.ordered⟩
      · simpa only [IronwoodOutputs, selected, LocalIronwoodRecovery.Witness.recoveredOutputs] using
          ironwoodOutputs valid.ordered

/-- Lift the locally generated notes into the actual woven packet and its
semantic fold. JoinSplit compatibility rows must not carry foreign recovery
attachments; their ordinary receipt shapes do not constrain those slots. -/
theorem ofProduced_selected {sha blake before cursor time} {plan : Plan} {out : Produced plan}
    {residual : List Receipt} {packet : Materialized plan} {fold : Completion}
    (prepared : PreparedSource sha blake before cursor time plan.scope)
    (recovery : plan.mode.recovery = true) (orchardRecovery : plan.mode.orchardRecovery = true)
    (produced : plan.produce = .ok out) (woven : plan.materialize out residual = .ok packet)
    (folded : SourceReceiptCompletion plan.scope.prepared plan.jobs packet.receipts 0 fold)
    (clean : ∀ row ∈ residual, row.saplingRecovery = [] ∧ row.ironwoodRecovery = []) :
    Sapling.Source plan.scope packet.receipts fold.recovered ∧
      Ironwood.Source Zcash.Pools.Orchard.Recovery.LocalExec.primitives
        plan.scope packet.receipts fold.ironwoodRecovered ∧
      OriginalOutputs plan.scope fold.recovered fold.orchardRecovered fold.ironwoodRecovered := by
  obtain ⟨out_eq, _, read⟩ := Plan.materialize_source woven
  have sources := out_eq.symm ▸ (Plan.produce_source produced)
  obtain ⟨aligned, _⟩ := packet.aligned sources read folded.exactShapes
  have exclusive := packetExclusive sources.slots aligned clean
  obtain ⟨sapling, saplingOriginal⟩ := saplingPacket prepared recovery sources aligned folded
    (fun r mem => (exclusive r mem).1)
  have orchardOriginal := orchardPacket prepared orchardRecovery sources aligned folded
  obtain ⟨ironwood, ironwoodOriginal⟩ := ironwoodPacket prepared recovery sources aligned folded
    (fun r mem => (exclusive r mem).2)
  exact ⟨sapling, ironwood, saplingOriginal, orchardOriginal, ironwoodOriginal⟩

theorem ofProduced {sha blake before cursor time} {plan : Plan} {out : Produced plan}
    {residual : List Receipt} {packet : Materialized plan} {fold : Completion}
    (prepared : PreparedSource sha blake before cursor time plan.scope)
    (recovery : plan.mode.recovery = true) (orchardRecovery : plan.mode.orchardRecovery = true)
    (produced : plan.produce = .ok out) (woven : plan.materialize out residual = .ok packet)
    (folded : SourceReceiptCompletion plan.scope.prepared plan.jobs packet.receipts 0 fold)
    (clean : ∀ row ∈ residual, row.saplingRecovery = [] ∧ row.ironwoodRecovery = []) :
    Sapling.Source plan.scope packet.receipts fold.recovered ∧
      (∃ prim, Ironwood.Source prim plan.scope packet.receipts fold.ironwoodRecovered) ∧
      OriginalOutputs plan.scope fold.recovered fold.orchardRecovered fold.ironwoodRecovered := by
  obtain ⟨sapling, ironwood, original⟩ :=
    ofProduced_selected prepared recovery orchardRecovery produced woven folded clean
  exact ⟨sapling, ⟨_, ironwood⟩, original⟩

end Zcash.Runtime.Historical.BranchProbe.WorkerCompletion.LocalSourceRecovery