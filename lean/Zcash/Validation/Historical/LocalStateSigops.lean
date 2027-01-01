module

public import Zcash.Validation.Historical.LocalStateCompletion
public import Zcash.Validation.Historical.LocalHeaderBounds
public import Zcash.Validation.Historical.LocalScriptProofs

@[expose] public section

namespace Zcash.Validation.Historical.LocalState

open Zcash.Primitives.Historical
open MixedBlockValidation (PreparedSource)

private def counted (kind : JobKind) : Bool := decide (kind = .header ∨ kind = .scripts)
private def site (job : Job) : JobKind × Nat := (job.kind, job.txIndex)
private def script (row : Receipt) : Bool := decide (row.job.kind = .scripts)

private theorem skip_if (p : Prop) [Decidable p] {j : Job} (h : counted j.kind = false) :
    (if p then [j] else []).filter (counted ∘ Job.kind) = [] := by
  by_cases k : p <;> simp [k, h]

private theorem skip_unless (p : Prop) [Decidable p] {j : Job} (h : counted j.kind = false) :
    (if p then [] else [j]).filter (counted ∘ Job.kind) = [] := by
  by_cases k : p <;> simp [k, h]

private theorem joinsplitProof_notCounted (state : State) (block : Block) (era : Zcash.Upgrades.Historical.Era)
    (tx : Nat) (joins : List Zcash.Pools.Sprout.JoinSplit) (i : Nat) :
    (semanticJoinSplitProofJobs state block era tx i joins).filter (counted ∘ Job.kind) = [] := by
  induction joins generalizing i with
  | nil => rfl
  | cons _ rest ih => cases era <;> simp [semanticJoinSplitProofJobs, counted, semanticBaseJob, ih]

private theorem joinsplit_notCounted (state : State) (block : Block) (era : Zcash.Upgrades.Historical.Era)
    (tx : Nat) (transaction : Transaction) :
    (semanticJoinSplitJobs state block era tx transaction).filter (counted ∘ Job.kind) = [] := by
  cases present : transaction.joinSplits <;>
    simp [semanticJoinSplitJobs, present, counted, semanticBaseJob, joinsplitProof_notCounted]

private theorem transaction_sites (state : State) (block : Block) (era : Zcash.Upgrades.Historical.Era)
    (transactions : List Transaction) (contexts : List (List Output)) (i : Nat) :
    ((semanticTransactionJobs state block era contexts i transactions).filter (counted ∘ Job.kind)).map site =
      (List.range' i transactions.length).map (fun n => (JobKind.scripts, n)) := by
  induction transactions generalizing contexts i with
  | nil => rfl
  | cons tx rest ih =>
    simp only [semanticTransactionJobs, List.filter_cons, List.filter_append, List.map_append, joinsplit_notCounted]
    simp [skip_if, counted, semanticBaseJob, site, ih, List.range'_succ]

private theorem schedule_sites {p : Plan} (canonical : CanonicalPlan p.scope.prepared) :
    (p.jobs.filter (counted ∘ Job.kind)).map site =
      (.header, 0) :: (List.range' 0 p.scope.prepared.block.transactions.length).map (fun n => (.scripts, n)) := by
  rw [p.filterState counted rfl rfl rfl rfl rfl, canonical]
  simp only [CanonicalNativePlan, List.filter_cons, List.filter_append, List.map_append]
  simp [counted, semanticBaseJob, site, skip_if, skip_unless, transaction_sites]

private theorem head_header {p : Plan} (canonical : CanonicalPlan p.scope.prepared) :
    ∃ header tail, p.jobs = header :: tail ∧ header.kind = .header := by
  have front : ∃ header tail, p.scope.prepared.jobs = header :: tail ∧ header.kind = .header := by
    rw [canonical]
    exact ⟨_, _, rfl, rfl⟩
  obtain ⟨header, tail, front, kind⟩ := front
  cases authorization : p.authorization with
  | native => exact ⟨header, tail, by simpa [Plan.jobs, authorization, MixedBlockValidation.ReceiptMode.jobs] using front, kind⟩
  | localOnly =>
    refine ⟨header, tail.filter (fun j => j.kind != .sapling), ?_, kind⟩
    simp [Plan.jobs, authorization, MixedBlockValidation.ReceiptMode.jobs, MixedBlockValidation.residualJobs,
      Prepared.residualSaplingJobs, front, kind, show (JobKind.header != JobKind.sapling) = true by decide]
  | actionFull localSapling =>
    refine ⟨header, tail.filter (fun j => (!localSapling || j.kind != .sapling) &&
      !MixedBlockValidation.coveredActionJob p.scope.prepared.era j), ?_, kind⟩
    simp [Plan.jobs, authorization, MixedBlockValidation.ReceiptMode.jobs_actionFull, front, kind,
      MixedBlockValidation.coveredActionJob, show (JobKind.header != JobKind.sapling) = true by decide]
  | actionLocal localSapling =>
    let jobs := if localSapling then tail.filter (fun j => j.kind != .sapling) else tail
    refine ⟨header, if p.scope.prepared.era.hasIronwood then
      jobs.map (MixedBlockValidation.residualActionJob p.scope.prepared.era) else jobs, ?_, kind⟩
    cases localSapling <;> cases active : p.scope.prepared.era.hasIronwood <;>
      simp [jobs, Plan.jobs, authorization, MixedBlockValidation.ReceiptMode.jobs_actionLocal, active,
        MixedBlockValidation.residualJobs, Prepared.residualSaplingJobs, front, kind,
        MixedBlockValidation.residualActionJob, show (JobKind.header != JobKind.sapling) = true by decide]

private theorem local_zero {p trees job slot result} (origin : Slot.Source p trees job slot)
    (owned : slot.localResult = some result) (notHeader : result.receipt.job.kind ≠ .header)
    (notScript : result.receipt.job.kind ≠ .scripts) : result.receipt.sigops = 0 := by
  obtain ⟨_, source⟩ := origin
  cases selected : p.mode.owner job.kind <;> rw [selected] at source
  · cases source.symm.trans owned
  · obtain ⟨tree, row, _, found, made⟩ := source
    cases Option.some.inj (made.symm.trans owned)
    exact (tree.receipt_shape found).2.2
  · obtain ⟨w, _, same⟩ := source
    cases Option.some.inj (same.symm.trans owned)
    rfl
  · obtain ⟨w, _, same⟩ := source
    cases Option.some.inj (same.symm.trans owned)
    rfl
  · obtain ⟨w, _, same⟩ := source
    cases Option.some.inj (same.symm.trans owned)
    rfl
  · obtain ⟨w, made, same⟩ := source
    cases Option.some.inj (same.symm.trans owned)
    have checked := LocalHeader.produce_sound made
    have bound := (successful_receipt_shape _ _ _ checked.receipt_shape).1.1
    exact (notHeader (by change w.receipt.job.kind = .header; rw [bound, checked.bound.1]; rfl)).elim
  · obtain ⟨w, made, same⟩ := source
    cases Option.some.inj (same.symm.trans owned)
    have checked := LocalScript.produce_sound made
    have bound := checked.receipt_job
    have kind : job.kind = .scripts := by
      cases k : job.kind <;> simp [Mode.owner, k] at selected <;>
        first | rfl | (split at selected <;> contradiction)
    exact (notScript (by change w.receipt.job.kind = .scripts; rw [bound, kind])).elim
  · obtain ⟨w, _, same⟩ := source
    cases Option.some.inj (same.symm.trans owned)
    rfl

private theorem aligned_zero {p trees jobs slots rows residual}
    (origin : Slots p trees jobs slots) (aligned : Aligned slots residual rows)
    (zero : ∀ r ∈ residual, r.sigops = 0) {row : Receipt} (member : row ∈ rows)
    (notHeader : row.job.kind ≠ .header) (notScript : row.job.kind ≠ .scripts) : row.sigops = 0 := by
  induction aligned generalizing jobs with
  | nil => simp at member
  | owned owned later ih =>
    cases origin with
    | cons head rest =>
      rcases List.mem_cons.mp member with rfl | mem
      · exact local_zero head owned notHeader notScript
      · exact ih rest zero mem
  | native native later ih =>
    cases origin with
    | cons head rest =>
      rcases List.mem_cons.mp member with rfl | mem
      · exact zero row (List.mem_cons_self ..)
      · exact ih rest (fun r mem => zero r (List.mem_cons_of_mem _ mem)) mem

private def receiptFields (row : Receipt) : Nat × List Output × Nat :=
  (row.job.txIndex, row.job.previousOutputs, row.sigops)

private def countFields (row : Sigops.TransactionCount) : Nat × List Output × Nat :=
  (row.index, row.previous, row.additional)

private theorem replyRows_of_fields {rows : List Receipt} {counts : List Sigops.TransactionCount}
    (fields : (rows.filter script).map receiptFields = counts.map countFields)
    (other : ∀ r ∈ rows, r.job.kind ≠ .header ∧ (r.job.kind ≠ .scripts → r.sigops = 0)) :
    Sigops.ReplyRows counts rows := by
  induction rows generalizing counts with
  | nil =>
    cases counts with
    | nil => exact .nil
    | cons => simp at fields
  | cons r rs ih =>
    have tail (row) (mem : row ∈ rs) := other row (List.mem_cons_of_mem _ mem)
    by_cases kind : r.job.kind = .scripts
    · cases counts with
      | nil => simp [script, kind] at fields
      | cons c cs =>
        have read : receiptFields r = countFields c ∧ (rs.filter script).map receiptFields = cs.map countFields := by
          simpa [script, kind] using fields
        have eq : r.job.txIndex = c.index ∧ r.job.previousOutputs = c.previous ∧ r.sigops = c.additional := by
          simpa [receiptFields, countFields] using read.1
        exact .script kind eq.1 eq.2.1 eq.2.2 (ih read.2 tail)
    · have h := other r (List.mem_cons_self ..)
      exact .other kind h.1 (h.2 kind) (ih (by simpa [script, kind] using fields) tail)

private theorem range_at (start n i : Nat) (bound : i < n) :
    (List.range' start n)[i]? = some (start + i) := by
  induction n generalizing start i with
  | zero => omega
  | succ n ih =>
    rw [List.range'_succ]
    cases i with
    | zero => simp
    | succ i =>
      change (List.range' (start + 1) n)[i]? = _
      rw [ih _ i (by omega)]
      congr 1; omega

private theorem fields_indexed {receipts : List Receipt} {counts : List Sigops.TransactionCount}
    (indices : (receipts.map (·.job.txIndex)) = List.range' 0 counts.length)
    (count : ∀ r ∈ receipts, ∃ c, counts[r.job.txIndex]? = some c ∧ receiptFields r = countFields c) :
    receipts.map receiptFields = counts.map countFields := by
  apply List.ext_getElem?
  intro i
  have lengths : receipts.length = counts.length := by simpa using congrArg List.length indices
  by_cases h : i < receipts.length
  · have atR : receipts[i]? = some receipts[i] := List.getElem?_eq_getElem h
    have ordinal := congrArg (fun (is : List Nat) => is[i]?) indices
    simp only [List.getElem?_map, atR, Option.map_some, range_at 0 counts.length i (by omega),
      Nat.zero_add, Option.some.injEq] at ordinal
    obtain ⟨c, atCount, fields⟩ := count receipts[i] (List.mem_of_getElem? atR)
    rw [ordinal] at atCount
    simp [atR, atCount, fields]
  · have left : receipts[i]? = none := List.getElem?_eq_none (by omega)
    have right : counts[i]? = none := List.getElem?_eq_none (by omega)
    simp [left, right]

private theorem native_noncounting {primitives context prepared jobs rows}
    (meaning : ExactNativeMeanings primitives context prepared jobs rows)
    (other : ∀ job ∈ jobs, job.kind ≠ .header ∧ job.kind ≠ .scripts) :
    ∀ row ∈ rows, row.sigops = 0 := by
  induction jobs generalizing rows with
  | nil => cases rows with | nil => simp | cons => exact meaning.elim
  | cons job jobs ih =>
    cases rows with
    | nil => simp
    | cons row rest =>
      intro r mem
      rcases List.mem_cons.mp mem with rfl | later
      · obtain ⟨notHeader, notScript⟩ := other job (List.mem_cons_self ..)
        have source := meaning.2.1.2
        cases kind : job.kind <;> simp only [kind] at source notHeader notScript <;>
          first | contradiction | exact source.1
      · exact ih meaning.2.2 (fun j mem => other j (List.mem_cons_of_mem _ mem)) r later

/-- On the verdict-owned route the external schedule has no count-bearing
job. Its per-job meanings imply the residual arithmetic premise. -/
theorem Plan.ResidualMeanings.zero_sigops {p : Plan} {primitives raw residual}
    (meaning : p.ResidualMeanings primitives raw residual) (selected : p.mode.verdicts = true) :
    ∀ row ∈ residual, row.sigops = 0 :=
  native_noncounting meaning fun _ mem =>
    let no := Plan.residual_no_verdicts selected mem
    ⟨no.1, no.2.1⟩

/-- The sigops gate follows from the actual woven packet. The canonical
schedule selects each Script occurrence exactly once, including empty work;
only the independently counted header and locally executed Scripts charge.
The external premise checks zero counts, not removed verdict meanings. -/
theorem Plan.materialize_sigops {p : Plan} {out : Produced p} {residual rows sha blake before cursor receivedAt plan}
    (prepared : PreparedSource sha blake before cursor receivedAt p.scope)
    (selected : p.mode.verdicts = true) (built : Sigops.fromOriginal p.scope.commitments.projection p.scope.prepared = some plan)
    (produced : p.produce = .ok out) (aligned : Aligned out.slots residual rows)
    (shapes : ExactNativeReceiptShapes p.scope.prepared p.jobs rows)
    (zero : ∀ r ∈ residual, r.sigops = 0) : Sigops.Replies plan rows := by
  have sources := (Plan.produce_source produced).slots
  have canonical := prepared.binding.2.2.2
  have jobs := receipt_jobs_eq shapes
  obtain ⟨headerJob, jobTail, front, headerJobKind⟩ := head_header canonical
  obtain ⟨header, rest, receiptFront⟩ : ∃ header rest, rows = header :: rest := by
    cases rows with
    | nil => simp [front] at jobs
    | cons h t => exact ⟨h, t, rfl⟩
  subst rows
  have jobEq : header.job = headerJob := (List.cons.inj (jobs.trans front)).1
  have headerKind : header.job.kind = .header := by rw [jobEq, headerJobKind]
  have inventory := Sigops.build_inventory built
  have number : plan.transactions.length = p.scope.prepared.block.transactions.length :=
    inventory.length.trans (prepared.commitments.projection.occurrence_lengths.trans
      (congrArg (·.transactions.length) prepared.binding.2.1.symm))
  have atlas : ((header :: rest).filter (counted ∘ Job.kind ∘ Receipt.job)).map (site ∘ Receipt.job) =
      (.header, 0) :: (List.range' 0 plan.transactions.length).map (fun n => (.scripts, n)) := by
    have scheduled := schedule_sites canonical
    rw [← number, ← jobs] at scheduled
    simpa only [List.filter_map, List.map_map, Function.comp_def] using scheduled
  have tailAtlas : (rest.filter (counted ∘ Job.kind ∘ Receipt.job)).map (site ∘ Receipt.job) =
      (List.range' 0 plan.transactions.length).map (fun n => (.scripts, n)) := by
    have identified : header.job.txIndex = 0 ∧
        (rest.filter (counted ∘ Job.kind ∘ Receipt.job)).map (site ∘ Receipt.job) =
          (List.range' 0 plan.transactions.length).map (fun n => (.scripts, n)) := by
      simpa [counted, headerKind, site] using atlas
    exact identified.2
  have noHeader : ∀ r ∈ rest, r.job.kind ≠ .header := by
    intro r mem isHeader
    have picked : r ∈ rest.filter (counted ∘ Job.kind ∘ Receipt.job) :=
      List.mem_filter.mpr ⟨mem, by simp [counted, isHeader]⟩
    have member : (site ∘ Receipt.job) r ∈ (rest.filter (counted ∘ Job.kind ∘ Receipt.job)).map (site ∘ Receipt.job) :=
      List.mem_map.mpr ⟨r, picked, rfl⟩
    rw [tailAtlas] at member
    obtain ⟨_, _, eq⟩ := List.mem_map.mp member
    simpa [site, isHeader] using congrArg Prod.fst eq
  have onlyScripts : rest.filter (counted ∘ Job.kind ∘ Receipt.job) = rest.filter script := by
    apply List.filter_congr
    intro r mem
    simp [counted, script, noHeader r mem]
  rw [onlyScripts] at tailAtlas
  have indices : ((rest.filter script).map (·.job.txIndex)) = List.range' 0 plan.transactions.length := by
    simpa [List.map_map, site, Function.comp_def] using congrArg (List.map Prod.snd) tailAtlas
  have headerCount : header.sigops = plan.legacy := by
    have atJob : p.jobs[0]? = some header.job := by rw [← jobs]; rfl
    obtain ⟨slot, indexed, _, origin⟩ := sources.at atJob
    rw [show p.mode.owner header.job.kind = .header by simp [Mode.owner, headerKind, selected]] at origin
    obtain ⟨w, made, kept⟩ := origin
    have row : header = w.receipt := Option.some.inj (aligned.localAt indexed kept)
    rw [row]
    exact (LocalHeader.produce_sound made).sigops_readback built
  have localCount (r : Receipt) (mem : r ∈ rest.filter script) :
      ∃ c, plan.transactions[r.job.txIndex]? = some c ∧ receiptFields r = countFields c := by
    obtain ⟨listed, isScript⟩ := List.mem_filter.mp mem
    have kind : r.job.kind = .scripts := of_decide_eq_true isScript
    obtain ⟨i, atRow⟩ := List.mem_iff_getElem?.mp (List.mem_cons_of_mem header listed)
    have atJob : p.jobs[i]? = some r.job := by
      rw [← jobs]
      simp only [List.getElem?_map, atRow, Option.map_some]
    obtain ⟨slot, indexed, _, origin⟩ := sources.at atJob
    rw [show p.mode.owner r.job.kind = .scripts by simp [Mode.owner, kind, selected]] at origin
    obtain ⟨w, made, kept⟩ := origin
    have same := Option.some.inj (atRow.symm.trans (aligned.localAt indexed kept))
    obtain ⟨c, found, iEq, prev, count⟩ := (LocalScript.produce_sound made).sigops_plan prepared built
    have exactCount : r.sigops = c.additional := (congrArg Receipt.sigops same).trans count
    exact ⟨c, found, by simp [receiptFields, countFields, iEq, prev, exactCount]⟩
  refine ⟨header, rest, rfl, headerKind, headerCount, replyRows_of_fields (fields_indexed indices localCount) ?_⟩
  intro r mem
  exact ⟨noHeader r mem, fun noScript => aligned_zero sources aligned zero
    (List.mem_cons_of_mem header mem) (noHeader r mem) noScript⟩

end Zcash.Validation.Historical.LocalState
