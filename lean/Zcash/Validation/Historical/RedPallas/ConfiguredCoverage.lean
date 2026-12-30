module

public import Zcash.Validation.Historical.RedPallas.Coverage
import all Zcash.Validation.Historical.RedPallas.Coverage

@[expose] public section

namespace Zcash.Validation.Historical.RedPallas

open Zcash.Primitives.Historical Zcash.Validation.Historical.ActionAuthorization
open Zcash.Primitives.Blake2b256 renaming hash → h256
open Zcash.Upgrades.Historical (Era)
open MixedBlockValidation (ReceiptMode residualActionJob residualJobs)

/-- The selected reply role for an original job. In particular, comparison
keeps the aggregate reply (and its SDK attachment) even with local Sapling. -/
def replyJob (mode : ReceiptMode) (era : Era) (job : Job) : Job :=
  match mode with
  | .actionLocal _ => residualActionJob era job
  | _ => job

/-- Exact, ordered coverage of the three input streams and the returned items.
Every receipt echoes its dispatched job. An aggregate row has the matching
SDK attachment; a signature-only row has no attachment and derives its
inputs from the original job. Other rows contribute no item. -/
inductive CollectorCoverage (scope : MixedBlockValidation.Prepared) (mode : ReceiptMode) :
    List Job → List Receipt → Attachments → List Item → Prop where
  | nil : CollectorCoverage scope mode [] [] [] []
  | skip {job receipt jobs receipts reports items}
      (matched : receipt.job = job) (ignored : originalJob? mode job = none)
      (tail : CollectorCoverage scope mode jobs receipts reports items) :
      CollectorCoverage scope mode (job :: jobs) (receipt :: receipts) (none :: reports) items
  | row {job receipt original inputs jobs receipts reports items}
      (matched : receipt.job = job) (origin : originalJob? mode job = some original)
      (built : derive scope original = .ok inputs)
      (tail : CollectorCoverage scope mode jobs receipts reports items) :
      CollectorCoverage scope mode (job :: jobs) (receipt :: receipts)
        ((if isActionVerify job then some inputs else none) :: reports) (⟨job, inputs, receipt.ok⟩ :: items)

/-- Success of the actual mode-indexed collector accounts for all supplied
rows, including equal-valued rows at different positions. -/
theorem collect_coverage {scope mode jobs receipts reports items}
    (ok : collect scope jobs receipts reports mode = .ok items) :
    CollectorCoverage scope mode jobs receipts reports items := by
  induction jobs generalizing receipts reports items with
  | nil =>
    cases receipts <;> cases reports <;> simp [collect] at ok
    subst items
    exact .nil
  | cons job jobs ih =>
    cases receipts with
    | nil => cases reports <;> simp [collect] at ok
    | cons receipt receipts =>
      cases reports with
      | nil => simp [collect] at ok
      | cons report reports =>
        by_cases matched : receipt.job = job
        · cases required : isActionVerify job with
          | true =>
            cases built : derive scope job with
            | error e => simp [collect, matched, required, built] at ok
            | ok inputs =>
              by_cases same : report = some inputs
              · subst report
                cases rest : collect scope jobs receipts reports mode with
                | error e => simp [collect, matched, required, built, rest, Except.map] at ok
                | ok tail =>
                  simp [collect, matched, required, built, rest, Except.map] at ok
                  subst items
                  simpa only [required, ite_true] using
                    CollectorCoverage.row matched (by simp [originalJob?, required]) built (ih rest)
              · simp [collect, matched, required, built, same] at ok
          | false =>
            cases report with
            | some _ => simp [collect, matched, required] at ok
            | none =>
              have read : collect scope (job :: jobs) (receipt :: receipts) (none :: reports) mode =
                  match originalJob? mode job with
                  | some original => match derive scope original with
                    | .error e => .error e
                    | .ok inputs => (collect scope jobs receipts reports mode).map (⟨job, inputs, receipt.ok⟩ :: ·)
                  | none => collect scope jobs receipts reports mode := by
                simp [collect, matched, required]
                rfl
              rw [read] at ok
              cases origin : originalJob? mode job with
              | none => exact .skip matched origin (ih (by simpa [origin] using ok))
              | some original =>
                cases built : derive scope original with
                | error e => simp [origin, built] at ok
                | ok inputs =>
                  cases rest : collect scope jobs receipts reports mode with
                  | error e => simp [origin, built, rest, Except.map] at ok
                  | ok tail =>
                    simp [origin, built, rest, Except.map] at ok
                    subst items
                    simpa only [required, Bool.false_eq_true, ite_false] using
                      CollectorCoverage.row matched origin built (ih rest)
        · simp [collect, matched] at ok

/-- Every checked item is ordered by its physical slot, even when dispatch
changes that job's kind or local Sapling removes intervening slots. -/
theorem CollectorCoverage.inventory {scope mode jobs receipts reports items}
    (coverage : CollectorCoverage scope mode jobs receipts reports items) :
    items.map Item.job = jobs.filter (fun job => (originalJob? mode job).isSome) := by
  induction coverage with
  | nil => rfl
  | skip _ ignored _ ih => simp [ignored, ih]
  | row _ origin _ _ ih => simp [origin, ih]

/-- At each scheduled Action position we get the receipt at the same input
index and the item at the corresponding Action-only output rank. -/
theorem CollectorCoverage.atAction {scope mode jobs receipts reports items}
    (coverage : CollectorCoverage scope mode jobs receipts reports items)
    {i : Nat} {job original : Job} (atJob : jobs[i]? = some job)
    (source : originalJob? mode job = some original) :
    ∃ receipt inputs, receipts[i]? = some receipt ∧ receipt.job = job ∧
      derive scope original = .ok inputs ∧
      reports[i]? = some (if isActionVerify job then some inputs else none) ∧
      items[((jobs.take i).filter (fun j => (originalJob? mode j).isSome)).length]? =
        some ⟨job, inputs, receipt.ok⟩ := by
  induction coverage generalizing i with
  | nil => simp at atJob
  | skip matched ignored _ ih =>
    cases i with
    | zero => simp at atJob; subst job; simp [ignored] at source
    | succ i => simpa [ignored] using ih (i := i) (by simpa using atJob)
  | row matched origin built _ ih =>
    cases i with
    | zero =>
      simp at atJob
      subst job
      cases origin.symm.trans source
      exact ⟨_, _, rfl, matched, built, rfl, rfl⟩
    | succ i => simpa [origin] using ih (i := i) (by simpa using atJob)

private theorem original_reply (mode : ReceiptMode) (era : Era) (job : Job)
    (notOrchard : job.kind ≠ .orchardSignatures) (notIronwood : job.kind ≠ .ironwoodSignatures) :
    originalJob? mode (replyJob mode era job) = if isActionVerify job then some job else none := by
  cases mode <;> cases active : era.hasIronwood <;> cases kind : job.kind <;>
    simp_all [originalJob?, replyJob, residualActionJob, isActionVerify]
  all_goals rw [← kind]

private def nonResidual (job : Job) : Bool :=
  match job.kind with
  | .orchardSignatures | .ironwoodSignatures => false
  | _ => true

private theorem all_nonResidual_ite {p : Prop} [Decidable p] (yes no : List Job) :
    (if p then yes else no).all nonResidual = if p then yes.all nonResidual else no.all nonResidual := by
  split <;> rfl

private theorem signature_free {state : State} {block : Block} {era : Era} {contexts : List (List Output)} :
    (CanonicalNativePlan state block era contexts).all nonResidual = true := by
  have proofs (txIndex index : Nat) (splits : List Zcash.Pools.Sprout.JoinSplit) :
      (semanticJoinSplitProofJobs state block era txIndex index splits).all nonResidual = true := by
    induction splits generalizing index with
    | nil => rfl
    | cons _ rest ih =>
      cases era <;> simpa only [semanticJoinSplitProofJobs, List.all_cons, nonResidual, semanticBaseJob,
        Bool.true_and] using ih (index + 1)
  have joins (index : Nat) (tx : Transaction) :
      (semanticJoinSplitJobs state block era index tx).all nonResidual = true := by
    cases h : tx.joinSplits <;>
      simp only [semanticJoinSplitJobs, h, List.all_nil, List.all_cons, nonResidual,
        semanticBaseJob, proofs, Bool.true_and]
  have txs (xs : List Transaction) (contexts : List (List Output)) (index : Nat) :
      (semanticTransactionJobs state block era contexts index xs).all nonResidual = true := by
    induction xs generalizing contexts index with
    | nil => rfl
    | cons tx rest ih =>
      simp only [semanticTransactionJobs, List.all_cons, List.all_append, List.all_nil, semanticBaseJob,
        joins, ih, all_nonResidual_ite, nonResidual, Bool.true_and, ite_self]
  simp only [CanonicalNativePlan, List.all_cons, List.all_append, List.all_nil,
    semanticBaseJob, txs, all_nonResidual_ite, nonResidual, Bool.true_and, ite_self]

/-- Signature-only jobs are products of a proof-only dispatch, not original
prepared obligations. -/
theorem canonicalJob_notSignature {prepared : Prepared} (canonical : CanonicalPlan prepared)
    {job : Job} (member : job ∈ prepared.jobs) :
    job.kind ≠ .orchardSignatures ∧ job.kind ≠ .ironwoodSignatures := by
  have noSign := List.all_eq_true.mp signature_free job (canonical ▸ member)
  exact ⟨fun h => by simp [nonResidual, h] at noSign, fun h => by simp [nonResidual, h] at noSign⟩

private theorem configured_filter {scope : MixedBlockValidation.Prepared} (mode : ReceiptMode)
    (canonical : CanonicalPlan scope.prepared) :
    (mode.jobs scope).filter (fun job => (originalJob? mode job).isSome) =
      ((scope.prepared.jobs.filter isActionVerify).filter (mode.retainsActionJob scope.prepared.era)).map
        (replyJob mode scope.prepared.era) := by
  have schedule : mode.jobs scope =
      (scope.prepared.jobs.filter fun job =>
        (!mode.localSapling || job.kind != .sapling) && mode.retainsActionJob scope.prepared.era job).map
          (replyJob mode scope.prepared.era) := by
    cases mode with
    | native =>
      change scope.prepared.jobs = (scope.prepared.jobs.filter (fun _ => true)).map id
      simp
    | localOnly =>
      simp only [ReceiptMode.jobs, ReceiptMode.localSapling, ReceiptMode.retainsActionJob,
        Bool.not_true, Bool.false_or, Bool.and_true]
      exact (List.map_id _).symm
    | actionLocal localSapling =>
      rw [ReceiptMode.jobs_actionLocal]
      have selected :
          (if localSapling then residualJobs scope else scope.prepared.jobs) =
            scope.prepared.jobs.filter (fun job => !localSapling || job.kind != .sapling) := by
        cases localSapling <;> simp [residualJobs, Zcash.Validation.Historical.Prepared.residualSaplingJobs]
      rw [selected]
      simp only [ReceiptMode.localSapling, ReceiptMode.retainsActionJob, Bool.and_true]
      change (if scope.prepared.era.hasIronwood then _ else _) = List.map (residualActionJob scope.prepared.era) _
      split
      · rfl
      · rename_i inactive
        have unchanged : residualActionJob scope.prepared.era = id := by
          funext job
          simp [residualActionJob, inactive]
        rw [unchanged, List.map_id]
    | actionFull localSapling =>
      rw [ReceiptMode.jobs_actionFull]
      exact (List.map_id _).symm
  rw [schedule, List.filter_map]
  congr 1
  simp only [List.filter_filter]
  apply List.filter_congr
  intro job member
  obtain ⟨notOrchard, notIronwood⟩ := canonicalJob_notSignature canonical member
  simp only [Function.comp_apply, original_reply mode _ _ notOrchard notIronwood]
  by_cases action : isActionVerify job = true
  · have other : (job.kind != .sapling) = true := by
      cases kind : job.kind <;> simp [kind, isActionVerify] at action ⊢ <;> decide
    simp [other, action]
  · have noAction : isActionVerify job = false := Bool.eq_false_iff.mpr action
    simp [noAction]

/-- The configured collection accounts for exactly the still-native source
bundles, in source order and with the selected native role. -/
theorem configured_inventory {scope : MixedBlockValidation.Prepared} {mode : ReceiptMode} {receipts reports items}
    (ok : collect scope (mode.jobs scope) receipts reports mode = .ok items)
    (canonical : CanonicalPlan scope.prepared) :
    items.map Item.job =
      ((sourceVerifyJobs scope.prepared.before scope.prepared.block scope.prepared.scriptContexts 0
        scope.prepared.block.transactions).filter (mode.retainsActionJob scope.prepared.era)).map
          (replyJob mode scope.prepared.era) := by
  rw [(collect_coverage ok).inventory, configured_filter mode canonical, canonical_verify_jobs canonical]

/-- Read back the checked plan for an original occurrence at its scheduled
reply slot. This retains the native verdict and local verification, but does
not assert receipt-shape validity, provider issuance, or aggregate proof truth. -/
theorem configured_checkedAt {scope : MixedBlockValidation.Prepared} {mode : ReceiptMode} {receipts reports items}
    (built : collect scope (mode.jobs scope) receipts reports mode = .ok items)
    (valid : checkItems items = .ok ())
    {source : Occurrence} {raw : ByteArray}
    (original : source.Original scope.prepared scope.commitments.projection raw)
    {i : Nat} (atJob : (mode.jobs scope)[i]? = some (replyJob mode scope.prepared.era source.job)) :
    let job := replyJob mode scope.prepared.era source.job
    ∃ (receipt : Receipt) (plan : Pallas.PreparedPlan Pallas.realization h256 source),
      let inputs := Pallas.readback source plan.checked.val
      receipts[i]? = some receipt ∧ receipt.job = job ∧ receipt.ok = true ∧
      reports[i]? = some (if isActionVerify job then some inputs else none) ∧
      items[(((mode.jobs scope).take i).filter (fun j => (originalJob? mode j).isSome)).length]? =
        some ⟨job, inputs, receipt.ok⟩ ∧ verifyInputs inputs = .ok () := by
  have kind := original.selected.kind
  have opened : originalJob? mode (replyJob mode scope.prepared.era source.job) = some source.job := by
    have action : isActionVerify source.job = true := by
      unfold isActionVerify
      rw [kind]
      cases source.pool <;> rfl
    rw [original_reply]
    · simp [action]
    · rw [kind]; cases source.pool <;> decide
    · rw [kind]; cases source.pool <;> decide
  obtain ⟨receipt, inputs, atReceipt, matched, read, atReport, atItem⟩ :=
    (collect_coverage built).atAction atJob opened
  obtain ⟨plan, rfl⟩ := derived original read
  obtain ⟨verified, nativeOk⟩ := checked valid _ (List.mem_of_getElem? atItem)
  exact ⟨receipt, plan, atReceipt, matched, nativeOk, atReport, atItem, verified⟩

end Zcash.Validation.Historical.RedPallas
