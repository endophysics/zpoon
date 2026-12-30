module

public import Zcash.Validation.Historical.RedPallas.Route

@[expose] public section

namespace Zcash.Validation.Historical.RedPallas

open Zcash.Primitives.Historical Zcash.Validation.Historical.ActionAuthorization
open Zcash.Primitives.Blake2b256 renaming hash → h256

/-- The selected job has a unique projection. In particular this is not a
search by equal signature bytes, binding key, or transaction payload. -/
theorem select_original {scope : MixedBlockValidation.Prepared} {raw : ByteArray} {source : Occurrence}
    (original : source.Original scope.prepared scope.commitments.projection raw) :
    select scope source.job = some source := by
  have kind := original.selected.kind
  have version := original.selected.revision
  have atTx := original.original
  have region := original.selected.region
  have tailAt := original.selected.tail
  rcases source with ⟨job, pool, revision, tx, component, tail⟩
  dsimp only at kind version atTx region tailAt ⊢
  cases pool <;> cases tx <;>
    simp only [select, kind, Pool.jobKind, version, atTx, TxView.supported, region, tailAt, bind, Option.bind] <;> rfl

private theorem derived {scope : MixedBlockValidation.Prepared} {raw : ByteArray} {source : Occurrence}
    (original : source.Original scope.prepared scope.commitments.projection raw)
    {inputs : Pallas.SdkInputs} (built : derive scope source.job = .ok inputs) :
    ∃ plan : Pallas.PreparedPlan Pallas.realization h256 source,
      inputs = Pallas.readback source plan.checked.val := by
  cases h : Pallas.preflightOccurrence Pallas.realization h256 source with
  | error e => simp [derive, select_original original, h, Except.mapError, bind, Except.bind] at built
  | ok plan =>
    refine ⟨plan, ?_⟩
    simpa [derive, select_original original, h, Except.mapError, bind, Except.bind, pure, Except.pure] using built.symm

private def Located (scope : MixedBlockValidation.Prepared) (jobs : List Job) (receipts : List Receipt)
    (reports : Attachments) (items : List Item) : Prop :=
  ∀ (i : Nat) (job : Job) (receipt : Receipt), jobs[i]? = some job → receipts[i]? = some receipt → isActionVerify job = true →
    ∃ inputs, derive scope job = .ok inputs ∧ reports[i]? = some (some inputs) ∧
      (⟨job, inputs, receipt.ok⟩ : Item) ∈ items

private theorem collected {scope : MixedBlockValidation.Prepared} {jobs : List Job} {receipts : List Receipt}
    {reports : Attachments} {items : List Item} (ok : collect scope jobs receipts reports = .ok items) :
    items.map Item.job = jobs.filter isActionVerify ∧ Located scope jobs receipts reports items := by
  induction jobs generalizing receipts reports items with
  | nil =>
    cases receipts <;> cases reports <;> simp [collect] at ok
    subst items
    simp [Located]
  | cons job jobs ih =>
    cases receipts with
    | nil => cases reports <;> simp [collect] at ok
    | cons receipt receipts =>
      cases reports with
      | nil => simp [collect] at ok
      | cons report reports =>
        by_cases same : receipt.job = job
        · cases required : isActionVerify job with
          | false =>
            have success : collect scope jobs receipts reports = .ok items := by
              cases report <;> simp [collect, same, required, originalJob?] at ok
              exact ok
            obtain ⟨order, located⟩ := ih success
            refine ⟨by simp [required, order], ?_⟩
            intro i j r atJob atReceipt needed
            cases i with
            | zero => simp at atJob; subst j; simp [required] at needed
            | succ i => exact located i j r atJob atReceipt needed
          | true =>
            cases built : derive scope job with
            | error e => simp [collect, same, required, built] at ok
            | ok inputs =>
              by_cases matched : report = some inputs
              · subst report
                cases rest : collect scope jobs receipts reports with
                | error e => simp [collect, same, required, built, rest, Except.map] at ok
                | ok tail =>
                  simp [collect, same, required, built, rest, Except.map] at ok
                  subst items
                  obtain ⟨order, located⟩ := ih rest
                  refine ⟨by simp [required, order], ?_⟩
                  intro i j r atJob atReceipt needed
                  cases i with
                  | zero =>
                    simp at atJob atReceipt
                    subst j r
                    exact ⟨inputs, built, rfl, List.mem_cons_self⟩
                  | succ i =>
                    obtain ⟨input, h, indexed, member⟩ := located i j r atJob atReceipt needed
                    exact ⟨input, h, indexed, List.mem_cons_of_mem _ member⟩
              · simp [collect, same, required, built, matched] at ok
        · simp [collect, same] at ok

private theorem checked {items : List Item} (ok : checkItems items = .ok ()) :
    ∀ item ∈ items, verifyInputs item.inputs = .ok () ∧ item.nativeOk = true := by
  induction items with
  | nil => simp
  | cons head tail ih =>
    cases valid : verifyInputs head.inputs with
    | error e => simp [checkItems, valid] at ok
    | ok _ =>
      cases accepted : head.nativeOk with
      | false => simp [checkItems, valid, accepted] at ok
      | true =>
        have rest : checkItems tail = .ok () := by simpa [checkItems, valid, accepted] using ok
        exact List.forall_mem_cons.mpr ⟨⟨valid, accepted⟩, ih rest⟩

variable {scope : MixedBlockValidation.Prepared} {receipts : List Receipt} {reports : Attachments}

private theorem inspect_ok (ok : (inspect scope receipts reports).verdict = .ok ()) :
    collect scope scope.prepared.jobs receipts reports = .ok (inspect scope receipts reports).items ∧
    checkItems (inspect scope receipts reports).items = .ok () := by
  cases built : collect scope scope.prepared.jobs receipts reports <;> simp [inspect, built] at ok ⊢
  exact ok

/-- Ordered equality includes empty blocks of obligations and excludes extra
signatures for absent pools. The source walk enumerates Orchard then Ironwood. -/
theorem inventory (ok : (inspect scope receipts reports).verdict = .ok ())
    (canonical : CanonicalPlan scope.prepared) :
    (inspect scope receipts reports).items.map Item.job =
      sourceVerifyJobs scope.prepared.before scope.prepared.block scope.prepared.scriptContexts 0
        scope.prepared.block.transactions :=
  (collected (inspect_ok ok).1).1.trans (canonical_verify_jobs canonical)

/-- Recovery of the *same* local plan and the SDK observation at the actual
receipt index. No provider truth or proof-verification premise is needed. -/
theorem checkedAt (ok : (inspect scope receipts reports).verdict = .ok ())
    {source : Occurrence} {raw : ByteArray}
    (original : source.Original scope.prepared scope.commitments.projection raw)
    {i : Nat} {receipt : Receipt} (jobAt : scope.prepared.jobs[i]? = some source.job)
    (receiptAt : receipts[i]? = some receipt) :
    ∃ p : Pallas.PreparedPlan Pallas.realization h256 source,
      let inputs := Pallas.readback source p.checked.val
      reports[i]? = some (some inputs) ∧ verifyInputs inputs = .ok () ∧ receipt.ok = true := by
  have required : isActionVerify source.job = true := by
    unfold isActionVerify
    rw [original.selected.kind]
    cases source.pool <;> rfl
  obtain ⟨built, valid⟩ := inspect_ok ok
  obtain ⟨inputs, computed, reported, member⟩ := (collected built).2 i _ _ jobAt receiptAt required
  obtain ⟨plan, rfl⟩ := derived original computed
  exact ⟨plan, reported, checked valid _ member⟩

end Zcash.Validation.Historical.RedPallas
