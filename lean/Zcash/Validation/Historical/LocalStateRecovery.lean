module

public import Zcash.Validation.Historical.LocalStateSchedule
public import Zcash.Validation.Historical.CompletionProofs

@[expose] public section

namespace Zcash.Validation.Historical.LocalState

open Zcash.Primitives.Historical

/-- State operations are unchanged by every authorization policy, even
when the policy substitutes a proof request with a signature-only request. -/
theorem Plan.filterState (p : Plan) (select : JobKind → Bool)
    (sapling : select .sapling = false) (orchard : select .orchardVerify = false)
    (ironwood : select .ironwoodVerify = false) (orchardSig : select .orchardSignatures = false)
    (ironwoodSig : select .ironwoodSignatures = false) :
    p.jobs.filter (select ∘ Job.kind) = p.scope.prepared.jobs.filter (select ∘ Job.kind) := by
  have saplingFilter (jobs : List Job) :
      (jobs.filter (fun j => j.kind != .sapling)).filter (select ∘ Job.kind) = jobs.filter (select ∘ Job.kind) := by
    rw [List.filter_filter]
    congr 1
    funext j
    cases h : j.kind <;> simp [h, Function.comp_apply, sapling] <;> (intro _; rfl)
  have actionFilter (jobs : List Job) (localSapling : Bool) :
      (jobs.filter (fun j => (!localSapling || j.kind != .sapling) &&
        !MixedBlockValidation.coveredActionJob p.scope.prepared.era j)).filter (select ∘ Job.kind) =
        jobs.filter (select ∘ Job.kind) := by
    rw [List.filter_filter]
    congr 1
    funext j
    cases localSapling <;> cases h : j.kind <;>
      simp [h, Function.comp_apply, MixedBlockValidation.coveredActionJob, sapling, orchard, ironwood] <;>
      (intro _; rfl)
  have actionMap (jobs : List Job) :
      (jobs.map (MixedBlockValidation.residualActionJob p.scope.prepared.era)).filter (select ∘ Job.kind) =
        jobs.filter (select ∘ Job.kind) := by
    let rewriteJob := MixedBlockValidation.residualActionJob p.scope.prepared.era
    have unchanged (j : Job) :
        (if select (rewriteJob j).kind then [rewriteJob j] else []) =
          if select j.kind then [j] else [] := by
      cases active : p.scope.prepared.era.hasIronwood <;> cases h : j.kind <;>
        simp [rewriteJob, MixedBlockValidation.residualActionJob, active, h, orchard, ironwood, orchardSig, ironwoodSig]
    induction jobs with
    | nil => rfl
    | cons j js ih =>
      change ((rewriteJob j :: js.map rewriteJob).filter (select ∘ Job.kind)) =
        (j :: js).filter (select ∘ Job.kind)
      have join {α : Type} (f : α → Bool) (x : α) (xs : List α) :
          (x :: xs).filter f = (if f x then [x] else []) ++ xs.filter f := by
        cases h : f x <;> simp [List.filter_cons, h]
      rw [join, join, ih]
      exact congrArg (· ++ js.filter (select ∘ Job.kind)) (unchanged j)
  cases mode : p.authorization with
  | native => simp [Plan.jobs, mode, MixedBlockValidation.ReceiptMode.jobs]
  | localOnly =>
    simpa [Plan.jobs, mode, MixedBlockValidation.ReceiptMode.jobs,
      MixedBlockValidation.residualJobs, Prepared.residualSaplingJobs] using saplingFilter p.scope.prepared.jobs
  | actionFull localSapling =>
    simpa [Plan.jobs, mode, MixedBlockValidation.ReceiptMode.jobs] using
      actionFilter p.scope.prepared.jobs localSapling
  | actionLocal localSapling =>
    simp only [Plan.jobs, mode, MixedBlockValidation.ReceiptMode.jobs_actionLocal]
    cases localSapling <;> cases p.scope.prepared.era.hasIronwood <;>
      simp [actionMap, MixedBlockValidation.residualJobs, Prepared.residualSaplingJobs, saplingFilter]

inductive RecoveryPool where
  | sapling | orchard | ironwood

def RecoveryPool.kind : RecoveryPool → JobKind
  | .sapling => .coinbaseRecovery
  | .orchard => .orchardCoinbaseRecovery
  | .ironwood => .ironwoodCoinbaseRecovery

def RecoveryPool.outputs (pool : RecoveryPool) (completion : Completion) : List RecoveredOutput :=
  match pool with
  | .sapling => completion.recovered
  | .orchard => completion.orchardRecovered
  | .ironwood => completion.ironwoodRecovered

private def recoveries (pool : RecoveryPool) (jobs : List Job) (receipts : List Receipt) : List RecoveredOutput :=
  (((jobs.zip receipts).find? fun pair => decide (pair.1.kind = pool.kind)).map
    fun pair => pair.2.recoveredOutputs).getD []

/-- The selected summary in the existing completion rules is precisely the
summary of the first matching row in the ordered job/receipt fold. -/
private theorem fold_recovery {prepared jobs receipts sigops completion}
    (fold : SourceReceiptCompletion prepared jobs receipts sigops completion) (pool : RecoveryPool) :
    pool.outputs completion = recoveries pool jobs receipts := by
  induction jobs generalizing receipts sigops completion with
  | nil =>
    cases receipts with
    | nil => cases fold; cases pool <;> rfl
    | cons => cases fold
  | cons j js ih =>
    cases receipts with
    | nil => cases fold
    | cons r rs =>
      obtain ⟨_, tail, later, effect⟩ := fold
      cases pool <;> cases kind : j.kind <;>
        simp only [kind] at effect <;>
        simp [recoveries, kind, RecoveryPool.kind] <;>
        first
        | subst completion; rfl
        | obtain ⟨_, _, _, _, rfl⟩ := effect
          simpa [RecoveryPool.outputs, RecoveryPool.kind, recoveries] using ih later
        | obtain ⟨_, _, rfl⟩ := effect
          simpa [RecoveryPool.outputs, RecoveryPool.kind, recoveries] using ih later
        | subst completion
          simpa [RecoveryPool.outputs, RecoveryPool.kind, recoveries] using ih later

private theorem unique_recovery {pool jobs receipts job row} {i : Nat}
    (only : jobs.filter (fun j => decide (j.kind = pool.kind)) = [job])
    (atJob : jobs[i]? = some job) (atRow : receipts[i]? = some row) :
    recoveries pool jobs receipts = row.recoveredOutputs := by
  induction jobs generalizing i receipts with
  | nil => simp at atJob
  | cons j js ih =>
    cases receipts with
    | nil => simp at atRow
    | cons r rs =>
      by_cases kind : j.kind = pool.kind
      · have first : j = job ∧ js.filter (fun j => decide (j.kind = pool.kind)) = [] := by
          simpa [List.filter_cons, kind] using only
        cases i with
        | zero =>
          cases Option.some.inj atRow
          simp [recoveries, kind]
        | succ i =>
          have tail := List.mem_of_getElem? (show js[i]? = some job from atJob)
          have inFilter : job ∈ js.filter (fun j => decide (j.kind = pool.kind)) :=
            List.mem_filter.mpr ⟨tail, by simp [← first.1, kind]⟩
          rw [first.2] at inFilter
          cases inFilter
      · cases i with
        | zero =>
          cases Option.some.inj atJob
          have mem : job ∈ js.filter (fun j => decide (j.kind = pool.kind)) := by
            rw [show (js.filter (fun j => decide (j.kind = pool.kind))) = [job] by
              simpa [List.filter_cons, kind] using only]
            simp
          exact (kind (of_decide_eq_true (List.mem_filter.mp mem).2)).elim
        | succ i =>
          simpa [recoveries, kind] using ih (by simpa [List.filter_cons, kind] using only) atJob atRow

/-- Read the summary from the exact folded local occurrence; no externally
supplied opening, plaintext, or aggregate verdict is an input. -/
theorem recovered_from_slot {p : Plan} {packet : Materialized p} {rows residual completion}
    (aligned : Aligned packet.produced.slots residual rows)
    (fold : SourceReceiptCompletion p.scope.prepared p.jobs rows 0 completion)
    (pool : RecoveryPool) {i : Nat} {job : Job} {slot : Slot} {value : LocalResult}
    (atJob : p.jobs[i]? = some job)
    (atSlot : packet.produced.slots[i]? = some slot)
    (owned : slot.localResult = some value)
    (only : p.scope.prepared.jobs.filter (fun j => decide (j.kind = pool.kind)) = [job]) :
    pool.outputs completion = value.receipt.recoveredOutputs := by
  rw [fold_recovery fold]
  apply unique_recovery _ atJob (aligned.localAt atSlot owned)
  rw [show (fun j : Job => decide (j.kind = pool.kind)) = ((fun k => decide (k = pool.kind)) ∘ Job.kind) by rfl]
  rw [p.filterState] <;> first | exact only | cases pool <;> decide

end Zcash.Validation.Historical.LocalState
