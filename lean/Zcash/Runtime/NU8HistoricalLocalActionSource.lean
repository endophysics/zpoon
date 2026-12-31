module

import all Zcash.Validation.Historical.Ironwood.LocalAuthorization
import all Zcash.Validation.Historical.Ironwood.LocalFinish
import all Zcash.Validation.Historical.RedPallas.PlanCheck
public import Zcash.Validation.Historical.Ironwood.LocalFinish
public import Zcash.Validation.Historical.ActionAuthorizationProofs
public import Zcash.Validation.Historical.Pallas.Realization

@[expose] public section

namespace Zcash.Validation.Historical.Ironwood.LocalAuthorization

open Zcash.Primitives Zcash.Primitives.Ironwood Zcash.Primitives.Historical
open ActionAuthorization

/-- The selected proof primitive and independent RedPallas equation at each
original signature site. The full route needs all signatures, not merely the
aggregate proof verdict; proof-only and compare retain their residual roles. -/
structure SiteSource (check : Input → Verdict) (full : Bool) (scope : MixedBlockValidation.Prepared)
    (job : Job) : Prop where
  original : ∃ (source : Occurrence) (raw : ByteArray), source.job = job ∧
    source.Original scope.prepared scope.commitments.projection raw ∧ PlanDomain source ∧
    ∀ plan, SourcePlan Zcash.Primitives.Pallas.group Blake2b256.hash source plan →
      check (input source plan) = .accepted ∧
      (full = true →
        (∀ a ∈ plan.actions, Primitives.RedPallas.verify .spendAuth a.inputs.rk.representation.toWireBytes
          plan.message.val (a.signature.extract source.transaction.bytes) = true) ∧
        Primitives.RedPallas.verify .binding plan.bindingKey.representation.toWireBytes
          plan.message.val source.bindingSignature = true)

def Source (check : Input → Verdict) (full : Bool) (scope : MixedBlockValidation.Prepared) : Prop :=
  ∀ job ∈ jobs scope full, SiteSource check full scope job

private theorem spendSignatures {plan : Plan} {source : Occurrence} {rows : List ActionUse} (i : Nat)
    (meaning : ∀ a ∈ rows, Primitives.RedPallas.verify .spendAuth a.inputs.rk.representation.toWireBytes
      plan.message.val (a.signature.extract source.transaction.bytes) = true) :
    RedPallas.verifySpends (fun _ => plan.message.val) (fun i _ => i) (·.inputs.rk.representation)
      (fun a : ActionUse => a.signature.extract source.transaction.bytes) i rows = .ok () := by
  induction rows generalizing i with
  | nil => rfl
  | cons a rest ih =>
    simpa [RedPallas.verifySpends, meaning a (by simp)] using ih (i + 1) (fun a mem => meaning a (by simp [mem]))

set_option backward.isDefEq.respectTransparency false in
private theorem SiteSource.complete {check full scope job} (source : SiteSource check full scope job)
    (scheduled : job ∈ scope.prepared.jobs) :
    ∃ checked, checkSite check full scope job scheduled = .ok checked := by
  obtain ⟨site, raw, rfl, original, domain, meaning⟩ := source.original
  obtain ⟨plan, built, planSource⟩ := buildPlan_complete Primitives.Pallas.group Blake2b256.hash
    original.wire domain Zcash.Validation.Historical.Pallas.faithful
  obtain ⟨proof, signatures⟩ := meaning plan.val planSource
  have signed : full = true → RedPallas.verifyResolvedPlan site.bundle plan.val = .ok () := by
    intro enabled
    obtain ⟨spends, binding⟩ := signatures enabled
    have bindOk := binding
    change Primitives.RedPallas.verify .binding _ _ (site.bundle.bindingSignature) = true at bindOk
    have spent := spendSignatures (plan := plan.val) (source := site) 0 spends
    change RedPallas.verifySpends (fun _ => plan.val.message.val) (fun i _ => i) (·.inputs.rk.representation)
      (fun a : ActionUse => a.signature.extract site.bundle.transaction.bytes) 0 plan.val.actions = .ok () at spent
    simp only [RedPallas.verifyResolvedPlan, RedPallas.verifyBinding, spent, bindOk, bind, Except.bind, ↓reduceIte]
  have exactProof : check (resolvedInput site.bundle plan.val) = .accepted := proof
  have resolve : ∃ checked, checkResolved check (if full then .full else .proofOnly) site.bundle plan.val
      (resolvedInput site.bundle plan.val) rfl = .ok checked := by
    cases full
    case false =>
      change ∃ checked, checkResolved check .proofOnly site.bundle plan.val
        (resolvedInput site.bundle plan.val) rfl = .ok checked
      unfold checkResolved
      split
      · rename_i rejected; rw [exactProof] at rejected; cases rejected
      · rename_i rejected; rw [exactProof] at rejected; cases rejected
      · exact ⟨_, rfl⟩
    case true =>
      change ∃ checked, checkResolved check .full site.bundle plan.val
        (resolvedInput site.bundle plan.val) rfl = .ok checked
      unfold checkResolved
      split
      · rename_i rejected; rw [exactProof] at rejected; cases rejected
      · rename_i rejected; rw [exactProof] at rejected; cases rejected
      · change ∃ checked,
          (match verified : RedPallas.verifyResolvedPlan site.bundle plan.val with
          | .error failure => Except.error (ResolvedError.signature failure)
          | .ok () => Except.ok (⟨⟨exactProof, fun _ => verified,
              fun _ => (RedPallas.verifyResolvedPlan_ok verified).2⟩⟩ :
                PLift (ResolvedCheck check .full site.bundle plan.val))) = .ok checked
        split
        · rename_i e rejected; rw [signed rfl] at rejected; cases rejected
        · exact ⟨_, rfl⟩
  have passed : ∃ checked, checkOccurrence check full site = .ok checked := by
    unfold checkOccurrence
    split
    · rename_i e returned
      rw [built] at returned
      cases returned
    · rename_i actual returned
      have eq := Except.ok.inj (returned.symm.trans built)
      subst actual
      obtain ⟨answer, done⟩ := resolve
      change checkResolved check (if full then .full else .proofOnly) site.bundle plan.val
        (input site plan.val) rfl = .ok answer at done
      rw [done]
      exact ⟨_, rfl⟩
  obtain ⟨out, ran⟩ := passed
  obtain ⟨j, pool, revision, tx, component, tail⟩ := site
  have select := original.selected
  have kind : j.kind = pool.jobKind := select.kind
  have poolAt : jobPool j = some ⟨pool, kind⟩ := by
    cases j
    cases pool
    all_goals
      dsimp only at kind
      subst_vars
      rfl
  cases pool <;> cases tx
  all_goals
    unfold checkSite
    have region := select.region
    have tailAt := select.tail
    have policy := select.revision
    have found := original.original
    simp only [TxView.supported] at found
    simp only [poolAt, bind, Except.bind]
    split
    · rename_i absent
      rw [found] at absent
      cases absent
    · rename_i view seen
      have eq := Option.some.inj (seen.symm.trans found)
      subst view
      simp only [modern]
      split
      · rename_i absent
        rw [region] at absent
        cases absent
      · rename_i reg foundReg
        have eq := Option.some.inj (foundReg.symm.trans region)
        subst reg
        split
        · rename_i absent
          rw [tailAt] at absent
          cases absent
        · rename_i auth foundAuth
          have eq := Option.some.inj (foundAuth.symm.trans tailAt)
          subst auth
          split
          · rename_i absent
            rw [policy] at absent
            cases absent
          · rename_i rev foundRev
            have eq := Option.some.inj (foundRev.symm.trans policy)
            subst rev
            simp only [ran, pure, Except.pure]
            exact ⟨_, rfl⟩

/-- The local Action gate lowers the exact source occurrence of each selected
job, in preparation order. No successful inventory is supplied. -/
theorem Source.complete {check full scope} (source : Source check full scope) :
    ∃ inventory, runFor full check scope = .ok inventory := by
  have go (jobs : List Job) (scheduled : ∀ job ∈ jobs, job ∈ scope.prepared.jobs)
      (occurrences : ∀ job ∈ jobs, SiteSource check full scope job) :
      ∃ output, collect check full scope jobs scheduled = .ok output := by
    induction jobs with
    | nil => exact ⟨_, rfl⟩
    | cons j js ih =>
      obtain ⟨first, consumed⟩ := (occurrences j (by simp)).complete (scheduled j (by simp))
      obtain ⟨rest, tail⟩ := ih (fun job mem => scheduled job (by simp [mem])) (fun job mem => occurrences job (by simp [mem]))
      simp only [collect, consumed, tail, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl⟩
  obtain ⟨out, built⟩ := go (jobs scope full) (fun _ mem => (List.mem_filter.mp mem).1) source
  exact ⟨⟨out.val, full, out.property.1⟩, by simp [runFor, built, Except.map]⟩

end Zcash.Validation.Historical.Ironwood.LocalAuthorization
