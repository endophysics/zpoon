module

public import Zcash.Runtime.Historical.WorkerCompletionLocalAuthorizationSource
public import Zcash.Validation.Historical.SourceFailureOrder
import all Zcash.Runtime.Historical.WorkerCompletionLocalAuthorizationSource
import all Zcash.Validation.Historical.Ironwood.LocalAuthorization

public section

namespace Zcash.Validation.Historical.Ironwood.LocalAuthorization

open Zcash.Primitives.Historical ActionAuthorization

set_option backward.isDefEq.respectTransparency false in
/-- The selected checker consumes the same occurrence established by the
original wire relation, also when the local check returns an error. -/
theorem checkSite_occurrence_error {check full scope raw source error}
    (original : source.Original scope.prepared scope.commitments.projection raw)
    (scheduled : source.job ∈ scope.prepared.jobs)
    (ran : checkOccurrence check full source = .error error) :
    checkSite check full scope source.job scheduled = .error error := by
  obtain ⟨j, pool, revision, tx, component, tail⟩ := source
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
    · rename_i absent; rw [found] at absent; cases absent
    · rename_i view seen
      have eq := Option.some.inj (seen.symm.trans found)
      subst view
      simp only [modern]
      split
      · rename_i absent; rw [region] at absent; cases absent
      · rename_i reg foundReg
        have eq := Option.some.inj (foundReg.symm.trans region)
        subst reg
        split
        · rename_i absent; rw [tailAt] at absent; cases absent
        · rename_i auth foundAuth
          have eq := Option.some.inj (foundAuth.symm.trans tailAt)
          subst auth
          split
          · rename_i absent; rw [policy] at absent; cases absent
          · rename_i rev foundRev
            have eq := Option.some.inj (foundRev.symm.trans policy)
            subst rev
            simp [ran]

/-- Keep the actual `collect` order, without imposing any source predicate on
unreached suffix entries. The target's own refusal proof is abstract here. -/
theorem runFor_error {check full scope error} {negative : Job → Error → Prop}
    (target : ∀ {job error}, negative job error → ∀ scheduled : job ∈ scope.prepared.jobs,
      checkSite check full scope job scheduled = .error error)
    (source : ∃ job, SourceFailureOrder.Reached (SiteSource check full scope) negative (jobs scope full) job error) :
    runFor full check scope = .error error := by
  obtain ⟨job, before, after, split, earlier, bad⟩ := source
  have go (prior : List Job) (positive : ∀ j ∈ prior, SiteSource check full scope j)
      (listed : ∀ j ∈ prior ++ job :: after, j ∈ scope.prepared.jobs) :
      collect check full scope (prior ++ job :: after) listed = .error error := by
    induction prior with
    | nil => simp [collect, target bad (listed job (by simp)), bind, Except.bind]
    | cons j rest ih =>
      obtain ⟨site, checked⟩ := (positive j List.mem_cons_self).complete (listed j (by simp))
      have later := ih (fun k mem => positive k (List.mem_cons_of_mem _ mem))
        (fun k mem => listed k (List.mem_cons_of_mem _ mem))
      simp [collect, checked, later, bind, Except.bind]
  have failed (schedule : List Job) (listed : ∀ j ∈ schedule, j ∈ scope.prepared.jobs)
      (same : schedule = before ++ job :: after) : collect check full scope schedule listed = .error error := by
    subst schedule
    exact go before earlier listed
  simp [runFor, failed _ _ split, Except.map]

end Zcash.Validation.Historical.Ironwood.LocalAuthorization
