module

public import Zcash.Validation.Historical.SaplingGroth16.SourceFailure
public import Zcash.Validation.Historical.SourceFailureOrder
public import Zcash.Runtime.Historical.WorkerCompletionLocalAuthorizationSource
public import Zcash.Chain.Historical.SelectionExec
import all Zcash.Validation.Historical.SaplingGroth16.Local
import all Zcash.Runtime.Historical.WorkerCompletionLocalAuthorizationSource

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Chain.Historical.Branch (localSaplingFailure)
open Zcash.Chain.Historical.Selection (classify)

/-- Prior original sites supply independent signature and proof equations,
not an assumed successful local inventory for the disputed candidate. -/
def SiteValid (keys : Keys) (scope : MixedBlockValidation.Prepared) (job : Job) : Prop :=
  (∃ (site : SaplingV4.Occurrence) (raw : ByteArray), site.job = job ∧
    site.Original scope.prepared scope.commitments.projection raw ∧ LegacySource keys site) ∨
  (∃ (site : SaplingAuthorization.Occurrence) (raw : ByteArray), site.job = job ∧
    site.Original scope.prepared scope.commitments.projection raw ∧
    SaplingV4.candidate scope.commitments.projection job = none ∧ ModernSource keys site)

/-- The selected original V4 or modern Sapling occurrence, retaining its
distinct contextual field, signature, and proof interpretations. -/
inductive SiteRefusal (keys : Keys) (scope : MixedBlockValidation.Prepared) (job : Job) :
    InventoryError Groth16.CheckError → Prop where
  | legacy {site : SaplingV4.Occurrence} {raw error} : site.job = job →
      site.Original scope.prepared scope.commitments.projection raw →
      LegacyRefusal keys site error → SiteRefusal keys scope job error
  | modern {site : SaplingAuthorization.Occurrence} {raw error} : site.job = job →
      site.Original scope.prepared scope.commitments.projection raw →
      SaplingV4.candidate scope.commitments.projection job = none →
      ModernRefusal keys site error → SiteRefusal keys scope job error

private theorem modern_skip {scope : MixedBlockValidation.Prepared} {job}
    (absent : SaplingV4.candidate scope.commitments.projection job = none) :
    SaplingV4.select scope.prepared scope.commitments.projection job = none := by
  simp [SaplingV4.select, absent, bind, Option.bind]

private theorem SiteRefusal.check {keys scope job error} (source : SiteRefusal keys scope job error) :
    checkSite keys scope job = .error (.authorization job error) := by
  cases source with
  | legacy same original refused =>
    subst job
    have selected := original.toSelected.selected
    have bad := refused.run
    unfold checkSite
    split
    · rename_i actual found
      cases Option.some.inj (found.symm.trans selected)
      simp [bad, Except.mapError, bind, Except.bind]
    · rename_i miss; rw [selected] at miss; cases miss
  | modern same original absent refused =>
    subst job
    have skip := modern_skip absent
    have selected := original.selected
    have bad := refused.run
    unfold checkSite
    split
    · rename_i hit; rw [skip] at hit; cases hit
    · split
      · rename_i hit; rw [selected] at hit; cases hit
      · rename_i actual found
        cases Option.some.inj (found.symm.trans selected)
        simp [bad, Except.mapError, bind, Except.bind]

private theorem SiteValid.check {keys scope job} (source : SiteValid keys scope job) :
    ∃ checked, checkSite keys scope job = .ok checked := by
  rcases source with ⟨site, _, rfl, original, valid⟩ | ⟨site, _, rfl, original, absent, valid⟩
  · have selected := original.toSelected.selected
    obtain ⟨_, checked⟩ := valid.complete original
    unfold checkSite
    split
    · rename_i actual found
      cases Option.some.inj (found.symm.trans selected)
      simp [checked, Except.mapError, bind, Except.bind, pure, Except.pure]
    · rename_i miss; rw [selected] at miss; cases miss
  · have skip := modern_skip absent
    have selected := original.selected
    obtain ⟨_, checked⟩ := valid.complete
    unfold checkSite
    split
    · rename_i hit; rw [skip] at hit; cases hit
    · split
      · rename_i hit; rw [selected] at hit; cases hit
      · rename_i actual found
        cases Option.some.inj (found.symm.trans selected)
        simp [checked, Except.mapError, bind, Except.bind, pure, Except.pure]

def ReachedRefusal (keys : Keys) (scope : MixedBlockValidation.Prepared) (job : Job)
    (error : InventoryError Groth16.CheckError) : Prop :=
  SourceFailureOrder.Reached (SiteValid keys scope) (SiteRefusal keys scope)
    (scope.prepared.jobs.filter fun j => j.kind == .sapling) job error

theorem ReachedRefusal.checkLocal {keys scope job error} (source : ReachedRefusal keys scope job error) :
    SaplingGroth16.checkLocal keys scope = .error (.authorization job error) := by
  obtain ⟨before, after, ordered, earlier, bad⟩ := source
  have run (prior : List Job) (positive : ∀ j ∈ prior, SiteValid keys scope j) :
      checkJobs keys scope (prior ++ job :: after) = .error (.authorization job error) := by
    induction prior with
    | nil => simp [checkJobs, bad.check, bind, Except.bind]
    | cons j rest ih =>
      obtain ⟨_, checked⟩ := (positive j List.mem_cons_self).check
      have next := ih (fun row mem => positive row (List.mem_cons_of_mem _ mem))
      simp [checkJobs, checked, next, bind, Except.bind]
  have stopped := run before earlier
  rw [← ordered] at stopped
  simp only [SaplingGroth16.checkLocal, bind, Except.bind, stopped]

theorem ReachedRefusal.consensus {keys scope job error} (source : ReachedRefusal keys scope job error) :
    classify (localSaplingFailure (.authorization (.authorization job error))) = .rejected := by
  obtain ⟨_, _, _, _, bad⟩ := source
  cases bad with
  | legacy _ _ failed =>
    cases failed with
    | spend | binding => rfl
    | spendProof _ _ _ _ proof | outputProof _ _ _ _ _ proof =>
      rcases proof.consensus with ⟨_, rfl⟩ | rfl <;> rfl
  | modern _ _ _ failed =>
    cases failed with
    | spend | binding => rfl
    | spendProof _ proof | outputProof _ _ proof =>
      rcases proof.consensus with ⟨_, rfl⟩ | rfl <;> rfl

end Zcash.Validation.Historical.SaplingGroth16
