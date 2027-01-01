module

public import Zcash.Runtime.NU8HistoricalAttemptCapacity
public import Zcash.Validation.Historical.ActionFailureOrder
import all Zcash.Runtime.NU8HistoricalAttemptCapacity
import all Zcash.Runtime.Historical.BranchRuntime
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.SourceHistorical

open Zcash.Experimental.NU8 Acceptance
open Zcash.Runtime.Historical
open Zcash.Chain.Historical Zcash.Validation.Historical Zcash.Primitives.Historical
open Ironwood.LocalAuthorization

/-- A pointwise correspondence output at the original ordinal. The concrete
    leaf proves this from its independent proof/signature source predicate. -/
def ActionTarget (check : Zcash.Primitives.Ironwood.Input → Verdict) (scope : MixedBlockValidation.Prepared)
    (job : Job) (why : Error) : Prop :=
  ∃ (site : ActionAuthorization.Occurrence) (raw : ByteArray), site.job = job ∧
    site.Original scope.prepared scope.commitments.projection raw ∧ checkOccurrence check true site = .error why

/-- The selected historical route first prepares the original bytes at the
    real parent and admits the Sprout prefix. Its Action rejection uses the
    common historical source judgment, not a second NU8 interpretation. -/
structure ActionRefusal (m : Meaning) (c : Branch.Controller) (x : Branch.Candidate)
    (check : Zcash.Primitives.Ironwood.Input → Verdict) (scope : MixedBlockValidation.Prepared)
    (negative : Job → Error → Prop) (why : Error) : Prop where
  input : HistoricalPrepare.Inputs m.sha c.active.state
    ⟨x.source.raw,0,x.source.raw.size⟩ x.source.receivedAt scope
  sprout : ∃ ready, MixedBlockValidation.prepareSprout scope = .ok ready
  source : ∃ job, SourceFailureOrder.Reached (SiteSource check true scope) negative (jobs scope true) job why
  target : ∀ {job error}, negative job error → ActionTarget check scope job error

theorem ActionRefusal.runFor {m c x check scope negative why}
    (source : ActionRefusal m c x check scope negative why) :
    runFor true check scope = .error why := by
  apply runFor_error _ source.source
  intro job error bad scheduled
  obtain ⟨site,raw,rfl,original,refused⟩ := source.target bad
  exact checkSite_occurrence_error original scheduled refused

set_option maxHeartbeats 800000 in
/-- Stop at the actual full-local preauthorization, before residual receipt
    production. Only the issuer allocation and the preparation bound are
    needed in addition to the selected source and admitted profile. -/
theorem ActionRefusal.attempt {m p config c x check scope negative why live s limit}
    (source : ActionRefusal m c x check scope negative why)
    (mode : HistoricalLocalMode m p config ⟨.fullLocal,check⟩)
    (supported : config.supportsEra scope.prepared.era = true)
    (allocate : HistoricalLocalBackendTurns p live s)
    (bounds : ∀ plan, MixedBlockProjection.planExact ⟨x.source.raw,0,x.source.raw.size⟩ = .ok plan →
      MixedBlockCommitments.Staged.ResourceBound plan)
    (room : c.generation < limit) :
    At (BranchProbe.attemptWith p limit id true (some ⟨.fullLocal,check⟩) c x) s
      (fun r t => live t ∧ r = .error (.localAction why)) := by
  have selected : p.execution.isSome = true := by simp [mode.execution]
  obtain ⟨b,w,host,_,alive⟩ := allocate.run .fullLocal
  have prepared : HistoricalPrepareService m b c x w live scope :=
    .ofLocal source.input bounds (.ofBackend mode.sha selected mode.concrete host)
  obtain ⟨_,u,preparing,rfl,hu⟩ := prepared.run alive
  have original := MixedBlockValidation.prepare_success_source _ _ _ _ _ _ prepared.source
  have applicable : p.rejectsNextEra c.active.state = false := by
    have next : MixedBlockValidation.selectNextPolicy c.active.state = .ok scope.selected := by
      simp [MixedBlockValidation.selectNextPolicy, original.selectedPolicy]
    have era : scope.selected.era = scope.prepared.era :=
      (congrArg (·.era) original.effectivePolicy).symm
    simp [BranchProbe.Providers.rejectsNextEra,mode.execution,next,era,supported]
  obtain ⟨sprout,ready⟩ := source.sprout
  have preauthorization : Ironwood.preauthorize check .fullLocal scope = .error why := by
    unfold Ironwood.preauthorize
    split
    · rename_i actual ran
      cases Except.error.inj (ran.symm.trans source.runFor)
      rfl
    · rename_i actual ran
      rw [source.runFor] at ran
      cases ran
  have checked : (Branch.validateLocalProofsM check .fullLocal p.localSapling b p.script true c x).run w =
      .ok (.ok (.error (.localAction why))) u := by
    unfold Branch.validateLocalProofsM
    apply transportRun preparing
    simp only [↓reduceIte,ready,Functor.map,Except.map,preauthorization]
    rfl
  refine ⟨_,u,?_,hu,rfl⟩
  unfold BranchProbe.attemptWith
  simp only [Nat.not_le_of_lt room,applicable,Bool.false_eq_true,↓reduceIte,Option.map_some,Option.getD_some,id_eq]
  refine bind_run (a := .error (.error (.localAction why))) (t := u) ?_ rfl
  exact historicalTryOk (bind_run host (bind_run checked rfl))

end Zcash.Runtime.NU8Capacity.SourceHistorical
