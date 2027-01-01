import Zcash.Runtime.NU8SelectionSessionLocal
import Zcash.Runtime.NU8SelectionSessionRecorded
import Zcash.Runtime.NU8SourceHistoricalStartup

namespace Zcash.Runtime.NU8Capacity.Selection

open Zcash.Experimental.NU8 Acceptance
open Zcash.Runtime.Historical NU8BatchPublication NU8MonetaryPublication

/-- The owner-backed form derives the retained source history and the
real recorded prefix at the same returned book and world. Strict audit
does not reset earlier conditional work or refund a stopped suffix. -/
theorem selector_worker_local_recorded_source_session
    {options : NU8Acceptance.WorkerOptions} {paths : NU8Acceptance.WorkerPaths}
    {height s m lines startup profileBytes raw} {live : World → Prop}
    (opening : WorkerOpening options startup profileBytes raw (some height) live)
    (history : opening.Prefix m lines paths)
    (services : SelectorWorkerServices opening paths s)
    (recipes : SourcePlan) (deterministic : Prop) (commands : List SelectorInput)
    (host : ∀ setup replay, opening.Replayed m lines setup replay →
      ∀ session batch modern stream t, services.opened session batch modern stream t →
      let initial := selectorInitial replay session batch
      At (selectorStartupReport replay initial setup.providers) t (fun _ => services.opened session batch modern stream) ∧
      ∀ u, services.opened session batch modern stream u → At (IO.mkRef initial) u (fun installed z =>
        ∃ (d : Deployment) (localSession : LocalSelectorSession setup.providers modern options.authorization.action
          replay installed stream m recipes deterministic d.Paid startup.config),
          localSession.ready commands 1 initial z ∧ d.handle.session = session ∧ batch = some d.handle ∧
          RecordedRoot d options.authorization.action m replay.controller.active ∧
          Nonempty (SelectorOwnerServices d m setup.providers modern options.authorization.action replay installed stream))) :
    At (NU8Selection.runWorker options paths height id (fun _ => none)) s (fun returned _ =>
      ∃ (setup : NU8Prefix.ReplaySetup) (replay : NU8Prefix.Replay) (modern : NU8Acceptance.Providers)
        (installed : IO.Ref NU8Selection.Session) (stream : Frames.Reader) (d : Deployment)
        (enter exit : World) (publications : List Publication) (trace : List RecordedCommand)
        (charges : List NU8BatchOwner.Charge),
        opening.Replayed m lines setup replay ∧
        SelectorSessionRun setup.providers modern options.authorization.action replay installed stream commands 1
          (selectorInitial replay d.handle.session (some d.handle)) enter returned exit
          (selectorSourceObservations m recipes replay.controller.active d.Paid) ∧
        SelectorHistory m recipes replay.controller.active d.Paid returned.book ∧
        RecordedPrefix d m replay.controller.active options.authorization.action setup.providers none
          returned.book publications enter exit trace ∧ RecordedPrefixCharges d options.authorization.action trace charges ∧
        (d.lock.state enter).Charges (d.lock.state exit) charges) := by
  apply selector_worker_local_complete opening history services
  intro setup replay checked session batch modern stream t started
  obtain ⟨printed,allocate⟩ := host setup replay checked session batch modern stream t started
  refine ⟨printed,?_⟩
  intro u hu
  refine (allocate u hu).weaken ?_
  intro installed enter handoff
  obtain ⟨d,localSession,initial,sameSession,sameOwner,root,⟨ownerServices⟩⟩ := handoff
  subst session batch
  have cut := SelectorHistory.started recipes d.Paid d.handle.session ⟨.missing,0,none⟩ checked.2.1
  obtain ⟨final,exit,observed,source⟩ := localSession.run checked.1.1 initial cut
  have prior : RecordedPrefix d m replay.controller.active options.authorization.action setup.providers none
      (selectorInitial replay d.handle.session (some d.handle)).book [] enter enter [] :=
    .start ⟨.missing,0,none⟩ rfl root
  obtain ⟨pubs,trace,charges,recorded,charged,debited⟩ := observed.recorded_charges ownerServices prior
  exact observed.frames
    ⟨setup,replay,modern,installed,stream,d,enter,exit,pubs,trace,charges,checked,observed,source,recorded,charged,debited⟩

/-- Pin the selector profile to the historical setup and the actual
modern provider allocation. The worker's optional supervision argument
does not select a second tree implementation in local mode. -/
theorem LocalSelectorProfile.fromStartup {startup sdk sapling phgr groth profileBytes raw overlay cut live paths residual
    workers frames batchOptions monitor batch command deadline limits old s t setup modern attempts memo lines}
    {opening : WorkerOpening
      (NU8Acceptance.localWorkerOptions startup Zcash.Validation.Historical.Ironwood.LocalDecision.check
        workers frames batchOptions overlay) startup profileBytes raw cut live}
    (source : SourceHistorical.StartupPrefix opening (NU8SourceSupply.concreteMeaning sapling residual)
      lines paths sdk sapling phgr groth)
    (historical : opening.Established setup)
    (made : NU8Acceptance.setupProviders
      (NU8Acceptance.localWorkerOptions startup Zcash.Validation.Historical.Ironwood.LocalDecision.check
        workers frames batchOptions overlay) paths setup.providers.localSapling monitor batch command deadline limits old s =
        .ok modern t) :
    ∃ _ : LocalSelectorProfile (NU8SourceSupply.concreteMeaning sapling residual)
      ⟨setup.providers,modern,some Zcash.Validation.Historical.Ironwood.LocalDecision.check,attempts,memo⟩,
      modern.workers = workers ∧ modern.batch = batch := by
  have pins := source.selected setup historical
  rw [pins.sapling] at made
  obtain ⟨profile,same,workersEq,ownerEq,_⟩ := NU8SourceSupply.LocalProfile.installed made
  let e : Endpoint := ⟨setup.providers,modern,some Zcash.Validation.Historical.Ironwood.LocalDecision.check,attempts,memo⟩
  have matched : SourceHistorical.LocalProfile (NU8SourceSupply.concreteMeaning profile.keys residual)
      setup.providers sdk sapling phgr groth := by
    rw [same]
    exact pins
  have selected : LocalSelectorProfile (NU8SourceSupply.concreteMeaning profile.keys residual) e :=
    LocalSelectorProfile.concrete (e := e) profile matched rfl
  exact ⟨same ▸ selected,workersEq,ownerEq⟩

/-- The selected finite worker starts from the original historical source
stream. Its historical replay services are derived, not supplied as an
already working `WorkerOpening.Prefix`. -/
abbrev selector_worker_original_source_session {options paths height m lines startup profileBytes raw live
    sdk sapling phgr groth} {s : World}
    (opening : WorkerOpening options startup profileBytes raw (some height) live)
    (source : SourceHistorical.StartupPrefix opening m lines paths sdk sapling phgr groth) :=
  selector_worker_local_source_session (s := s) opening source.prefix

/-- The original startup composition with the real live owner and the
bound cumulative debit history of the finite retained session. -/
abbrev selector_worker_original_recorded_source_session {options paths height m lines startup profileBytes raw live
    sdk sapling phgr groth} {s : World}
    (opening : WorkerOpening options startup profileBytes raw (some height) live)
    (source : SourceHistorical.StartupPrefix opening m lines paths sdk sapling phgr groth) :=
  selector_worker_local_recorded_source_session (s := s) opening source.prefix

end Zcash.Runtime.NU8Capacity.Selection
