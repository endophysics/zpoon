import Zcash.Runtime.NU8SelectionSessionLocal
import Zcash.Runtime.NU8SourceHistoricalStartup

namespace Zcash.Runtime.NU8Capacity.Selection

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
