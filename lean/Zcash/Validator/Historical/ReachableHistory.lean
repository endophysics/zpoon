import Zcash.Validator.Historical.FacadeSession
import Zcash.Runtime.Historical.LocalReachableHistory

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical.BranchProbe Zcash.Runtime.Historical.BranchProbe.LocalSource
open Zcash.Validation.Historical Zcash.Validation.Historical.CheckedHistory
open Zcash.Primitives.Blake2b256 (hash)

/-- Canonical genesis starts before every positive-height history window. -/
private theorem genesisHistory {profile raw root} (genesis : LocalHeader.GenesisSource profile raw root) :
    HistoryOf hash [] root := by
  obtain ⟨_, _, _, _, _, origin, _⟩ := genesis.original
  have height := origin.2.1
  have absent : root.history = none := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, noHistory, _⟩ := origin.2.2.2.2.2.2.2
    exact noHistory
  refine ⟨height.symm, by simp [Chronological], ?_⟩
  rw [height]
  cases active : sourceWindowAt root.profile.consensus 0 with
  | none => exact absent
  | some window =>
    have bounds := sourceWindowAt_bounds active
    omega

/-- Interpret the cache along the actual retained path from canonical
opening. This applies to checked candidates as well as installed and freshly
replayed paths: the checked records already fix the startup's concrete local
interpretation and the original source bytes. -/
theorem CheckedPath.historyOf {sdk p root path profile raw} (checked : CheckedPath sdk p root path)
    (genesis : LocalHeader.GenesisSource profile raw root) : HistoryOf hash (occurrences path) path.state := by
  have history := Suffix.localStateHistory (p := WorkerLocalExecution.interpretations) checked.source.records
    (fun e mem => (checked.observed e (List.mem_reverse.mp mem)).2) (genesisHistory genesis)
  simpa only [occurrences, List.nil_append, WorkerLocalExecution.interpretations] using history

/-- Both the retained and next history geometry use this exact chronology.
The next candidate need not have succeeded: its contribution is bounded at
original preparation and the existing retained cache supplies the only
aggregate (32-bit persistent index) bound. -/
theorem CheckedPath.historyGeometry {sdk p root path profile raw input} (checked : CheckedPath sdk p root path)
    (genesis : LocalHeader.GenesisSource profile raw root) : HistoryGeometry path.state input (occurrences path) := by
  apply historyGeometry_of_chronology (checked.historyOf genesis)
  intro occurrence member
  obtain ⟨edge, recorded, rfl⟩ := List.mem_map.mp member
  exact (checked.observed edge (List.mem_reverse.mp recorded)).2.original.admission.shape.2.2.1

/-- Parent input for checked local history readback, with no supplied
`HistoryReadDomain`, node representability, or next cache success witness. -/
theorem CheckedPath.historyReadDomain {sdk p root path profile raw input} (checked : CheckedPath sdk p root path)
    (genesis : LocalHeader.GenesisSource profile raw root) : HistoryReadDomain path.state input :=
  ⟨occurrences path, checked.historyOf genesis, checked.historyGeometry genesis⟩

end Zcash.Validator.Historical.Proofs
