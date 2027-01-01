import Zcash.Runtime.Historical.LocalSourceStartup
import Zcash.Runtime.Historical.WorkerLocalExecution

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open WorkerReplay WorkerAuthorization

private abbrev Concrete := WorkerLocalExecution.interpretations

/-- Readback on a checked candidate, not an installed public edge. The exact
original selected policy, authorization inventories, local state packet and
successor are the ones carried by the check, not by a detached reconstruction. -/
structure CheckedOriginal (providers : Providers) (edge : Edge) : Prop where
  selected : MixedBlockValidation.SourceWith providers.receiptMode Concrete.sha Concrete.blake edge.before
    ⟨edge.source.raw, 0, edge.source.raw.size⟩ edge.source.receivedAt edge.result
  proof : LocalProofObserved Concrete Ironwood.LocalDecision.check .fullLocal providers.localSapling edge
  state : LocalStateObserved Concrete providers.state providers.receiptMode edge

theorem checked_original {sdk providers equihash replay limit controller input} {ok : Checked controller input}
    (selected : StartupSelection sdk providers)
    (ran : Returned (attemptWith providers limit (configured providers equihash replay) controller input) (.ok ok)) :
    CheckedOriginal providers (recorded ok) := by
  obtain ⟨proof, state⟩ := WorkerLocalExecution.configured_attempt (.ofStartup selected.startup) selected.startup.sprout ran
  obtain ⟨out, same, completed⟩ := proof
  refine ⟨?_, ⟨out,same,completed⟩, state⟩
  rw [selected.startup.receiptMode]
  have exactSource := completed.source.selected
  rw [selected.sapling, same] at exactSource
  exact exactSource

end Zcash.Runtime.Historical.BranchProbe.LocalSource
