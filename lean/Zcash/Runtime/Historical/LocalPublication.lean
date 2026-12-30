-- Legacy header for the upstream Action proof port.
import Zcash.Runtime.Historical.LocalAcceptanceIO
import Zcash.Chain.Historical.Ironwood.JointSapling
import Zcash.Runtime.Historical.RetainedReplay
import Zcash.Validation.Historical.RedPallas.ConfiguredCoverage
import Zcash.Runtime.Historical.RedJubjub.LocalPublication

namespace Zcash.Runtime.Historical.BranchProbe

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical.Ironwood

/-- Read the joint completion directly at the installed worker result.
Neither an auxiliary pure return nor a second receipt schedule is needed. -/
theorem attemptWithLocalIronwood_joint {p providers realize sprout mode limit c x keys} {ok : Checked c x}
    (laws : LocalIOExchanges p providers realize mode)
    (selected : providers.localSapling = some keys)
    (ran : Returned (attemptWith providers limit realize sprout (standaloneAction mode) c x) (.ok ok)) :
    ∃ action : LocalAuthorization.Inventory LocalDecision.check ok.result.checked.scope,
      ok.localAction = some ⟨LocalDecision.check, action⟩ ∧
      (⟨ok.result, ok.localAuthorization, some action⟩ : Finished LocalDecision.check).Completed
        mode (some keys) p.sha p.blake p.sinsemilla p.pedersen
        c.active.state ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt := by
  obtain ⟨⟨result, sapling, action⟩, same, auth, proof, completed, _⟩ :=
    attemptWithLocalIronwood_completed laws ran
  change result = ok.result at same
  subst result
  change ok.localAuthorization = sapling at auth
  subst sapling
  rw [selected] at completed
  have present : ∃ a : LocalAuthorization.Inventory LocalDecision.check ok.result.checked.scope,
      action = some a := by
    obtain ⟨inventory, found, _⟩ := completed.source.actionPresent laws.checksAction
    exact ⟨inventory, found⟩
  obtain ⟨inventory, rfl⟩ := present
  exact ⟨inventory, proof, completed⟩
end Zcash.Runtime.Historical.BranchProbe

namespace Zcash.Runtime.Historical.RedJubjub

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Chain.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Runtime.Historical.BranchProbe (Returned)

/-- The selected actor installs this staged result, not a reconstruction
from the summary fields compared by replay. The successful exchanges are
interpreted per primitive. No native aggregate verdict is required. -/
theorem historicalLocalIronwood_installed {keys before frame step out raw sinsemilla pedersen}
    (ran : Returned (historicalStep LocalDecision.check .localOnly keys before frame) step)
    (success : step.finished = some out) (original : frame.original raw)
    (prepare : ∀ scope, frame.admits scope → frame.prepared Sha256.hash Blake2b256.hash before scope)
    (exchanges : frame.exchanges Blake2b256.hash sinsemilla pedersen)
    (parent : StateInvariant before) :
    step.installed = out.result.after ∧
      out.Completed .localOnly keys Sha256.hash Blake2b256.hash sinsemilla pedersen before
        ⟨raw, 0, raw.size⟩ frame.time ∧
      acceptPrepared out.result.prepared out.result.completion = .ok step.installed ∧
      SourceCompletionRules out.result.prepared out.result.completion step.installed ∧
      SourceLedgerDelta before out.result.commitments.projection.block out.result.prepared.feeTotal step.installed := by
  obtain ⟨installed, done⟩ := historicalStep_installed ran success original prepare exchanges
  refine ⟨installed, done, ?_⟩
  rw [installed]
  exact ⟨done.source.installation, done.source.transition, done.source.ledgerDelta parent⟩

end Zcash.Runtime.Historical.RedJubjub
