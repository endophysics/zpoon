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
