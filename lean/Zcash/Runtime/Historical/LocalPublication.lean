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

/-- The state installed from the actual full-local worker return carries the
same proof and signature inventory, indexed by each occurrence's own era. -/
theorem attemptWithLocalAuthorization_installed {p providers realize sprout limit c x} {ok : Checked c x}
    (laws : LocalIOExchanges p providers realize .fullLocal)
    (ran : Returned (attemptWith providers limit realize sprout (standaloneAction .fullLocal) c x) (.ok ok))
    (parent : Zcash.Validation.Historical.StateInvariant c.active.state) :
    ∃ (out : Finished LocalDecision.check) (same : out.result = ok.result),
      (install ok).active.state = out.result.after ∧
      ok.localAuthorization = same ▸ out.sapling ∧
      ok.localAction = same ▸ out.action.map (⟨LocalDecision.check, ·⟩) ∧
      out.Completed .fullLocal providers.localSapling p.sha p.blake p.sinsemilla p.pedersen
        c.active.state ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt ∧
      out.FullActions x.source.raw providers.localSapling := by
  obtain ⟨out, same, sapling, action, completed, _⟩ := attemptWithLocalIronwood_completed laws ran
  exact ⟨out, same, congrArg Zcash.Validation.Historical.MixedBlockValidation.Accepted.after same.symm,
    sapling, action, completed, completed.source.authorizedActions parent⟩

end Zcash.Runtime.Historical.BranchProbe

namespace Zcash.Chain.Historical.Selection

open Branch Zcash.Validation.Historical.Ironwood Zcash.Runtime.Historical.BranchProbe

/-- Authorization and ancestry of the exact result returned by the full-local
publication callback. The suffix was rechecked with the selected replay
backend and no native Action authorization for its covered sites. -/
theorem publishLocalAuthorizationM {p providers realize sprout limit book key result}
    (laws : LocalIOExchanges p providers (replayBackend providers realize) .fullLocal)
    (before : RetainedProofs p LocalDecision.check .fullLocal providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book, RetainedProofs p LocalDecision.check .fullLocal providers.localSapling tip.path)
    (ran : Returned (publishRetained providers limit realize sprout (standaloneAction .fullLocal) book key) result)
    (success : result.status = .published) :
    RetainedProofs p LocalDecision.check .fullLocal providers.localSapling result.book.current.active ∧
      ∃ tip base fresh, key = ticket book tip ∧ Greatest book.tips book.limits book.current.active tip ∧
        Matches result.book.current.active tip.path ∧
        rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
        Suffix base fresh result.book.current.active ∧ fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
        result.progress = (replacement book tip).length ∧
        ∀ edge ∈ fresh, ∃ out : Finished LocalDecision.check, out.result = edge.result ∧
          out.Completed .fullLocal providers.localSapling p.sha p.blake p.sinsemilla p.pedersen
            edge.before ⟨edge.source.raw, 0, edge.source.raw.size⟩ edge.source.receivedAt ∧
          out.FullActions edge.source.raw providers.localSapling := by
  obtain ⟨retained, tip, base, fresh, owner, best, agrees, cut, suffix, sources, checked, progress, _⟩ :=
    publishLocalIronwoodM laws before contenders (publishRetained_returned.mp ran) success
  exact ⟨retained, tip, base, fresh, owner, best, agrees, cut, suffix, sources, progress,
    suffix.fullActions (before.rewind cut) checked⟩

end Zcash.Chain.Historical.Selection

namespace Zcash.Runtime.Historical.RedJubjub

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Chain.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Runtime.Historical.BranchProbe (Returned)

/-- The selected actor installs this staged result, not a reconstruction
from the summary fields compared by replay. The successful exchanges are
interpreted per primitive. No native aggregate verdict is required. -/
theorem historicalLocalIronwood_installed {mode keys before frame step out raw sinsemilla pedersen}
    (ran : Returned (historicalStep LocalDecision.check mode keys before frame) step)
    (success : step.finished = some out) (original : frame.original raw)
    (prepare : ∀ scope, frame.admits scope → frame.prepared Sha256.hash Blake2b256.hash before scope)
    (exchanges : frame.exchanges Blake2b256.hash sinsemilla pedersen)
    (parent : StateInvariant before) :
    step.installed = out.result.after ∧
      out.Completed mode keys Sha256.hash Blake2b256.hash sinsemilla pedersen before
        ⟨raw, 0, raw.size⟩ frame.time ∧
      acceptPrepared out.result.prepared out.result.completion = .ok step.installed ∧
      SourceCompletionRules out.result.prepared out.result.completion step.installed ∧
      SourceLedgerDelta before out.result.commitments.projection.block out.result.prepared.feeTotal step.installed := by
  obtain ⟨installed, done⟩ := historicalStep_installed ran success original prepare exchanges
  refine ⟨installed, done, ?_⟩
  rw [installed]
  exact ⟨done.source.installation, done.source.transition, done.source.ledgerDelta parent⟩

/-- Read complete Action authorization from the actual receipt-free history
step. With local Sapling keys, the same completion retains that inventory;
neither Action role requires a native authorization interpretation. -/
theorem historicalLocalAuthorization_installed {keys before frame step out raw sinsemilla pedersen}
    (ran : Returned (historicalStep LocalDecision.check .fullLocal keys before frame) step)
    (success : step.finished = some out) (original : frame.original raw)
    (prepare : ∀ scope, frame.admits scope → frame.prepared Sha256.hash Blake2b256.hash before scope)
    (exchanges : frame.exchanges Blake2b256.hash sinsemilla pedersen)
    (parent : StateInvariant before) :
    step.installed = out.result.after ∧
      out.Completed .fullLocal keys Sha256.hash Blake2b256.hash sinsemilla pedersen before
        ⟨raw, 0, raw.size⟩ frame.time ∧
      acceptPrepared out.result.prepared out.result.completion = .ok step.installed ∧
      SourceCompletionRules out.result.prepared out.result.completion step.installed ∧
      SourceLedgerDelta before out.result.commitments.projection.block out.result.prepared.feeTotal step.installed ∧
      out.FullActions raw keys := by
  obtain ⟨installed, done, accepted, rules, ledger⟩ :=
    historicalLocalIronwood_installed ran success original prepare exchanges parent
  exact ⟨installed, done, accepted, rules, ledger, done.source.authorizedActions parent⟩

end Zcash.Runtime.Historical.RedJubjub
