-- Legacy header: the concrete main executable imports the upstream Ironwood port.
import Zcash.Runtime.Historical.RedJubjub.CoveredPublication
import Zcash.Validation.Historical.Ironwood.LocalDecision

namespace Zcash.Runtime.Historical.RedJubjub

open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Runtime.Historical.BranchProbe (Returned returned_then)

/-- The selected historical actor returns the original proof inventory for
its installed child. Proof-only and comparison select the same modern
coverage; comparison also installs only after its native schedule and
staged/pure comparison passed. This does not assign meanings to externally
supplied receipt rows. -/
theorem historicalLocalIronwood_published {mode keys before frame step out sha hash raw}
    (ran : Returned (historicalStep LocalDecision.check mode keys before frame) step)
    (success : step.finished = some out) (selected : mode = .localOnly ∨ mode = .compare)
    (original : frame.original raw)
    (prepare : ∀ scope, frame.admits scope → frame.prepared sha hash before scope)
    (parent : StateInvariant before) :
    step.installed = out.result.after ∧
      (∃ direct, step.replay = some direct ∧ HistoricalReplayAgrees out.result direct.result) ∧
      (∃ scope, frame.admits scope ∧ CheckedFinish mode keys scope out) ∧
      ∃ inventory, out.action = some inventory ∧
        ∀ site ∈ inventory.val,
          site.source.Original out.result.prepared out.result.commitments.projection raw ∧
          (input site.source site.plan).Accepted Zcash.Primitives.Ironwood.postNu63 := by
  obtain ⟨installed,⟨scope,admitted,staged⟩,direct,replayed,agrees,_⟩ := historicalStep_completed ran success
  have action : ∃ inventory, out.action = some inventory ∧
      LocalAuthorization.run LocalDecision.check out.result.checked.scope = .ok inventory := by
    rcases selected with rfl | rfl <;> exact staged.action
  obtain ⟨inventory, present, checked⟩ := action
  have proofOnly := (LocalAuthorization.runFor_policy (full := false) checked).1
  have owned := historicalStep_original ran success original prepare parent inventory present
  exact ⟨installed,⟨direct,replayed,agrees⟩,⟨scope,admitted,staged⟩,inventory,present,
    fun site mem => ⟨owned site mem, site.formalPostNu63 (inventory.modern proofOnly mem)⟩⟩

/-- The fresh frame runs on the prior refusal's actual returned state.
The failed frame does not owe a truthful preparation or any native meaning
premise for the fresh publication. -/
theorem historicalLocalIronwood_retry {mode keys before frame retry stopped next out sha hash raw}
    (ran : Returned (do
      let stopped ← historicalStep LocalDecision.check mode keys before frame
      let next ← historicalStep LocalDecision.check mode keys stopped.installed retry
      pure (stopped,next)) (stopped,next))
    (refused : stopped.finished = none) (success : next.finished = some out)
    (selected : mode = .localOnly ∨ mode = .compare)
    (original : retry.original raw)
    (prepare : ∀ scope, retry.admits scope → retry.prepared sha hash before scope)
    (parent : StateInvariant before) :
    stopped.installed = before ∧ next.installed = out.result.after ∧
      ∃ inventory, out.action = some inventory ∧
        ∀ site ∈ inventory.val,
          site.source.Original out.result.prepared out.result.commitments.projection raw ∧
          (input site.source site.plan).Accepted Zcash.Primitives.Ironwood.postNu63 := by
  obtain ⟨first,second⟩ := returned_then ran
  have same := historicalStep_refused first refused
  obtain ⟨installed,_,_,proofs⟩ := historicalLocalIronwood_published second success selected original
    (fun scope admitted => same.symm ▸ prepare scope admitted) (same.symm ▸ parent)
  exact ⟨same,installed,proofs⟩

/-- The composed checked-history specialization of the verifier used by the
concrete `redjubjub_history` executable. -/
noncomputable abbrev historicalLocalValidatorStep := historicalCoveredStep LocalDecision.check

end Zcash.Runtime.Historical.RedJubjub
