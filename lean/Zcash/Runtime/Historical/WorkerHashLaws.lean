module

public import Zcash.Runtime.Historical.WorkerPreparation
public import Zcash.Runtime.Historical.WorkerAuthorization
import all Zcash.Runtime.Historical.BranchRuntime
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerPreparation

open WorkerReplay WorkerAuthorization
open Zcash.Chain.Historical.Branch Zcash.Validation.Historical Zcash.Primitives

/-- The selected hash interpretation is an equality of pure functions, not a
provider law. Both exchanges come from the trace allocation of this actual
issuance; the attached proof owner cannot replace either of them. -/
theorem issuedLocalDigests {p providers b}
    (mode : providers.localHash = true) (sha : p.sha = Sha256.hash) (blake : p.blake = Blake2b256.hash)
    (issued : Returned (backend providers) b) : LocalDigests p b := by
  obtain ⟨_, _, issued⟩ := issued
  unfold backend at issued
  obtain ⟨core, _, concrete, returned⟩ := returned_bind (x := backendCore providers) issued
  cases (EST.Out.ok.inj returned).1
  unfold backendCore at concrete
  obtain ⟨_, _, _, continuation⟩ := returned_bind concrete
  obtain ⟨trace, _, _, returned⟩ := returned_bind continuation
  cases (EST.Out.ok.inj returned).1
  have digestSha (req) (s : World) : (shaExchange providers trace req).run s =
      .ok (.ok (Sha256.Batch.ideal p.sha req)) s := by
    rw [shaExchange_concrete mode, sha]
    rfl
  have digestBlake (req) (s : World) : (blakeExchange providers trace req).run s =
      .ok (.ok (Blake2b256.Batch.ideal p.blake req)) s := by
    rw [blakeExchange_concrete mode, blake]
    rfl
  unfold withSproutGroth16
  split <;> exact ⟨digestSha, digestBlake⟩

/-- Fresh retained preparation uses exactly the same digest functions as
ordinary checking, not digests saved with a contender. -/
theorem LocalDigests.configured {p b} (laws : LocalDigests p b) (providers : Providers)
    (equihash replay : Bool) : LocalDigests p (WorkerAuthorization.configured providers equihash replay b) := by
  let active := WorkerAuthorization.configured providers equihash replay b
  have same : active.sha = b.sha ∧ active.blake = b.blake := by
    cases replay <;> cases gate : (equihash && !providers.state.verdicts) <;>
      cases enabled : providers.state.enabled <;> cases config : providers.config.isNone <;>
      simp [active, WorkerAuthorization.configured, replayBackend, withSelectedState, withState,
        withEquihash, gate, enabled, config]
  change LocalDigests p active
  exact ⟨by simpa only [same.1] using laws.sha, by simpa only [same.2] using laws.blake⟩

/-- Readback theorems use only replies that actually returned and passed
association. This direction does not assume provider availability. -/
theorem LocalDigests.replies {p b} (laws : LocalDigests p b) :
    BranchStagedIO.ShaReplies p.sha b.sha ∧ BranchStagedIO.BlakeReplies p.blake b.blake := by
  constructor
  · intro req reply ran
    obtain ⟨s, t, ran⟩ := ran
    rw [laws.sha] at ran
    exact Except.ok.inj (EST.Out.ok.inj ran).1
  · intro req reply digest ran checked
    obtain ⟨s, t, ran⟩ := ran
    rw [laws.blake] at ran
    exact (Except.ok.inj (EST.Out.ok.inj ran).1).symm ▸ checked

end Zcash.Runtime.Historical.BranchProbe.WorkerPreparation
