module

public import Zcash.Experimental.NU8.Acceptance.Pallas

public section

namespace Downstream.NU8PallasComposition

open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Experimental.NU8.Acceptance.Pallas (PreparedJobs finish resolvedBindingFold_at
  concreteMeaning ProviderEvidence withConcrete validateConcrete_sound)
open Zcash.Validation.Historical

/-- Both witnesses read back the same original index, not merely a matching
commitment value in another job. -/
theorem originalJobFold {plan : MixedShielded.Plan}
    {prepared : PreparedJobs Zcash.Validation.Historical.Pallas.realization
      (MixedShielded.jobs plan)} {replies : List MixedShielded.Evidence}
    (finished : finish plan prepared replies = .ok ()) {index : Nat}
    {job : MixedShielded.Job} {reply : MixedShielded.Evidence}
    (jobAt : (MixedShielded.jobs plan)[index]? = some job) (replyAt : replies[index]? = some reply) :
    job.BindingFold Zcash.Primitives.Pallas.group reply :=
  resolvedBindingFold_at finished jobAt replyAt

/-- The opt-in Pallas backend still requires faithful header, SHA, native
shielded and tree operations for the source transition it publishes. -/
theorem installedTransition {m : Meaning} {q : Scope} {native : Backend Id} {out : Ready q}
    (prior : Fidelity (concreteMeaning m) q.before)
    (hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job native.send))
    (header : ∀ request owner, native.header request = Header.Reply.result owner true → m.equihash owner)
    (observations : ∀ c plan answer,
      native.collect c plan = .ok answer → ProviderEvidence m native.build plan answer)
    (sapling : SaplingTreeStaged.Truthful m.pedersen native.sapling)
    (action : NoteTreeStaged.Truthful m.sinsemilla native.action)
    (ok : validateM (withConcrete native) q = .ok out) :
    Source (concreteMeaning m) q out.after :=
  validateConcrete_sound prior hashes header observations sapling action ok

end Downstream.NU8PallasComposition
