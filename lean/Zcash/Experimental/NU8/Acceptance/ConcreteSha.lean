module

public import Zcash.Experimental.NU8.Acceptance.Proofs
public import Zcash.Primitives.Sha256.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Primitives Zcash.Validation.Historical

theorem Digest.sha_eq_model (bytes : ByteArray) : Digest.sha bytes = Sha256.Model.hash bytes :=
  Sha256.hash_eq_model bytes

/-- The selected job's local exchange is sound against the shared SHA model,
including batches for header and transaction identities and Merkle reduction. -/
theorem Digest.concrete_truth (job : Nat) :
    Block.Batch.ShaSuccess Sha256.Model.hash (Block.Staged.shaChannel job (Digest.send Digest.sha)) := by
  have same : Digest.sha = Sha256.Model.hash := funext Digest.sha_eq_model
  rw [← same]
  exact Digest.truth Digest.sha job

/-- Fix the block SHA interpretation, not the Script or PQ provider. -/
def Meaning.concreteSha (m : Meaning) : Meaning :=
  { m with transparent := { m.transparent with sha := Sha256.Model.hash } }

/-- Source correspondence for the staged local SHA route. Only the block SHA
exchange is fixed here. Script and PQ observations and refinement, other
provider meanings, and represented-parent fidelity are still required. This
is not an IO, ancestry, or fork-choice theorem. -/
theorem validateM_concreteSha_sound {m : Meaning} {q : Scope} {b : Backend Id} {out : Ready q}
    (prior : Fidelity m.concreteSha q.before)
    (header : ∀ request owner, b.header request = Header.Reply.result owner true → m.equihash owner)
    (observations : ∀ c plan r, b.collect c plan = .ok r → Evidence m.concreteSha b.build plan r)
    (sapling : SaplingTreeStaged.Truthful m.pedersen b.sapling)
    (action : NoteTreeStaged.Truthful m.sinsemilla b.action)
    (ok : validateM { b with send := Digest.send Digest.sha } q = .ok out) :
    Source m.concreteSha q out.after :=
  validateM_sound (b := { b with send := Digest.send Digest.sha }) prior
    ⟨Digest.concrete_truth q.input.job, header, observations, sapling, action⟩ ok

end Zcash.Experimental.NU8.Acceptance
