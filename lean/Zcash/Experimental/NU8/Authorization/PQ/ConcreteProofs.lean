module

public import Zcash.Experimental.NU8.Authorization.PQ.Concrete
public import Zcash.Experimental.NU8.Authorization.PQ.Proofs
public import Zcash.Primitives.Blake2b512.Proofs
public import Zcash.Primitives.Blake2s256.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.PQ.Bonsai

theorem buffer_bytes (m : Bytes) : bytes (buffer m) = m := by
  change m.toArray.toList = m
  simp

theorem full32_bytes (d : Zcash.Primitives.Blake2s256.Digest) :
    (full32 d).val = d.val.data.toList := rfl

theorem full64_bytes (d : Zcash.Primitives.Blake2b512.Digest) :
    (full64 d).val = d.val.data.toList := rfl

/-- Independent primitive models, with the same exact parameter blocks. -/
def concreteModel : Hashes where
  blake2s d m := full32 (Zcash.Primitives.Blake2s256.Model.hash (shortParameter d) (buffer m))
  blake2b d m := full64 (Zcash.Primitives.Blake2b512.Model.hash (longParameter d) (buffer m))

theorem concrete_eq_model : concrete = concreteModel := by
  simp only [concrete, concreteModel, Zcash.Primitives.Blake2s256.hash_eq_model,
    Zcash.Primitives.Blake2b512.hash_eq_model]

theorem concrete_verify_iff (key message ctx signature : ByteArray) :
    verify concrete key message ctx signature = true ↔ Valid concreteModel key message ctx signature := by
  rw [← concrete_eq_model]
  exact verify_iff concrete key message ctx signature

theorem local_refines (sha : Zcash.Primitives.Sha256.Interpretation) (build : PQ.Build) :
    PQ.Refines (localAdapter sha) build concreteModel sha := by
  constructor
  · exact concrete_verify_iff
  · intro x; rfl

/-- The existing checked-source consumer instantiated with the locally
computed verifier. Receipt authenticity remains an operational assumption;
SHA remains a separate interpretation. -/
theorem verified_local {p q b t c} (ok : (PQ.check p q b t).2 = .ok c)
    (sha : Zcash.Primitives.Sha256.Interpretation)
    (truth : PQ.Authentic (localAdapter sha) t)
    {r} (member : r ∈ c.records) {site key sig answer}
    (reached : PQ.VM.Event.verify site key sig answer ∈ r.events) :
    answer = true ∧ Valid concreteModel key r.input.message.val PQ.context sig :=
  PQ.verified ok (local_refines sha b) truth member reached

end Zcash.Experimental.NU8.Authorization.PQ.Bonsai
