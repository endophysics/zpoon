module

public import ZpoonPallasNU8.Acceptance
public import ZpoonPallas.Concrete

@[expose] public section

namespace ZpoonPallasNU8

open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical

/-- Preflight for the shielded work already selected by the NU8 resolver. -/
abbrev prepareResolved (plan : MixedShielded.Plan) := prepare ZpoonPallas.realization plan

/-- Opt into concrete Pallas without replacing the NU8 scheduler, verifier,
recovery provider, tree providers, or publication barrier. -/
abbrev withConcrete [Monad n] (native : Backend n) : Backend n := backend ZpoonPallas.realization native

abbrev concreteMeaning (m : Meaning) : Meaning := meaning ZpoonPallas.realization m

/-- At the original job index the exact ordered commitments and signed
balance derive the key bytes used by the accepted native reply. -/
theorem resolvedBindingFold_at {plan}
    {prepared : PreparedJobs ZpoonPallas.realization (MixedShielded.jobs plan)} {es}
    (ok : finish plan prepared es = .ok ()) {i : Nat} {j : MixedShielded.Job} {e : MixedShielded.Evidence}
    (jobAt : (MixedShielded.jobs plan)[i]? = some j) (replyAt : es[i]? = some e) :
    j.BindingFold ZpoonPallas.group e :=
  bindingFold_at ok jobAt replyAt

/-- The selected concrete route yields the maintained source proposition
about the installed state, not just an isolated arithmetic equality. -/
theorem validateConcrete_sound {m : Meaning} {q : Scope} {native : Backend Id} {out}
    (prior : Fidelity (concreteMeaning m) q.before)
    (hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job native.send))
    (header : ∀ request owner, native.header request = Header.Reply.result owner true → m.equihash owner)
    (obs : ∀ c plan a, native.collect c plan = .ok a → ProviderEvidence m native.build plan a)
    (sapling : SaplingTreeStaged.Truthful m.pedersen native.sapling)
    (action : NoteTreeStaged.Truthful m.sinsemilla native.action)
    (ok : validateM (withConcrete native) q = .ok out) : Source (concreteMeaning m) q out.after :=
  validate_sound prior hashes header obs sapling action ok

end ZpoonPallasNU8
