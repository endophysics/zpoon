module

public import Zcash.Experimental.NU8.Acceptance.SourceHistory
public import Zcash.Experimental.NU8.Authorization.PQ.ConcreteProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Primitives Zcash.Pools Zcash.Validation.Historical Authorization

/-- Replace only the PQ verifier and its meaning. SHA keeps the block interpretation. -/
def Meaning.localBonsai (m : Meaning) : Meaning :=
  { m with transparent := { m.transparent with
      pq := PQ.Bonsai.localAdapter m.sha, bonsai := PQ.Bonsai.concreteModel } }

/-- The selected local build must have produced the returned events for this
session. This is receipt authenticity, not universal native verifier refinement. -/
structure LocalEvidence (m : Meaning) (build : PQ.Build) (plan : MixedShielded.Plan)
    (r : Answers) : Prop where
  legacy : Legacy.Truthful m.transparent.script r.scripts.legacy.records
  historical : OldScript.Truthful m.transparent.script r.old
  pq : ∀ row ∈ r.scripts.pq.records, ∀ c ∈ row.calls,
    Transparent.CallMeaning m.localBonsai.transparent build row c
  shielded : MixedShielded.NativeMeaning m.shielded.meaning (MixedShielded.jobs plan) r.shielded
  binding : MixedShielded.NativeFoldMeaning m.group (MixedShielded.jobs plan) r.shielded
  encoding : MixedShielded.NativeEncodingMeaning (MixedShielded.jobs plan) r.shielded
  recovery : Economics.truthful m.recovery r.recovery

theorem LocalEvidence.toEvidence {m build plan r} (h : LocalEvidence m build plan r) :
    Evidence m.localBonsai build plan r :=
  ⟨⟨h.legacy, h.historical, h.pq, PQ.Bonsai.local_refines m.sha build⟩,
    h.shielded, h.binding, h.encoding, h.recovery⟩

/-- A successful staged child under the concrete Bonsai meaning. All other
provider and represented-parent obligations of `validateM_sound` are retained. -/
theorem validateM_local_sound {m : Meaning} {q : Scope} {b : Backend Id} {out}
    (prior : Fidelity m.localBonsai q.before)
    (hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job b.send))
    (header : ∀ request owner, b.header request = Header.Reply.result owner true → m.equihash owner)
    (observations : ∀ c plan r, b.collect c plan = Except.ok r → LocalEvidence m b.build plan r)
    (sapling : SaplingTreeStaged.Truthful m.pedersen b.sapling)
    (action : NoteTreeStaged.Truthful m.sinsemilla b.action)
    (ok : validateM b q = .ok out) : Source m.localBonsai q out.after :=
  validateM_sound prior
    ⟨hashes, header, fun c plan r h => (observations c plan r h).toEvidence, sapling, action⟩ ok

end Zcash.Experimental.NU8.Acceptance
