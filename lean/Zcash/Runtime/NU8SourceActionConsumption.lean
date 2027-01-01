import Zcash.Runtime.NU8SelectedEvidence
import Zcash.Experimental.NU8.Acceptance.LocalActionCheckSource
import Zcash.Validation.Historical.Ironwood.LocalDecision

namespace Zcash.Runtime.NU8SourceAction
open Zcash.Experimental.NU8 Acceptance LocalActionCheck Authorization.Shielded
open Zcash.Primitives.Ironwood (postNu63)
open Zcash.Validation.Historical.Ironwood
open NU8SelectedEvidence (ActionInput)

/-- Readback is full consumption of the actual selected source span, not
verification of a prefix followed by an unobserved suffix. It applies to
both mixed historical transactions and V7. -/
theorem consumed_original {j} (x : ActionInput LocalDecision.check j) :
    let bytes := x.prepared.wire.proof.extract x.prepared.wire.raw
    ∃ ps, (Zcash.Snark.readProof? (postNu63.shape x.prepared.input.actions.length)).run bytes.data.toList = some (ps, []) ∧
      Zcash.Snark.serializeProof ps = bytes.data.toList := by
  have revision : x.prepared.input.revision = .postNu63 := by rw [x.prepared.inputAt]
  have span := congrArg Zcash.Primitives.Ironwood.Input.proof x.prepared.inputAt
  simpa only [span] using ((LocalDecision.check_postNu63_iff revision).mp x.proof).2.canonical

/-- The newer circuit and exact consumption apply even to V5/V6 transactions
in the mixed worker; the proof came from this historical pool's original tail. -/
theorem consumed_old {j i tx previous message pool} (x : ActionInput LocalDecision.check j)
    (owner : Owner) (site : x.site = .old i tx previous message pool) :
    ∃ region tail, tx.region pool = some region ∧ region.tail = some tail ∧
      ∃ ps, (Zcash.Snark.readProof? (postNu63.shape x.prepared.input.actions.length)).run
        (tail.proof.extract tx.bytes).data.toList = some (ps, []) ∧
      Zcash.Snark.serializeProof ps = (tail.proof.extract tx.bytes).data.toList := by
  obtain ⟨region,tail,atRegion,atTail,read,_,_⟩ :=
    (x.residual owner).oldArguments site
  have span := congrArg Zcash.Primitives.Ironwood.Input.proof x.prepared.inputAt
  have bytes : x.prepared.wire.proof.extract x.prepared.wire.raw = tail.proof.extract tx.bytes :=
    span.symm.trans read
  have consumed := consumed_original x
  dsimp only at consumed
  rw [bytes] at consumed
  exact ⟨region,tail,atRegion,atTail,consumed⟩

/-- The selected V7 proof is consumed entirely inside its original
authorization span rather than read from the effects or a substitute blob. -/
theorem consumed_modern {j v b} (x : ActionInput LocalDecision.check j)
    (owner : Owner) (site : x.site = .v7 v) (bundle : v.bundle = .protocol b) :
    let bytes := Ironwood.proofBytes b
    ∃ ps, (Zcash.Snark.readProof? (postNu63.shape x.prepared.input.actions.length)).run bytes.data.toList = some (ps, []) ∧
      Zcash.Snark.serializeProof ps = bytes.data.toList := by
  have read := ((x.residual owner).modernArguments site bundle).1
  have span := congrArg Zcash.Primitives.Ironwood.Input.proof x.prepared.inputAt
  have bytes : x.prepared.wire.proof.extract x.prepared.wire.raw = Ironwood.proofBytes b :=
    span.symm.trans read
  have consumed := consumed_original x
  dsimp only at consumed
  rw [bytes] at consumed
  exact consumed

/-- A nonempty suffix changes an otherwise accepted post-NU6.3 proof span
into an invalid one, not an unsupported statement. This covers the mixed
worker's V5/V6 jobs as well as V7, regardless of earlier prefix readers. -/
theorem trailing_proof_invalid {j} (x : ActionInput LocalDecision.check j)
    (suffix : ByteArray) (nonempty : 0 < suffix.size) :
    LocalDecision.check {x.prepared.input with proof := x.prepared.input.proof ++ suffix} = .invalid := by
  let original := x.prepared.input
  have revision : original.revision = .postNu63 := by
    change x.prepared.input.revision = .postNu63
    rw [x.prepared.inputAt]
  have support := ((LocalDecision.check_postNu63_iff revision).mp x.proof).1
  apply LocalDecision.check_invalid_iff.mpr
  refine ⟨⟨support.count, ?_⟩, ?_⟩
  · change ∀ i ∈ original.actions, i.CircuitDomain original.revision
    rw [revision]
    exact support.domain
  · intro valid
    have length := valid.1.length
    have oldLength := support.length
    change Zcash.Primitives.Ironwood.Selected.SpanLength original.revision
      original.actions.length (original.proof ++ suffix).size at length
    simp only [revision, Zcash.Primitives.Ironwood.Selected.SpanLength,
      Zcash.Pools.Orchard.Historical.SourceProofLength, ByteArray.size_append] at length oldLength
    omega

end Zcash.Runtime.NU8SourceAction
