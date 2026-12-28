module

public import Zcash.Experimental.NU8.Acceptance.SaplingInputsOld
public import Zcash.Chain.Historical.SaplingLifecycle.OutputOpening

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SaplingInputs

open Zcash.Pools.Sapling.Statement
open Zcash.Validation.Historical.UtxoProvenance (SaplingOutputOpening)
open Zcash.Validation.Historical.SaplingAuthorization (componentOf)

/-- Select the opening of the same V7 Output whose commitment was installed
at the chosen position. `encoded` is supplied by the actual tree selector,
not by a search for a matching leaf among the proof witnesses. -/
theorem V7BundleAt.outputOpening {p plan es i tx r v s bs k b rep e prim j effect x extractor assignment leaf}
    (h : V7BundleAt p plan es i tx r v s bs k b rep e prim)
    (selected : V7OutputAt b rep e j effect x)
    (extracted : Extracted b rep e.receipts extractor assignment)
    (encoded : encodeBase leaf = effect.cmu) :
    ∃ witness, SaplingOutputOpening (algorithms prim).outputProof tx.cursor.bytes j leaf
      (rep.output x) x.proof assignment.outputs witness := by
  obtain ⟨witness,atWitness,meaning⟩ := selected.extracted extracted
  have commitment := selected.input.cmu
  rw [← encoded,decodeBase_encodeBase] at commitment
  have verified := h.verified.output j x selected.plan
  rw [h.bytes] at verified
  exact ⟨witness,Option.some.inj commitment.symm,
    ⟨selected.input.cv.external,selected.input.ephemeral.external⟩,verified,atWitness,meaning⟩

/-- V5/V6 use their original old-format receipt and original common-message
job in the same suffix. Only this creator's accepted Output and the one
ordered extracted output vector are needed for its opening. -/
theorem OldOutputsAt.outputOpening {p plan es i v r row k e prim inputs extractor}
    (h : OldOutputsAt p plan es i v r row k e prim inputs)
    (laws : OldOutputExtraction prim row e.receipts inputs extractor) {j : Nat} {effect leaf}
    (selected : (ProtocolPedersen.originalSaplingOutputs r.frame)[j]? = some effect)
    (encoded : encodeBase leaf = effect.cmu) :
    ∃ assignment input proof witness, extractor row e.receipts = some assignment ∧
      inputs[j]? = some input ∧ (componentOf v).outputProofs[j]? = some proof ∧
      SaplingOutputOpening (algorithms prim).outputProof v.bytes j leaf input proof assignment witness := by
  rw [← h.effects] at selected
  obtain ⟨input,proof,_,atInput,atProof,source,_,_,_,verified⟩ := h.proofAt j effect selected
  obtain ⟨assignment,returned,ordered⟩ := h.extract laws
  obtain ⟨witness,atWitness,meaning⟩ := ordered.atLeft atInput
  have commitment := source.cmu
  rw [← encoded,decodeBase_encodeBase] at commitment
  exact ⟨assignment,input,proof,witness,returned,atInput,atProof,Option.some.inj commitment.symm,
    ⟨source.cv.external,source.ephemeral.external⟩,verified,atWitness,meaning⟩

end Zcash.Experimental.NU8.Acceptance.SaplingInputs
