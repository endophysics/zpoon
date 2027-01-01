module

public import Zcash.Transaction.Transparent.Wire.Proofs

@[expose] public section

namespace Zcash.Transaction.SignatureDigest

open Zcash.Encoding.Fields
open Zcash.Transaction.Transparent.Wire

/-- The input vector's payload pays for at least 41 bytes per occurrence,
including the empty-script framing byte. -/
theorem inputWireFootprint (inputs : List InputView) :
    41 * inputs.length ≤ (inputs.map InputView.wireLength).sum := by
  induction inputs with
  | nil => simp
  | cons input rest ih =>
    have framing := compactSizeWidth_positive input.scriptSig.length
    simp only [List.length_cons, List.map_cons, List.sum_cons, InputView.wireLength]
    omega

/-- Re-encoding each transparent output uses its exact original footprint.
This accounts for each script separately, including its canonical framing. -/
theorem outputWireFootprint (outputs : List OutputView) (raw : ByteArray)
    (valid : ∀ output ∈ outputs, output.scriptPubKey.ValidFor raw) :
    (outputs.map fun output =>
      8 + compactSizeWidth (output.scriptPubKey.extract raw).size +
        (output.scriptPubKey.extract raw).size).sum = (outputs.map OutputView.wireLength).sum := by
  congr 1
  apply List.map_congr_left
  intro output member
  simp only [OutputView.wireLength, Span.extract_size (valid output member)]

theorem message_size_le_total {messages : List ByteArray} {message : ByteArray}
    (mem : message ∈ messages) : message.size ≤ (messages.map ByteArray.size).sum := by
  induction messages with
  | nil => cases mem
  | cons head tail ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | inTail
    · omega
    · have bounded := ih inTail
      omega

end Zcash.Transaction.SignatureDigest
