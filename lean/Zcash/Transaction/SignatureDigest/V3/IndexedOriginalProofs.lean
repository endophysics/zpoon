module

public import Zcash.Transaction.SignatureDigest.V3.ComponentProofs

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V3

open Zcash.Encoding.Fields
open Zcash.Transaction.Transparent.Wire (OutputView)

/-- A successful selected-output lookup gives the `OutputBytes` interpretation
of its exact original interval, while retaining the ordinal replay that fixes
this occurrence among equal outputs. -/
theorem _root_.Zcash.Transaction.V3.ViewWireSpec.outputBytes_original_at
    {view : Zcash.Transaction.V3.View}
    (source : Zcash.Transaction.V3.ViewWireSpec view.cursor view view.next) {index : Nat}
    {output : OutputView} (chosen : view.outputs[index]? = some output) :
    ∃ afterInputs afterOutputs afterCount before after,
      CountedSpec Zcash.Transaction.Transparent.Wire.OutputWireSpec
        afterInputs view.outputs afterOutputs ∧
      CompactSize64Spec afterInputs view.outputs.length afterCount ∧
      IndexedElement Zcash.Transaction.Transparent.Wire.OutputWireSpec
        afterCount afterOutputs view.outputs index output before after ∧
      Zcash.Transaction.Transparent.Wire.OutputWireSpec before output after ∧
      before.bytes = view.bytes ∧
      before.position ≤ after.position ∧
      ∀ bytes, OutputBytes view output bytes ↔
        bytes = view.bytes.extract before.position after.position := by
  obtain ⟨afterInputs, afterOutputs, afterCount, before, after, outputs, counted, indexed, entry,
    afterInputsBytes, afterOutputsBytes, afterCountBytes, beforeBytes, afterBytes, interval,
    scriptValid, scriptStart, scriptStop, original⟩ := source.output_original_at chosen
  refine ⟨afterInputs, afterOutputs, afterCount, before, after, outputs, counted, indexed, entry,
    beforeBytes, interval, ?_⟩
  intro bytes
  change OutputBytes view output bytes ↔
    bytes = view.cursor.bytes.extract before.position after.position
  simpa only [beforeBytes] using outputBytes_eq_original entry beforeBytes bytes

end Zcash.Transaction.SignatureDigest.V3
