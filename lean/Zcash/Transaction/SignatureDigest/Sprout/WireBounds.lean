module

public import Zcash.Transaction.SignatureDigest.Sprout.Proofs
public import Zcash.Transaction.SignatureDigest.V3.SourceBytes
public import Zcash.Transaction.Legacy.Proofs

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.Sprout

open Zcash.Encoding.Fields Zcash.Encoding.Words
open Zcash.Transaction.Transparent.Wire

private theorem sourceInputs_bound (view : Legacy.View) (ctx : Context)
    (bound : view.inputs.length ≤ maxCompactSize64) :
    (SourceInputs view ctx).length ≤ maxCompactSize64 := by
  unfold SourceInputs
  split
  · apply Nat.le_trans (List.length_filter_le _ _)
    simpa using bound
  · simpa using bound

private theorem outputs_bounds {cursor next : Cursor} {outputs : List OutputView}
    (wire : CountedSpec OutputWireSpec cursor outputs next) (backing : ByteArray)
    (same : cursor.bytes = backing) :
    ∀ output ∈ outputs, I64InRange output.value ∧
      (output.scriptPubKey.extract backing).size ≤ maxCompactSize64 := by
  intro output member
  obtain ⟨first, last, source, bytes, _, _, _⟩ := wire.member_range outputWireMinimum member
  have amountWire := source
  obtain ⟨_, valueSource, _⟩ := amountWire
  refine ⟨I64Spec_value_range valueSource, ?_⟩
  obtain ⟨_, count, _, countSource, scriptLength⟩ := OutputWireSpec.script_length source
  have valid := (outputWireSpec_script_bounds source).1
  rw [bytes, same] at valid
  rw [Span.extract_size valid, scriptLength]
  exact CompactSize64Spec_value_range countSource

/-- A framed original legacy transaction and a bounded executed script are
sufficient for every representational bound used in the signing refinement. -/
theorem bounds_of_wire {view : Legacy.View} {ctx : Context}
    (wire : Legacy.ViewWireSpec view.cursor view view.next)
    (scriptBound : (selectedScript ctx).size ≤ maxCompactSize64) : Bounds view ctx := by
  cases view with
  | v1 body =>
    obtain ⟨_, _, _, afterVersion, afterInputs, afterOutputs, version, _, inputs, outputs, _⟩ := wire
    have afterBytes : afterInputs.bytes = body.cursor.bytes :=
      (inputs.advances inputWireMinimum).2.1.trans version.1.1.bytes_eq
    refine ⟨scriptBound, sourceInputs_bound _ ctx inputs.length_bound, trivial,
      outputs.length_bound, ?_⟩
    exact outputs_bounds outputs body.cursor.bytes afterBytes
  | effectiveV2 body =>
    obtain ⟨_, _, _, afterVersion, afterInputs, afterOutputs, afterLock, afterJoins,
      version, _, inputs, outputs, _, joins, _⟩ := wire
    have afterBytes : afterInputs.bytes = body.cursor.bytes :=
      (inputs.advances inputWireMinimum).2.1.trans version.1.1.bytes_eq
    refine ⟨scriptBound, sourceInputs_bound _ ctx inputs.length_bound, joins.length_bound,
      outputs.length_bound, ?_⟩
    exact outputs_bounds outputs body.cursor.bytes afterBytes

/-- Under the actual uint32 input-count domain, a valid transparent ordinal
cannot equal the raw C++ NOT_AN_INPUT sentinel. -/
theorem valid_index_below_sentinel {view : Legacy.View} {ctx : Context}
    {index : Nat} {script : ByteArray} {amount : Int}
    (valid : ContextValid view ctx)
    (target : ctx.target = .transparent index script amount)
    (count : view.inputs.length ≤ 4_294_967_295) :
    index < 4_294_967_295 := by
  have within := valid.1
  rw [target] at within
  exact Nat.lt_of_lt_of_le within count

/-- The consensus script-size limit discharges the script representation bound. -/
theorem bounds_of_wire_script_limit {view : Legacy.View} {ctx : Context}
    (wire : Legacy.ViewWireSpec view.cursor view view.next)
    (scriptLimit : (selectedScript ctx).size ≤ 10_000) : Bounds view ctx := by
  apply bounds_of_wire wire
  unfold maxCompactSize64
  omega

end Zcash.Transaction.SignatureDigest.Sprout
