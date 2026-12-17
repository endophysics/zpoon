module

public import Lean.Elab.Tactic.Omega
public import Zcash.Transaction.SignatureDigest.V3.Exec
public import Zcash.Transaction.V3.LayoutProofs

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V3

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Transaction.JoinSplitAuthorization

/-- A selected transparent outpoint always contributes its raw hash and index. -/
theorem appendOutPoint_size (out : ByteArray) (point : Zcash.Types.OutPoint) :
    (appendOutPoint out point).size = out.size + 36 := by
  simp [appendOutPoint, Zcash.Types.Hash32.appendWireBytes, appendUInt32, appendLE_size]

private theorem appendPrevouts_size (inputs : List Zcash.Transaction.Transparent.Wire.InputView)
    (out : ByteArray) :
    (inputs.foldl (fun bytes input => appendOutPoint bytes input.previousOutput) out).size =
      out.size + 36 * inputs.length := by
  induction inputs generalizing out with
  | nil => simp
  | cons input inputs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, appendOutPoint_size]
    omega

/-- No input scripts or vector framing participate in `hashPrevouts`. -/
theorem prevoutsMessage_size (view : Zcash.Transaction.V3.View) :
    (prevoutsMessage view).size = 36 * view.inputs.length := by
  simpa [prevoutsMessage] using appendPrevouts_size view.inputs ByteArray.empty

private theorem appendSequences_size (inputs : List Zcash.Transaction.Transparent.Wire.InputView)
    (out : ByteArray) :
    (inputs.foldl (fun bytes input => appendUInt32 bytes input.sequence) out).size =
      out.size + 4 * inputs.length := by
  induction inputs generalizing out with
  | nil => simp
  | cons input inputs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp [appendUInt32, appendLE_size]
    omega

/-- `hashSequence` has exactly one LE32 word per transparent input. -/
theorem sequenceMessage_size (view : Zcash.Transaction.V3.View) :
    (sequenceMessage view).size = 4 * view.inputs.length := by
  simpa [sequenceMessage] using appendSequences_size view.inputs ByteArray.empty

/-- The selected-output serializer retains the raw signed-i64 representation and
canonical CompactSize framing. -/
theorem appendOutputView_size (out : ByteArray) (view : Zcash.Transaction.V3.View)
    (output : Zcash.Transaction.Transparent.Wire.OutputView) :
    (appendOutputView out view output).size =
      out.size + 8 + compactSizeWidth (output.scriptPubKey.extract view.bytes).size +
        (output.scriptPubKey.extract view.bytes).size := by
  rw [appendOutputView, appendVarBytes_size, appendI64_size]

private theorem appendOutputs_size (view : Zcash.Transaction.V3.View)
    (outputs : List Zcash.Transaction.Transparent.Wire.OutputView) (out : ByteArray) :
    (outputs.foldl (fun bytes output => appendOutputView bytes view output) out).size =
      out.size + (outputs.map fun output =>
        8 + compactSizeWidth (output.scriptPubKey.extract view.bytes).size +
          (output.scriptPubKey.extract view.bytes).size).sum := by
  induction outputs generalizing out with
  | nil => simp
  | cons output outputs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, appendOutputView_size]
    omega

/-- The all-like output preimage is the sum of its individual output wire
footprints and has no vector count. -/
theorem outputsMessage_size (view : Zcash.Transaction.V3.View) :
    (outputsMessage view).size =
      (view.outputs.map fun output =>
        8 + compactSizeWidth (output.scriptPubKey.extract view.bytes).size +
          (output.scriptPubKey.extract view.bytes).size).sum := by
  simpa [outputsMessage] using appendOutputs_size view view.outputs ByteArray.empty

/-- A SINGLE payload with an in-range corresponding output is one complete raw
output, not an output-vector prefix. -/
theorem selectedOutputMessage_single_size {view : Zcash.Transaction.V3.View}
    {context : Context} {index : Nat} {scriptCode : ByteArray} {amount : Int}
    {output : Zcash.Transaction.Transparent.Wire.OutputView}
    (notNone : isNone context.rawHashType = false) (single : isSingle context.rawHashType = true)
    (target : context.target = .transparent index scriptCode amount)
    (selected : view.outputs[index]? = some output) :
    ∃ message, selectedOutputMessage view context = some message ∧
      message.size = 8 + compactSizeWidth (output.scriptPubKey.extract view.bytes).size +
        (output.scriptPubKey.extract view.bytes).size := by
  refine ⟨appendOutputView ByteArray.empty view output, ?_, ?_⟩
  · simp [selectedOutputMessage, notNone, single, target, selected]
  · simpa using appendOutputView_size ByteArray.empty view output

private theorem appendJoinSplits_size (view : Zcash.Transaction.V3.View)
    (joinSplits : List Zcash.Pools.Sprout.Wire.View) (out : ByteArray)
    (widths : ∀ joinSplit ∈ joinSplits,
      (view.bytes.extract joinSplit.span.start joinSplit.span.stop).size = 1802) :
    (joinSplits.foldl
      (fun bytes joinSplit => bytes.fastAppend
        (view.bytes.extract joinSplit.span.start joinSplit.span.stop)) out).size =
      out.size + 1802 * joinSplits.length := by
  induction joinSplits generalizing out with
  | nil => simp
  | cons joinSplit joinSplits ih =>
    have headWidth := widths joinSplit (by simp)
    have tailWidths : ∀ rest ∈ joinSplits,
        (view.bytes.extract rest.span.start rest.span.stop).size = 1802 := by
      intro rest member
      exact widths rest (by simp [member])
    simp only [List.foldl_cons, List.length_cons]
    rw [ih _ tailWidths]
    simp only [ByteArray.fastAppend_eq, ByteArray.size_append, headWidth]
    omega

/-- Given the fixed BCTV14 span and fixed public-key facts supplied by the V3
source grammar, the present JoinSplit preimage is exactly `1802*n + 32`. -/
theorem joinSplitsMessage_size_of_widths {view : Zcash.Transaction.V3.View}
    {authorization : AuthorizationView}
    (present : view.authorization = some authorization)
    (widths : ∀ joinSplit ∈ view.joinSplits,
      (view.bytes.extract joinSplit.span.start joinSplit.span.stop).size = 1802)
    (publicKeyWidth : (authorization.publicKey.extract view.bytes).size = 32) :
    (joinSplitsMessage view).size = 1802 * view.joinSplits.length + 32 := by
  rw [joinSplitsMessage, present]
  change
    ((view.joinSplits.foldl
      (fun out joinSplit => out.fastAppend
        (view.bytes.extract joinSplit.span.start joinSplit.span.stop))
      ByteArray.empty).fastAppend (authorization.publicKey.extract view.bytes)).size =
      1802 * view.joinSplits.length + 32
  rw [ByteArray.fastAppend_eq, ByteArray.size_append]
  rw [appendJoinSplits_size view view.joinSplits ByteArray.empty widths, publicKeyWidth]
  have emptySize : ByteArray.empty.size = 0 := rfl
  omega

/-- On a valid nonempty V3 source, every complete BCTV14 record and the single
transaction-level public key have their required exact lengths. -/
theorem joinSplitsMessage_size_of_wire
    {cursor next : Cursor} {view : Zcash.Transaction.V3.View}
    (wire : Zcash.Transaction.V3.ViewWireSpec cursor view next)
    (nonempty : !view.joinSplits.isEmpty) :
    (joinSplitsMessage view).size = 1802 * view.joinSplits.length + 32 := by
  rcases wire with ⟨cursorEq, startEq, stopEq, afterVersion, afterGroup, afterInputs,
    afterOutputs, afterLock, afterExpiry, afterJoinSplits, version, group, selected,
    inputs, outputs, lock, expiryStart, expiry, joinSpec, authorizationSpec⟩
  have allFootprints := Zcash.Transaction.V3.ViewWireSpec.footprints
    ⟨cursorEq, startEq, stopEq, afterVersion, afterGroup, afterInputs, afterOutputs,
      afterLock, afterExpiry, afterJoinSplits, version, group, selected, inputs, outputs,
      lock, expiryStart, expiry, joinSpec, authorizationSpec⟩
  cases joins : view.joinSplits with
  | nil => simp [joins] at nonempty
  | cons joinSplit joinSplits =>
    cases auth : view.authorization with
    | none => simp [Zcash.Transaction.JoinSplitAuthorization.AuthorizationOptionWireSpec, joins, auth]
        at authorizationSpec
    | some authorization =>
      have authorizationWire : AuthorizationWireSpec afterJoinSplits authorization next := by
        simpa [Zcash.Transaction.JoinSplitAuthorization.AuthorizationOptionWireSpec, joins, auth]
          using authorizationSpec
      have widths : ∀ entry ∈ view.joinSplits,
          (view.bytes.extract entry.span.start entry.span.stop).size = 1802 := by
        intro entry member
        obtain ⟨first, last, entryWire, _, _, _, _⟩ :=
          joinSpec.member_range Zcash.Pools.Sprout.Wire.elementMinimum member
        have valid : entry.span.ValidFor view.bytes := by
          have footprint := allFootprints.2.2.2.1 entry member
          simpa [Zcash.Transaction.V3.View.bytes, cursorEq] using footprint.1
        calc
          (view.bytes.extract entry.span.start entry.span.stop).size = entry.span.length :=
            Span.extract_size valid
          _ = 1802 := by simpa [Zcash.Pools.Sprout.Wire.wireBytes] using entryWire.span_length
      obtain ⟨afterPublicKey, publicKeySpec, signatureSpec⟩ := authorizationWire
      have publicKeyValid : authorization.publicKey.ValidFor view.bytes := by
        have footprint := allFootprints.2.2.2.2 authorization auth
        simpa [Zcash.Transaction.V3.View.bytes, cursorEq] using footprint.1
      have publicKeyWidth : (authorization.publicKey.extract view.bytes).size = 32 := by
        rw [Span.extract_size publicKeyValid]
        exact bytesSpec_length publicKeySpec
      simpa [joins] using joinSplitsMessage_size_of_widths auth widths publicKeyWidth

private theorem appendDigest_size (out : ByteArray) (digest : Zcash.Primitives.Blake2b256.Digest) :
    (out.fastAppend digest.val).size = out.size + 32 := by
  simp [ByteArray.fastAppend_eq, digest.property]

private theorem finalFixedPrefix_size (view : Zcash.Transaction.V3.View) (context : Context)
    (prevouts sequences outputs joinSplits : Zcash.Primitives.Blake2b256.Digest) :
    (finalPrefix view context prevouts sequences outputs joinSplits).size = 148 := by
  have prevoutsSize := prevouts.property
  have sequencesSize := sequences.property
  have outputsSize := outputs.property
  have joinSplitsSize := joinSplits.property
  simp [finalPrefix, appendRawHashType, appendUInt32, ByteArray.fastAppend_eq, appendLE_size,
    prevoutsSize, sequencesSize, outputsSize, joinSplitsSize]

/-- The no-transparent-input final preimage is always exactly 148 bytes. -/
theorem finalMessage_noTransparentInput_size {view : Zcash.Transaction.V3.View}
    {context : Context} {prevouts sequences outputs joinSplits : Zcash.Primitives.Blake2b256.Digest}
    {message : ByteArray} (target : context.target = .noTransparentInput)
    (built : finalMessage view context prevouts sequences outputs joinSplits = some message) :
    message.size = 148 := by
  simp only [finalMessage, target, Option.some.injEq] at built
  subst message
  exact finalFixedPrefix_size view context prevouts sequences outputs joinSplits

/-- A transparent final preimage includes the selected outpoint and sequence
regardless of ANYONECANPAY or aggregate-sequence selection. -/
theorem finalMessage_transparent_size {view : Zcash.Transaction.V3.View}
    {context : Context} {prevouts sequences outputs joinSplits : Zcash.Primitives.Blake2b256.Digest}
    {index : Nat} {scriptCode : ByteArray} {amount : Int}
    {input : Zcash.Transaction.Transparent.Wire.InputView} {message : ByteArray}
    (target : context.target = .transparent index scriptCode amount)
    (selected : view.inputs[index]? = some input)
    (built : finalMessage view context prevouts sequences outputs joinSplits = some message) :
    message.size = 196 + compactSizeWidth scriptCode.size + scriptCode.size := by
  simp only [finalMessage, target, selected, Option.some.injEq] at built
  subst message
  simp only [appendUInt32]
  rw [appendLE_size, appendI64_size, appendVarBytes_size, appendOutPoint_size]
  have fixed := finalFixedPrefix_size view context prevouts sequences outputs joinSplits
  omega

/-- In particular, an empty script code has a one-byte CompactSize prefix, so
its transparent final preimage is 197 bytes. -/
theorem finalMessage_transparent_emptyScript_size {view : Zcash.Transaction.V3.View}
    {context : Context} {prevouts sequences outputs joinSplits : Zcash.Primitives.Blake2b256.Digest}
    {index : Nat} {amount : Int} {input : Zcash.Transaction.Transparent.Wire.InputView}
    {message : ByteArray}
    (target : context.target = .transparent index ByteArray.empty amount)
    (selected : view.inputs[index]? = some input)
    (built : finalMessage view context prevouts sequences outputs joinSplits = some message) :
    message.size = 197 := by
  have sized := finalMessage_transparent_size target selected built
  simpa [compactSizeWidth] using sized

end Zcash.Transaction.SignatureDigest.V3
