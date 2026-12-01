import Lean.Elab.Tactic.Omega
import Zcash.Transaction.V3.SourceBytesProofs
import Zcash.Transaction.V3.LayoutProofs
import Zcash.Transaction.SignatureDigest.V3.Spec

namespace Zcash.Transaction.SignatureDigest.V3

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Transaction.JoinSplitAuthorization

/-- `At value index values` is an ordinal witness, not merely membership.  It
therefore continues to distinguish equal values occurring at separate original
wire coordinates. -/
inductive At {α : Type} (value : α) : Nat → List α → Prop where
  | zero (tail : List α) : At value 0 (value :: tail)
  | succ {index : Nat} {head : α} {tail : List α} :
      At value index tail → At value (index + 1) (head :: tail)

/-- The selected element of an independently traversed sequence together with
its exact prefix and suffix traversals.  This is deliberately stronger than a
membership witness: `leadingValues.length` fixes the original occurrence. -/
def IndexedElement {α : Type} (element : Cursor → α → Cursor → Prop)
    (cursor next : Cursor) (values : List α) (index : Nat) (value : α) : Prop :=
  ∃ leadingValues suffix before after,
    values = leadingValues ++ value :: suffix ∧
    leadingValues.length = index ∧
    Steps element leadingValues.length cursor leadingValues before ∧
    element before value after ∧
    Steps element suffix.length after suffix next

namespace Steps

/-- Split an independently ordered traversal at its exact ordinal occurrence. -/
theorem indexed {α : Type} {element : Cursor → α → Cursor → Prop}
    {count : Nat} {cursor next : Cursor} {values : List α}
    (steps : Steps element count cursor values next) {index : Nat} {value : α}
    (chosen : At value index values) :
    IndexedElement element cursor next values index value := by
  induction steps generalizing index value with
  | nil => cases chosen
  | @cons count cursor after next head tailValues entry tail induction =>
      cases chosen with
      | zero =>
          exact ⟨[], tailValues, cursor, after, by simp, rfl, .nil _, entry, by
            simpa [tail.length_eq] using tail⟩
      | succ chosen =>
          obtain ⟨leadingValues, suffix, before, selectedAfter, decomposition, prefixLength,
            leading, selected, trailing⟩ := induction chosen
          refine ⟨head :: leadingValues, suffix, before, selectedAfter, ?_, ?_, ?_, selected, trailing⟩
          · simp [decomposition]
          · simp [prefixLength]
          · simpa using Steps.cons entry leading

end Steps

namespace CountedSpec

/-- A canonical counted grammar covers the selected ordinal by an independent
prefix/element/suffix replay. -/
theorem indexed {α : Type} {element : Cursor → α → Cursor → Prop}
    {cursor next : Cursor} {values : List α} (source : CountedSpec element cursor values next)
    {index : Nat} {value : α} (chosen : At value index values) :
    ∃ afterCount, CompactSize64Spec cursor values.length afterCount ∧
      IndexedElement element afterCount next values index value := by
  rcases source with ⟨count, afterCount, counted, length, steps⟩
  refine ⟨afterCount, ?_, ?_⟩
  · rw [length]
    exact counted
  · exact Zcash.Transaction.SignatureDigest.V3.Steps.indexed steps chosen

end CountedSpec

/-- The exact outpoint bytes selected from an input source record. -/
def inputOutpointBytes (input : Zcash.Transaction.Transparent.Wire.InputView) : ByteArray :=
  input.previousOutput.hash.toWireBytes ++
    appendUInt32 ByteArray.empty input.previousOutput.index

/-- The exact sequence bytes selected from an input source record. -/
def inputSequenceBytes (input : Zcash.Transaction.Transparent.Wire.InputView) : ByteArray :=
  appendUInt32 ByteArray.empty input.sequence

end Zcash.Transaction.SignatureDigest.V3

namespace Zcash.Transaction.Transparent.Wire

open Zcash.Encoding.Fields
open Zcash.Encoding.Words

/-- An input grammar exposes the two ZIP-143 input fields at their original
coordinates.  The script range is retained only as the gap between them. -/
theorem InputWireSpec.commitment_fields {cursor next : Cursor} {input : InputView}
    (source : InputWireSpec cursor input next) :
    ∃ afterHash afterIndex afterScript,
      Hash32WireSpec cursor input.previousOutput.hash afterHash ∧
      UInt32WireSpec afterHash input.previousOutput.index afterIndex ∧
      VarBytesSpec afterIndex input.scriptSig afterScript ∧
      UInt32WireSpec afterScript input.sequence next ∧
      cursor.bytes.extract cursor.position afterIndex.position =
        Zcash.Transaction.SignatureDigest.V3.inputOutpointBytes input ∧
      cursor.bytes.extract afterScript.position next.position =
        Zcash.Transaction.SignatureDigest.V3.inputSequenceBytes input := by
  rcases source with ⟨afterHash, afterIndex, afterScript, hash, index, script, sequence⟩
  obtain ⟨hashRaw, hashLE, hashValue⟩ := hash
  obtain ⟨indexRaw, indexLE, indexValue⟩ := index
  obtain ⟨sequenceRaw, sequenceLE, sequenceValue⟩ := sequence
  obtain ⟨scriptCount, afterCount, compact, scriptBytes⟩ := script
  obtain ⟨compactWidth, canonical, compactConsumes⟩ := compact
  let hashSpec : Hash32WireSpec cursor input.previousOutput.hash afterHash :=
    ⟨hashRaw, hashLE, hashValue⟩
  let indexSpec : UInt32WireSpec afterHash input.previousOutput.index afterIndex :=
    ⟨indexRaw, indexLE, indexValue⟩
  let sequenceSpec : UInt32WireSpec afterScript input.sequence next :=
    ⟨sequenceRaw, sequenceLE, sequenceValue⟩
  have afterHashBytes : afterHash.bytes = cursor.bytes := hashLE.1.bytes_eq
  have afterScriptBytes : afterScript.bytes = cursor.bytes := by
    calc
      afterScript.bytes = afterCount.bytes := scriptBytes.1.bytes_eq
      _ = afterIndex.bytes := compactConsumes.bytes_eq
      _ = afterHash.bytes := indexLE.1.bytes_eq
      _ = cursor.bytes := hashLE.1.bytes_eq
  have hashOrder : cursor.position ≤ afterHash.position := by
    rw [hashLE.1.position_eq]
    omega
  have indexOrder : afterHash.position ≤ afterIndex.position := by
    rw [indexLE.1.position_eq]
    omega
  have outpointSplit :
      cursor.bytes.extract cursor.position afterIndex.position =
        cursor.bytes.extract cursor.position afterHash.position ++
          cursor.bytes.extract afterHash.position afterIndex.position :=
    ByteArray.extract_eq_extract_append_extract afterHash.position hashOrder indexOrder
  refine ⟨afterHash, afterIndex, afterScript, hashSpec, indexSpec,
    ⟨scriptCount, afterCount, ⟨compactWidth, canonical, compactConsumes⟩, scriptBytes⟩,
    sequenceSpec, ?_, ?_⟩
  · unfold Zcash.Transaction.SignatureDigest.V3.inputOutpointBytes
    calc
      cursor.bytes.extract cursor.position afterIndex.position =
          cursor.bytes.extract cursor.position afterHash.position ++
            cursor.bytes.extract afterHash.position afterIndex.position := outpointSplit
      _ = input.previousOutput.hash.toWireBytes ++
            afterHash.bytes.extract afterHash.position afterIndex.position := by
        rw [Hash32WireSpec.source_extract_eq_toWireBytes hashSpec, afterHashBytes]
      _ = input.previousOutput.hash.toWireBytes ++
            appendUInt32 ByteArray.empty input.previousOutput.index := by
        rw [← appendUInt32_extract_of_spec indexSpec]
  · unfold Zcash.Transaction.SignatureDigest.V3.inputSequenceBytes
    calc
      cursor.bytes.extract afterScript.position next.position =
          afterScript.bytes.extract afterScript.position next.position := by rw [afterScriptBytes]
      _ = appendUInt32 ByteArray.empty input.sequence :=
        (appendUInt32_extract_of_spec sequenceSpec).symm

/-- A complete transparent output commitment is the exact original output
interval, including the signed value, canonical script length, and script bytes. -/
theorem OutputWireSpec.complete_original {cursor next : Cursor} {output : OutputView}
    (source : OutputWireSpec cursor output next) :
    cursor.bytes.extract cursor.position next.position =
      appendOutput ByteArray.empty (OutputView.materialize cursor.bytes output) :=
  output_append_extract source

end Zcash.Transaction.Transparent.Wire

namespace Zcash.Pools.Sprout.Wire

open Zcash.Encoding.Fields

/-- A BCTV14 description commitment is the exact original 1,802-byte record,
including its opaque proof and ciphertext fields. -/
theorem ViewWireSpec.complete_original {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    cursor.bytes.extract cursor.position next.position =
      append ByteArray.empty (View.materialize cursor.bytes view) :=
  source.append_reconstruct.symm

end Zcash.Pools.Sprout.Wire

namespace Zcash.Transaction.V3

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Transaction.JoinSplitAuthorization

/-- The V3 grammar supplies an independent ordinal source replay for every
selected transparent input. -/
theorem ViewWireSpec.input_indexed {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) {index : Nat}
    {input : Zcash.Transaction.Transparent.Wire.InputView}
    (chosen : Zcash.Transaction.SignatureDigest.V3.At input index view.inputs) :
    ∃ afterGroup afterInputs afterCount,
      CountedSpec Zcash.Transaction.Transparent.Wire.InputWireSpec afterGroup view.inputs afterInputs ∧
      CompactSize64Spec afterGroup view.inputs.length afterCount ∧
      Zcash.Transaction.SignatureDigest.V3.IndexedElement
        Zcash.Transaction.Transparent.Wire.InputWireSpec afterCount afterInputs
          view.inputs index input := by
  rcases source with ⟨cursorEq, startEq, stopEq, afterVersion, afterGroup, afterInputs,
    afterOutputs, afterLock, afterExpiry, afterJoins, version, group, selected, inputs, outputs,
    lock, expiryStart, expiry, joins, authorization⟩
  obtain ⟨afterCount, counted, indexed⟩ :=
    Zcash.Transaction.SignatureDigest.V3.CountedSpec.indexed inputs chosen
  exact ⟨afterGroup, afterInputs, afterCount, inputs, counted, indexed⟩

/-- The V3 grammar supplies an independent ordinal source replay for every
selected transparent output. -/
theorem ViewWireSpec.output_indexed {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) {index : Nat}
    {output : Zcash.Transaction.Transparent.Wire.OutputView}
    (chosen : Zcash.Transaction.SignatureDigest.V3.At output index view.outputs) :
    ∃ afterInputs afterOutputs afterCount,
      CountedSpec Zcash.Transaction.Transparent.Wire.OutputWireSpec afterInputs view.outputs afterOutputs ∧
      CompactSize64Spec afterInputs view.outputs.length afterCount ∧
      Zcash.Transaction.SignatureDigest.V3.IndexedElement
        Zcash.Transaction.Transparent.Wire.OutputWireSpec afterCount afterOutputs
          view.outputs index output := by
  rcases source with ⟨cursorEq, startEq, stopEq, afterVersion, afterGroup, afterInputs,
    afterOutputs, afterLock, afterExpiry, afterJoins, version, group, selected, inputs, outputs,
    lock, expiryStart, expiry, joins, authorization⟩
  obtain ⟨afterCount, counted, indexed⟩ :=
    Zcash.Transaction.SignatureDigest.V3.CountedSpec.indexed outputs chosen
  exact ⟨afterInputs, afterOutputs, afterCount, outputs, counted, indexed⟩

/-- The V3 grammar supplies an independent ordinal source replay for every
selected BCTV14 JoinSplit description. -/
theorem ViewWireSpec.joinSplit_indexed {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) {index : Nat}
    {joinSplit : Zcash.Pools.Sprout.Wire.View}
    (chosen : Zcash.Transaction.SignatureDigest.V3.At joinSplit index view.joinSplits) :
    ∃ afterExpiry afterJoins afterCount,
      CountedSpec Zcash.Pools.Sprout.Wire.ViewWireSpec afterExpiry view.joinSplits afterJoins ∧
      CompactSize64Spec afterExpiry view.joinSplits.length afterCount ∧
      Zcash.Transaction.SignatureDigest.V3.IndexedElement
        Zcash.Pools.Sprout.Wire.ViewWireSpec afterCount afterJoins
          view.joinSplits index joinSplit := by
  rcases source with ⟨cursorEq, startEq, stopEq, afterVersion, afterGroup, afterInputs,
    afterOutputs, afterLock, afterExpiry, afterJoins, version, group, selected, inputs, outputs,
    lock, expiryStart, expiry, joins, authorization⟩
  obtain ⟨afterCount, counted, indexed⟩ :=
    Zcash.Transaction.SignatureDigest.V3.CountedSpec.indexed joins chosen
  exact ⟨afterExpiry, afterJoins, afterCount, joins, counted, indexed⟩

/-- Each final-message transaction scalar is still tied to its exact original
little-endian source range; none is regenerated from an interpreted policy. -/
theorem ViewWireSpec.raw_scalar_bytes {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) :
    ∃ afterVersion afterGroup afterOutputs afterLock afterExpiry,
      Zcash.Transaction.VersionWord.WireSpec cursor view.version afterVersion ∧
      UInt32WireSpec afterVersion view.groupId afterGroup ∧
      UInt32WireSpec afterOutputs view.lockTime afterLock ∧
      UInt32WireSpec afterLock view.expiryHeight afterExpiry ∧
      cursor.bytes.extract cursor.position afterVersion.position =
        Zcash.Transaction.VersionWord.append ByteArray.empty view.version ∧
      cursor.bytes.extract afterVersion.position afterGroup.position =
        appendUInt32 ByteArray.empty view.groupId ∧
      cursor.bytes.extract afterOutputs.position afterLock.position =
        appendUInt32 ByteArray.empty view.lockTime ∧
      cursor.bytes.extract afterLock.position afterExpiry.position =
        appendUInt32 ByteArray.empty view.expiryHeight := by
  rcases source with ⟨cursorEq, startEq, stopEq, afterVersion, afterGroup, afterInputs,
    afterOutputs, afterLock, afterExpiry, afterJoins, version, group, selected, inputs, outputs,
    lock, expiryStart, expiry, joins, authorization⟩
  obtain ⟨groupRaw, groupLE, groupValue⟩ := group
  obtain ⟨lockRaw, lockLE, lockValue⟩ := lock
  obtain ⟨expiryRaw, expiryLE, expiryValue⟩ := expiry
  let groupSpec : UInt32WireSpec afterVersion view.groupId afterGroup :=
    ⟨groupRaw, groupLE, groupValue⟩
  let lockSpec : UInt32WireSpec afterOutputs view.lockTime afterLock :=
    ⟨lockRaw, lockLE, lockValue⟩
  let expirySpec : UInt32WireSpec afterLock view.expiryHeight afterExpiry :=
    ⟨expiryRaw, expiryLE, expiryValue⟩
  have afterVersionBytes : afterVersion.bytes = cursor.bytes := version.1.1.bytes_eq
  have afterGroupBytes : afterGroup.bytes = cursor.bytes :=
    groupLE.1.bytes_eq.trans afterVersionBytes
  have afterInputsBytes : afterInputs.bytes = cursor.bytes :=
    (inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).2.1.trans afterGroupBytes
  have afterOutputsBytes : afterOutputs.bytes = cursor.bytes :=
    (outputs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum).2.1.trans afterInputsBytes
  have afterLockBytes : afterLock.bytes = cursor.bytes := lockLE.1.bytes_eq.trans afterOutputsBytes
  refine ⟨afterVersion, afterGroup, afterOutputs, afterLock, afterExpiry,
    version, groupSpec, lockSpec, expirySpec, ?_, ?_, ?_, ?_⟩
  · exact Zcash.Transaction.VersionWord.source_extract_eq_append _ _ _ version
  · calc
      cursor.bytes.extract afterVersion.position afterGroup.position =
          afterVersion.bytes.extract afterVersion.position afterGroup.position := by
        rw [afterVersionBytes]
      _ = appendUInt32 ByteArray.empty view.groupId :=
        (appendUInt32_extract_of_spec groupSpec).symm
  · calc
      cursor.bytes.extract afterOutputs.position afterLock.position =
          afterOutputs.bytes.extract afterOutputs.position afterLock.position := by
        rw [afterOutputsBytes]
      _ = appendUInt32 ByteArray.empty view.lockTime :=
        (appendUInt32_extract_of_spec lockSpec).symm
  · calc
      cursor.bytes.extract afterLock.position afterExpiry.position =
          afterLock.bytes.extract afterLock.position afterExpiry.position := by
        rw [afterLockBytes]
      _ = appendUInt32 ByteArray.empty view.expiryHeight :=
        (appendUInt32_extract_of_spec expirySpec).symm

/-- A present V3 JoinSplit authorization exposes the transaction-level public
key at its original 32-byte interval.  The adjacent signature is deliberately
not part of this source result. -/
theorem ViewWireSpec.joinSplit_public_key_source {cursor next : Cursor} {view : View}
    (source : ViewWireSpec cursor view next) (present : view.authorization.isSome) :
    ∃ authorization afterJoins afterPublicKey,
      view.authorization = some authorization ∧
      BytesSpec 32 afterJoins authorization.publicKey afterPublicKey ∧
      afterJoins.bytes = cursor.bytes ∧
      authorization.publicKey.extract cursor.bytes =
        cursor.bytes.extract afterJoins.position afterPublicKey.position := by
  rcases source with ⟨cursorEq, startEq, stopEq, afterVersion, afterGroup, afterInputs,
    afterOutputs, afterLock, afterExpiry, afterJoins, version, group, selected, inputs, outputs,
    lock, expiryStart, expiry, joins, tail⟩
  cases tailEq : view.authorization with
  | none => simp [tailEq] at present
  | some authorization =>
      have tailWire : AuthorizationWireSpec afterJoins authorization next := by
        cases joinsEq : view.joinSplits with
        | nil => simp [AuthorizationOptionWireSpec, joinsEq, tailEq] at tail
        | cons head rest =>
            simpa [AuthorizationOptionWireSpec, joinsEq, tailEq] using tail
      obtain ⟨afterPublicKey, publicKey, signature⟩ := tailWire
      obtain ⟨lockRaw, lockLE, lockValue⟩ := lock
      obtain ⟨expiryRaw, expiryLE, expiryValue⟩ := expiry
      have afterVersionBytes : afterVersion.bytes = cursor.bytes := version.1.1.bytes_eq
      obtain ⟨groupRaw, groupLE, groupValue⟩ := group.raw_eq_toNat
      have afterGroupBytes : afterGroup.bytes = cursor.bytes :=
        groupLE.1.bytes_eq.trans afterVersionBytes
      have afterInputsBytes : afterInputs.bytes = cursor.bytes :=
        (inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).2.1.trans afterGroupBytes
      have afterOutputsBytes : afterOutputs.bytes = cursor.bytes :=
        (outputs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum).2.1.trans afterInputsBytes
      have afterLockBytes : afterLock.bytes = cursor.bytes := lockLE.1.bytes_eq.trans afterOutputsBytes
      have afterExpiryBytes : afterExpiry.bytes = cursor.bytes := expiryLE.1.bytes_eq.trans afterLockBytes
      have afterJoinsBytes : afterJoins.bytes = cursor.bytes :=
        (joins.advances Zcash.Pools.Sprout.Wire.elementMinimum).2.1.trans afterExpiryBytes
      refine ⟨authorization, afterJoins, afterPublicKey, rfl, publicKey, afterJoinsBytes, ?_⟩
      calc
        authorization.publicKey.extract cursor.bytes =
            authorization.publicKey.extract afterJoins.bytes := by rw [afterJoinsBytes]
        _ = afterJoins.bytes.extract afterJoins.position afterPublicKey.position :=
          bytesSpec_extract publicKey
        _ = cursor.bytes.extract afterJoins.position afterPublicKey.position := by rw [afterJoinsBytes]

end Zcash.Transaction.V3

namespace Zcash.Transaction.SignatureDigest.V3

/-- Every digest relation contains a separately replayed V3 source grammar
witness; no whole-view round-trip is used to establish this fact. -/
theorem DigestSpec.source {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {view : Zcash.Transaction.V3.View} {context : Context}
    {digest : Zcash.Primitives.Blake2b256.Digest}
    (specified : DigestSpec hash view context digest) :
    Zcash.Transaction.V3.ViewWireSpec view.cursor view view.next :=
  specified.1


end Zcash.Transaction.SignatureDigest.V3

