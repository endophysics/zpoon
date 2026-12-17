module

public import Zcash.Primitives.Blake2b256.Batch.Spec
public import Zcash.Transaction.SignatureDigest.V3.Context

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V3

open Zcash.Encoding.Fields
open Zcash.Primitives.Blake2b256

def ascii (values : List Nat) : ByteArray :=
  (values.map UInt8.ofNat).toByteArray

private def person (values : List Nat) (width : values.length = 16) : Personalization :=
  ⟨ascii values, by
    simpa [ascii] using width⟩

/-- ZIP 143's four fixed component personalizations. -/
@[no_expose]
def prevoutsPersonalization : Personalization :=
  person [90, 99, 97, 115, 104, 80, 114, 101, 118, 111, 117, 116, 72, 97, 115, 104] rfl

@[no_expose]
def sequencePersonalization : Personalization :=
  person [90, 99, 97, 115, 104, 83, 101, 113, 117, 101, 110, 99, 72, 97, 115, 104] rfl

@[no_expose]
def outputsPersonalization : Personalization :=
  person [90, 99, 97, 115, 104, 79, 117, 116, 112, 117, 116, 115, 72, 97, 115, 104] rfl

@[no_expose]
def joinSplitsPersonalization : Personalization :=
  person [90, 99, 97, 115, 104, 74, 83, 112, 108, 105, 116, 115, 72, 97, 115, 104] rfl

def sigHashPrefix : ByteArray :=
  ascii [90, 99, 97, 115, 104, 83, 105, 103, 72, 97, 115, 104]

/-- A separately authored little-endian source encoder. The executable writer
uses `appendLE`; their correspondence belongs in the proof module. -/
def sourceLE : Nat → Nat → ByteArray
  | 0, _ => ByteArray.empty
  | width + 1, value =>
    (ByteArray.empty.push (UInt8.ofNat value)).fastAppend (sourceLE width (value / 256))

/-- Declarative fixed-width little-endian source bytes. -/
def LEBytes (width value : Nat) (bytes : ByteArray) : Prop :=
  LEValueInRange width value ∧ bytes = sourceLE width value

def UInt32Bytes (value : UInt32) (bytes : ByteArray) : Prop :=
  LEBytes 4 value.toNat bytes

/-- The existing `Hash32` wire-order byte projection is the complete opaque
outpoint-hash field, with no numeric or display-byte reversal. -/
def Hash32Bytes (value : Zcash.Types.Hash32) (bytes : ByteArray) : Prop :=
  bytes = value.toWireBytes

/-- An independent two's-complement source word. -/
def sourceI64Word (value : Int) : Nat :=
  (value % 18_446_744_073_709_551_616).toNat

def I64Bytes (value : Int) (bytes : ByteArray) : Prop :=
  I64InRange value ∧ bytes = sourceLE 8 (sourceI64Word value)

/-- The four canonical CompactSize layouts written through the separate source
encoder. -/
def sourceCompactSize (value : Nat) : ByteArray :=
  if value ≤ 252 then
    sourceLE 1 value
  else if value ≤ 65_535 then
    (sourceLE 1 253).fastAppend (sourceLE 2 value)
  else if value ≤ 4_294_967_295 then
    (sourceLE 1 254).fastAppend (sourceLE 4 value)
  else
    (sourceLE 1 255).fastAppend (sourceLE 8 value)

def CompactSizeBytes (value : Nat) (bytes : ByteArray) : Prop :=
  value ≤ maxCompactSize64 ∧ bytes = sourceCompactSize value

/-- Exact declarative ordered concatenation; source preimages name all fields
rather than evaluating the executor's plan. -/
inductive OrderedJoin : List ByteArray → ByteArray → Prop where
  | nil : OrderedJoin [] ByteArray.empty
  | cons {head : ByteArray} {tail : List ByteArray} {joined : ByteArray} :
      OrderedJoin tail joined → OrderedJoin (head :: tail) (head ++ joined)

/-- Only these projections choose ZIP 143 components. The raw word itself is
retained as a separately named final field. -/
def rawBase (rawHashType : UInt32) : Nat :=
  rawHashType.toNat % 32

def isNone (rawHashType : UInt32) : Bool :=
  decide (rawBase rawHashType = 2)

def isSingle (rawHashType : UInt32) : Bool :=
  decide (rawBase rawHashType = 3)

def anyoneCanPay (rawHashType : UInt32) : Bool :=
  decide ((rawHashType.toNat / 128) % 2 = 1)

def allLike (rawHashType : UInt32) : Bool :=
  !(isNone rawHashType || isSingle rawHashType)

def OutPointBytes (point : Zcash.Types.OutPoint) (bytes : ByteArray) : Prop :=
  ∃ hash index,
    Hash32Bytes point.hash hash ∧ UInt32Bytes point.index index ∧
      OrderedJoin [hash, index] bytes

def OutputBytes (view : Zcash.Transaction.V3.View)
    (output : Zcash.Transaction.Transparent.Wire.OutputView) (bytes : ByteArray) : Prop :=
  ∃ value scriptLength,
    I64Bytes output.value value ∧
      CompactSizeBytes (output.scriptPubKey.extract view.bytes).size scriptLength ∧
      OrderedJoin [value, scriptLength, output.scriptPubKey.extract view.bytes] bytes

inductive OutPointFields : List Zcash.Transaction.Transparent.Wire.InputView →
    List ByteArray → Prop where
  | nil : OutPointFields [] []
  | cons {input inputs bytes fields} :
      OutPointBytes input.previousOutput bytes →
      OutPointFields inputs fields →
      OutPointFields (input :: inputs) (bytes :: fields)

inductive SequenceFields : List Zcash.Transaction.Transparent.Wire.InputView →
    List ByteArray → Prop where
  | nil : SequenceFields [] []
  | cons {input inputs bytes fields} :
      UInt32Bytes input.sequence bytes →
      SequenceFields inputs fields →
      SequenceFields (input :: inputs) (bytes :: fields)

inductive OutputFields (view : Zcash.Transaction.V3.View) :
    List Zcash.Transaction.Transparent.Wire.OutputView → List ByteArray → Prop where
  | nil : OutputFields view [] []
  | cons {output outputs bytes fields} :
      OutputBytes view output bytes →
      OutputFields view outputs fields →
      OutputFields view (output :: outputs) (bytes :: fields)

inductive JoinSplitFields (view : Zcash.Transaction.V3.View) :
    List Zcash.Pools.Sprout.Wire.View → List ByteArray → Prop where
  | nil : JoinSplitFields view [] []
  | cons {joinSplit joinSplits bytes fields} :
      bytes = view.bytes.extract joinSplit.span.start joinSplit.span.stop →
      JoinSplitFields view joinSplits fields →
      JoinSplitFields view (joinSplit :: joinSplits) (bytes :: fields)

def PrevoutsMessage (view : Zcash.Transaction.V3.View) (bytes : ByteArray) : Prop :=
  ∃ fields, OutPointFields view.inputs fields ∧ OrderedJoin fields bytes

def SequenceMessage (view : Zcash.Transaction.V3.View) (bytes : ByteArray) : Prop :=
  ∃ fields, SequenceFields view.inputs fields ∧ OrderedJoin fields bytes

def OutputsMessage (view : Zcash.Transaction.V3.View) (bytes : ByteArray) : Prop :=
  ∃ fields, OutputFields view view.outputs fields ∧ OrderedJoin fields bytes

/-- SINGLE without a corresponding output and no-input SINGLE select literal
zero; a present empty all-like output vector still has a message witness. -/
def SelectedOutputMessage (view : Zcash.Transaction.V3.View) (context : Context)
    (bytes : ByteArray) : Prop :=
  if isNone context.rawHashType then
    False
  else if isSingle context.rawHashType then
    match context.target with
    | .noTransparentInput => False
    | .transparent index _ _ =>
      match view.outputs[index]? with
      | none => False
      | some output => OutputBytes view output bytes
  else
    OutputsMessage view bytes

/-- The JoinSplit component is complete BCTV14 descriptions followed only by
the transaction public key, never its signature. -/
def JoinSplitsMessage (view : Zcash.Transaction.V3.View) (bytes : ByteArray) : Prop :=
  ∃ descriptions publicKey,
    JoinSplitFields view view.joinSplits descriptions ∧
      (match view.authorization with
      | none => False
      | some authorization => publicKey = authorization.publicKey.extract view.bytes) ∧
      OrderedJoin (descriptions ++ [publicKey]) bytes

def DigestBytes (digest : Digest) (bytes : ByteArray) : Prop :=
  bytes = digest.val

def FinalPersonalization (branchId : UInt32) (personalization : Personalization) : Prop :=
  ∃ branch,
    LEBytes 4 branchId.toNat branch ∧
      OrderedJoin [sigHashPrefix, branch] personalization.val

/-- Exact ordered ZIP 143 final preimage, with the full unnormalized hash-type
word before the optional transparent suffix. -/
def FinalMessage (view : Zcash.Transaction.V3.View) (context : Context)
    (prevouts sequences outputs joinSplits : Digest) (bytes : ByteArray) : Prop :=
  ∃ header group previous sequencesBytes outputsBytes joinSplitsBytes lock expiry rawHashType suffix,
    LEBytes 4 view.version.original.toNat header ∧
      UInt32Bytes view.groupId group ∧
      DigestBytes prevouts previous ∧
      DigestBytes sequences sequencesBytes ∧
      DigestBytes outputs outputsBytes ∧
      DigestBytes joinSplits joinSplitsBytes ∧
      UInt32Bytes view.lockTime lock ∧
      UInt32Bytes view.expiryHeight expiry ∧
      UInt32Bytes context.rawHashType rawHashType ∧
      (match context.target with
      | .noTransparentInput => suffix = []
      | .transparent index scriptCode amount =>
        match view.inputs[index]? with
        | none => False
        | some input =>
          ∃ outpoint scriptLength spentAmount sequence,
            OutPointBytes input.previousOutput outpoint ∧
              CompactSizeBytes scriptCode.size scriptLength ∧
              I64Bytes amount spentAmount ∧
              UInt32Bytes input.sequence sequence ∧
              suffix = [outpoint, scriptLength, scriptCode, spentAmount, sequence]) ∧
      OrderedJoin
        ([header, group, previous, sequencesBytes, outputsBytes, joinSplitsBytes, lock, expiry,
          rawHashType] ++ suffix)
        bytes

def ContextValid (view : Zcash.Transaction.V3.View) (context : Context) : Prop :=
  (view.joinSplits.isEmpty = true ∨ view.authorization.isSome) ∧
    match context.target with
    | .noTransparentInput => True
    | .transparent index scriptCode amount =>
      index < view.inputs.length ∧ scriptCode.size ≤ maxCompactSize64 ∧ I64InRange amount

def ComponentSelection (hash : Interpretation) (view : Zcash.Transaction.V3.View)
    (context : Context) (prevouts sequences outputs joinSplits : Digest) : Prop :=
  (if anyoneCanPay context.rawHashType then prevouts = zero
    else ∃ bytes, PrevoutsMessage view bytes ∧ prevouts = hash prevoutsPersonalization bytes) ∧
  (if anyoneCanPay context.rawHashType || isNone context.rawHashType || isSingle context.rawHashType
    then sequences = zero
    else ∃ bytes, SequenceMessage view bytes ∧ sequences = hash sequencePersonalization bytes) ∧
  ((∃ bytes, SelectedOutputMessage view context bytes ∧
      outputs = hash outputsPersonalization bytes) ∨
    ((¬ ∃ bytes, SelectedOutputMessage view context bytes) ∧ outputs = zero)) ∧
  (if view.joinSplits.isEmpty then joinSplits = zero
    else ∃ bytes, JoinSplitsMessage view bytes ∧ joinSplits = hash joinSplitsPersonalization bytes)

/-- Independent source semantics. A wire witness is part of the relation, so
fabricated views never acquire an original-byte claim. -/
def DigestSpec (hash : Interpretation) (view : Zcash.Transaction.V3.View)
    (context : Context) (digest : Digest) : Prop :=
  Zcash.Transaction.V3.ViewWireSpec view.cursor view view.next ∧
    ContextValid view context ∧
    ∃ prevouts sequences outputs joinSplits finalPerson message,
      ComponentSelection hash view context prevouts sequences outputs joinSplits ∧
      FinalPersonalization context.branchId finalPerson ∧
      FinalMessage view context prevouts sequences outputs joinSplits message ∧
      digest = hash finalPerson message

end Zcash.Transaction.SignatureDigest.V3
