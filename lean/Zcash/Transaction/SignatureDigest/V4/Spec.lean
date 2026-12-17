module

public import Zcash.Transaction.SignatureDigest.V4.Context
public import Zcash.Transaction.SignatureDigest.V3.Spec

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V4

open Zcash.Encoding.Fields
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.SignatureDigest.V3

private def person (values : List Nat) (width : values.length = 16) : Personalization :=
  ⟨ascii values, by simpa [ascii] using width⟩

@[no_expose]
def saplingSpendsPersonalization : Personalization :=
  person [90, 99, 97, 115, 104, 83, 83, 112, 101, 110, 100, 115, 72, 97, 115, 104] rfl

/-- ZIP 243 personalizes complete Sapling Output descriptions separately. -/
@[no_expose]
def saplingOutputsPersonalization : Personalization :=
  person [90, 99, 97, 115, 104, 83, 79, 117, 116, 112, 117, 116, 72, 97, 115, 104] rfl

/-- The transparent component relations reuse the ZIP 143 field encodings; V4
only changes the transaction-wide commitment layout. -/
abbrev OutPointBytes := Zcash.Transaction.SignatureDigest.V3.OutPointBytes
abbrev OutPointFields := Zcash.Transaction.SignatureDigest.V3.OutPointFields
abbrev SequenceFields := Zcash.Transaction.SignatureDigest.V3.SequenceFields
abbrev LEBytes := Zcash.Transaction.SignatureDigest.V3.LEBytes
abbrev UInt32Bytes := Zcash.Transaction.SignatureDigest.V3.UInt32Bytes
abbrev I64Bytes := Zcash.Transaction.SignatureDigest.V3.I64Bytes
abbrev CompactSizeBytes := Zcash.Transaction.SignatureDigest.V3.CompactSizeBytes
abbrev OrderedJoin := Zcash.Transaction.SignatureDigest.V3.OrderedJoin
abbrev DigestBytes := Zcash.Transaction.SignatureDigest.V3.DigestBytes
abbrev FinalPersonalization := Zcash.Transaction.SignatureDigest.V3.FinalPersonalization

/-- A transparent output commits its signed raw amount, canonical script length,
and exact script bytes; no vector count is present. -/
def OutputBytes (view : Zcash.Transaction.V4.View)
    (output : Zcash.Transaction.Transparent.Wire.OutputView) (bytes : ByteArray) : Prop :=
  ∃ value scriptLength,
    I64Bytes output.value value ∧
      CompactSizeBytes (output.scriptPubKey.extract view.bytes).size scriptLength ∧
      OrderedJoin [value, scriptLength, output.scriptPubKey.extract view.bytes] bytes

inductive OutputFields (view : Zcash.Transaction.V4.View) :
    List Zcash.Transaction.Transparent.Wire.OutputView → List ByteArray → Prop where
  | nil : OutputFields view [] []
  | cons {output outputs bytes fields} :
      OutputBytes view output bytes →
      OutputFields view outputs fields →
      OutputFields view (output :: outputs) (bytes :: fields)

/-- The exact original V4 Groth16 JoinSplit intervals, in transaction order. -/
inductive JoinSplitFields (view : Zcash.Transaction.V4.View) :
    List Zcash.Pools.Sprout.Groth16Wire.View → List ByteArray → Prop where
  | nil : JoinSplitFields view [] []
  | cons {joinSplit joinSplits bytes fields} :
      bytes = view.bytes.extract joinSplit.span.start joinSplit.span.stop →
      JoinSplitFields view joinSplits fields →
      JoinSplitFields view (joinSplit :: joinSplits) (bytes :: fields)

/-- A Spend contribution stops before its 64-byte authorization signature. -/
inductive SaplingSpendFields (view : Zcash.Transaction.V4.View) :
    List Zcash.Pools.Sapling.WireV4.Spend.View → List ByteArray → Prop where
  | nil : SaplingSpendFields view [] []
  | cons {spend spends bytes fields} :
      bytes = view.bytes.extract spend.span.start (spend.span.stop - 64) →
      SaplingSpendFields view spends fields →
      SaplingSpendFields view (spend :: spends) (bytes :: fields)

/-- A Sapling Output contribution is its complete canonical original interval. -/
inductive SaplingOutputFields (view : Zcash.Transaction.V4.View) :
    List Zcash.Pools.Sapling.WireV4.Output.View → List ByteArray → Prop where
  | nil : SaplingOutputFields view [] []
  | cons {output outputs bytes fields} :
      bytes = view.bytes.extract output.span.start output.span.stop →
      SaplingOutputFields view outputs fields →
      SaplingOutputFields view (output :: outputs) (bytes :: fields)

def PrevoutsMessage (view : Zcash.Transaction.V4.View) (bytes : ByteArray) : Prop :=
  ∃ fields, OutPointFields view.inputs fields ∧ OrderedJoin fields bytes

def SequenceMessage (view : Zcash.Transaction.V4.View) (bytes : ByteArray) : Prop :=
  ∃ fields, SequenceFields view.inputs fields ∧ OrderedJoin fields bytes

def OutputsMessage (view : Zcash.Transaction.V4.View) (bytes : ByteArray) : Prop :=
  ∃ fields, OutputFields view view.outputs fields ∧ OrderedJoin fields bytes

/-- NONE, no-input SINGLE, and missing SINGLE output select no message; all-like
mode selects every output, including an empty vector. -/
def SelectedOutputMessage (view : Zcash.Transaction.V4.View) (context : Context)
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

def JoinSplitsMessage (view : Zcash.Transaction.V4.View) (bytes : ByteArray) : Prop :=
  ∃ descriptions publicKey,
    JoinSplitFields view view.joinSplits descriptions ∧
      (match view.authorization with
      | none => False
      | some authorization => publicKey = authorization.publicKey.extract view.bytes) ∧
      OrderedJoin (descriptions ++ [publicKey]) bytes

def SaplingSpendsMessage (view : Zcash.Transaction.V4.View) (bytes : ByteArray) : Prop :=
  ∃ fields, SaplingSpendFields view view.spends fields ∧ OrderedJoin fields bytes

def SaplingOutputsMessage (view : Zcash.Transaction.V4.View) (bytes : ByteArray) : Prop :=
  ∃ fields, SaplingOutputFields view view.saplingOutputs fields ∧ OrderedJoin fields bytes

/-- Final framing has all six component slots, preserving literal zero digests
for disabled components and the raw 32-bit hash-type word. -/
def FinalMessage (view : Zcash.Transaction.V4.View) (context : Context)
    (prevouts sequences outputs joinSplits saplingSpends saplingOutputs : Digest)
    (bytes : ByteArray) : Prop :=
  ∃ header group previous sequencesBytes outputsBytes joinSplitsBytes spendsBytes outputsSaplingBytes
      lock expiry balance rawHashType suffix,
    LEBytes 4 view.version.original.toNat header ∧
      UInt32Bytes view.groupId group ∧
      DigestBytes prevouts previous ∧
      DigestBytes sequences sequencesBytes ∧
      DigestBytes outputs outputsBytes ∧
      DigestBytes joinSplits joinSplitsBytes ∧
      DigestBytes saplingSpends spendsBytes ∧
      DigestBytes saplingOutputs outputsSaplingBytes ∧
      UInt32Bytes view.lockTime lock ∧
      UInt32Bytes view.expiryHeight expiry ∧
      I64Bytes view.saplingBalance balance ∧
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
        ([header, group, previous, sequencesBytes, outputsBytes, joinSplitsBytes, spendsBytes,
          outputsSaplingBytes, lock, expiry, balance, rawHashType] ++ suffix)
        bytes

/-- The raw context validates only representability and the required JoinSplit
public key. It neither performs script verification nor authorizes a spend. -/
def ContextValid (view : Zcash.Transaction.V4.View) (context : Context) : Prop :=
  (view.joinSplits.isEmpty = true ∨ view.authorization.isSome) ∧
    match context.target with
    | .noTransparentInput => True
    | .transparent index scriptCode amount =>
      index < view.inputs.length ∧ scriptCode.size ≤ maxCompactSize64 ∧ I64InRange amount

/-- Component selection is independent of the primitive implementation.  The
last three components are selected only by their own nonempty collections. -/
def ComponentSelection (hash : Interpretation) (view : Zcash.Transaction.V4.View)
    (context : Context) (prevouts sequences outputs joinSplits saplingSpends saplingOutputs : Digest) : Prop :=
  (if anyoneCanPay context.rawHashType then prevouts = zero
    else ∃ bytes, PrevoutsMessage view bytes ∧ prevouts = hash prevoutsPersonalization bytes) ∧
  (if anyoneCanPay context.rawHashType || isNone context.rawHashType || isSingle context.rawHashType
    then sequences = zero
    else ∃ bytes, SequenceMessage view bytes ∧ sequences = hash sequencePersonalization bytes) ∧
  ((∃ bytes, SelectedOutputMessage view context bytes ∧ outputs = hash outputsPersonalization bytes) ∨
    ((¬ ∃ bytes, SelectedOutputMessage view context bytes) ∧ outputs = zero)) ∧
  (if view.joinSplits.isEmpty then joinSplits = zero
    else ∃ bytes, JoinSplitsMessage view bytes ∧ joinSplits = hash joinSplitsPersonalization bytes) ∧
  (if view.spends.isEmpty then saplingSpends = zero
    else ∃ bytes, SaplingSpendsMessage view bytes ∧
      saplingSpends = hash saplingSpendsPersonalization bytes) ∧
  (if view.saplingOutputs.isEmpty then saplingOutputs = zero
    else ∃ bytes, SaplingOutputsMessage view bytes ∧
      saplingOutputs = hash saplingOutputsPersonalization bytes)

/-- Independent ZIP 243 source semantics.  A V4 grammar witness makes the
original source, including the signed balance and opaque ranges, explicit. -/
def DigestSpec (hash : Interpretation) (view : Zcash.Transaction.V4.View)
    (context : Context) (digest : Digest) : Prop :=
  Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next ∧
    ContextValid view context ∧
    ∃ prevouts sequences outputs joinSplits saplingSpends saplingOutputs finalPerson message,
      ComponentSelection hash view context prevouts sequences outputs joinSplits saplingSpends saplingOutputs ∧
      FinalPersonalization context.branchId finalPerson ∧
      FinalMessage view context prevouts sequences outputs joinSplits saplingSpends saplingOutputs message ∧
      digest = hash finalPerson message

/-- Only the retained outpoint and sequence of the selected transparent input.
An omitted target has no such fields. -/
def SelectedInputFieldsAgree (left right : Zcash.Transaction.V4.View) (context : Context) : Prop :=
  match context.target with
  | .noTransparentInput => True
  | .transparent index _ _ =>
    (left.inputs[index]?.map fun input => (input.previousOutput, input.sequence)) =
      (right.inputs[index]?.map fun input => (input.previousOutput, input.sequence))

/-- Equality of exactly the selected source fields; not equality of views,
their backing storage, or any result of cryptography. Each shielded relation
compares its committed payload only, not its associated signature. -/
structure CommittedFieldsAgree (left right : Zcash.Transaction.V4.View) (context : Context) : Prop where
  header : left.version.original = right.version.original
  group : left.groupId = right.groupId
  lock : left.lockTime = right.lockTime
  expiry : left.expiryHeight = right.expiryHeight
  balance : left.saplingBalance = right.saplingBalance
  input : SelectedInputFieldsAgree left right context
  prevouts : anyoneCanPay context.rawHashType = false →
    ∀ bytes, PrevoutsMessage left bytes ↔ PrevoutsMessage right bytes
  sequence : (anyoneCanPay context.rawHashType || isNone context.rawHashType || isSingle context.rawHashType) = false →
    ∀ bytes, SequenceMessage left bytes ↔ SequenceMessage right bytes
  outputs : ∀ bytes, SelectedOutputMessage left context bytes ↔ SelectedOutputMessage right context bytes
  joinSplitPresence : left.joinSplits.isEmpty = right.joinSplits.isEmpty
  joinSplits : ∀ bytes, JoinSplitsMessage left bytes ↔ JoinSplitsMessage right bytes
  spendPresence : left.spends.isEmpty = right.spends.isEmpty
  spends : ∀ bytes, SaplingSpendsMessage left bytes ↔ SaplingSpendsMessage right bytes
  saplingOutputPresence : left.saplingOutputs.isEmpty = right.saplingOutputs.isEmpty
  saplingOutputs : ∀ bytes, SaplingOutputsMessage left bytes ↔ SaplingOutputsMessage right bytes

end Zcash.Transaction.SignatureDigest.V4
