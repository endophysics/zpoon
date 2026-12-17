module

public import Zcash.Encoding.Fields.CompositionSpec
public import Zcash.Pools.Sapling.WireV4.Spec
public import Zcash.Pools.Sprout.Groth16Wire.Spec
public import Zcash.Transaction.Envelope.Spec
public import Zcash.Transaction.JoinSplitAuthorization.Spec
public import Zcash.Transaction.Transparent.Wire.Spec

@[expose] public section

namespace Zcash.Transaction.V4

open Zcash.Encoding.Fields
open Zcash.Transaction.JoinSplitAuthorization
open Zcash.Pools

def saplingV4GroupId : UInt32 := 0x892f2085

/-- The format selector uses just the retained discriminators, not expiry or money policy. -/
def SelectsV4 (version : VersionWord.Word) (groupId : UInt32) : Prop :=
  version.overwintered = true ∧ version.raw = 4 ∧ groupId = saplingV4GroupId

instance (version : VersionWord.Word) (groupId : UInt32) : Decidable (SelectsV4 version groupId) := by
  unfold SelectsV4
  infer_instance

/-- A complete V4 transaction, including all opaque proof and authorization bytes. -/
structure Value where
  version : VersionWord.Word
  groupId : UInt32
  inputs : List Transparent.Wire.Input
  outputs : List Transparent.Wire.Output
  lockTime : UInt32
  expiryHeight : UInt32
  saplingBalance : Int
  spends : List Sapling.WireV4.Spend.Value
  saplingOutputs : List Sapling.WireV4.Output.Value
  joinSplits : List Sprout.Groth16Wire.Value
  authorization : Option AuthorizationValue
  bindingSig : Option ByteArray
  deriving DecidableEq

/-- The raw view retains coordinates for opaque material in the bounded source. -/
structure View where
  cursor : Cursor
  span : Span
  version : VersionWord.Word
  groupId : UInt32
  inputs : List Transparent.Wire.InputView
  outputs : List Transparent.Wire.OutputView
  lockTime : UInt32
  expiryStart : Nat
  expiryHeight : UInt32
  balanceStart : Nat
  saplingBalance : Int
  spends : List Sapling.WireV4.Spend.View
  saplingOutputs : List Sapling.WireV4.Output.View
  joinSplits : List Sprout.Groth16Wire.View
  authorization : Option AuthorizationView
  bindingSig : Option Span
  deriving DecidableEq

namespace View

def bytes (view : View) : ByteArray := view.cursor.bytes

def next (view : View) : Cursor := { view.cursor with position := view.span.stop }

def groupSpan (view : View) : Span := ⟨view.span.start + 4, view.span.start + 8⟩

def expirySpan (view : View) : Span := ⟨view.expiryStart, view.expiryStart + 4⟩

def balanceSpan (view : View) : Span := ⟨view.balanceStart, view.balanceStart + 8⟩

def replaceSource (view : View) (replacement : Cursor) : View := { view with cursor := replacement }

def materialize (view : View) : Value where
  version := view.version
  groupId := view.groupId
  inputs := view.inputs.map (Transparent.Wire.InputView.materialize view.bytes)
  outputs := view.outputs.map (Transparent.Wire.OutputView.materialize view.bytes)
  lockTime := view.lockTime
  expiryHeight := view.expiryHeight
  saplingBalance := view.saplingBalance
  spends := view.spends.map (Sapling.WireV4.Spend.View.materialize view.bytes)
  saplingOutputs := view.saplingOutputs.map (Sapling.WireV4.Output.View.materialize view.bytes)
  joinSplits := view.joinSplits.map (Sprout.Groth16Wire.View.materialize view.bytes)
  authorization := view.authorization.map (AuthorizationView.materialize view.bytes)
  bindingSig := view.bindingSig.map (·.extract view.bytes)

end View

/-- Operational element bounds; no consensus size, count or monetary conditions. -/
structure Budget where
  inputs : Nat
  outputs : Nat
  spends : Nat
  saplingOutputs : Nat
  joinSplits : Nat
  deriving DecidableEq

namespace Budget

def forCursor (cursor : Cursor) : Budget where
  inputs := cursor.remaining / 41
  outputs := cursor.remaining / 9
  spends := cursor.remaining / 384
  saplingOutputs := cursor.remaining / 948
  joinSplits := cursor.remaining / 1698

def Allows (budget : Budget) (view : View) : Prop :=
  view.inputs.length ≤ budget.inputs ∧ view.outputs.length ≤ budget.outputs ∧
  view.spends.length ≤ budget.spends ∧ view.saplingOutputs.length ≤ budget.saplingOutputs ∧
  view.joinSplits.length ≤ budget.joinSplits

end Budget

inductive Error where
  | envelope (error : Envelope.Error)
  | unsupported (envelope : Envelope.Value)
  | malformed (error : DecodeError)
  | resourceRefused
  deriving Repr, DecidableEq

/-- The final V4 tail is present only for a nonempty Sapling spend or output vector. -/
def BindingWireSpec (present : Bool) (cursor : Cursor) (signature : Option Span) (next : Cursor) : Prop :=
  match present, signature with
  | false, none => next = cursor
  | true, some sig => BytesSpec 64 cursor sig next
  | _, _ => False

def BindingWellFormed (present : Bool) (signature : Option ByteArray) : Prop :=
  match present, signature with
  | false, none => True
  | true, some sig => sig.size = 64
  | _, _ => False

instance (present : Bool) (signature : Option ByteArray) : Decidable (BindingWellFormed present signature) := by
  cases present <;> cases signature <;> unfold BindingWellFormed <;> infer_instance

/-- Independent field order after the selected envelope. In particular the signed
balance precedes both Sapling vectors, and binding authorization follows any
JoinSplit authorization. Neither condition depends on the interpreted balance. -/
def BodyWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  ∃ afterInputs afterOutputs afterLock afterExpiry afterBalance afterSpends afterSaplingOutputs
      afterJoinSplits afterAuthorization,
    CountedSpec Transparent.Wire.InputWireSpec cursor view.inputs afterInputs ∧
    CountedSpec Transparent.Wire.OutputWireSpec afterInputs view.outputs afterOutputs ∧
    Zcash.Encoding.Words.UInt32WireSpec afterOutputs view.lockTime afterLock ∧
    view.expiryStart = afterLock.position ∧
    Zcash.Encoding.Words.UInt32WireSpec afterLock view.expiryHeight afterExpiry ∧
    view.balanceStart = afterExpiry.position ∧
    I64Spec afterExpiry view.saplingBalance afterBalance ∧
    CountedSpec Sapling.WireV4.Spend.ViewWireSpec afterBalance view.spends afterSpends ∧
    CountedSpec Sapling.WireV4.Output.ViewWireSpec afterSpends view.saplingOutputs afterSaplingOutputs ∧
    CountedSpec Sprout.Groth16Wire.ViewWireSpec afterSaplingOutputs view.joinSplits afterJoinSplits ∧
    AuthorizationOptionWireSpec afterJoinSplits view.joinSplits view.authorization afterAuthorization ∧
    BindingWireSpec (decide (view.spends.length + view.saplingOutputs.length ≠ 0))
      afterAuthorization view.bindingSig next

def ViewWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  view.cursor = cursor ∧ view.span.start = cursor.position ∧ view.span.stop = next.position ∧
  ∃ afterEnvelope,
    Envelope.ViewWireSpec cursor
      ⟨⟨cursor.position, afterEnvelope.position⟩, ⟨view.version, some view.groupId⟩⟩ afterEnvelope ∧
    SelectsV4 view.version view.groupId ∧ BodyWireSpec afterEnvelope view next

def WireSpec (cursor : Cursor) (value : Value) (next : Cursor) : Prop :=
  ∃ view, ViewWireSpec cursor view next ∧ view.materialize = value

def Value.WellFormed (value : Value) : Prop :=
  SelectsV4 value.version value.groupId ∧ I64InRange value.saplingBalance ∧
  value.inputs.length ≤ maxCompactSize64 ∧ value.outputs.length ≤ maxCompactSize64 ∧
  value.spends.length ≤ maxCompactSize64 ∧ value.saplingOutputs.length ≤ maxCompactSize64 ∧
  value.joinSplits.length ≤ maxCompactSize64 ∧
  (∀ input ∈ value.inputs, input.WellFormed) ∧
  (∀ output ∈ value.outputs, output.WellFormed) ∧
  (∀ spend ∈ value.spends, spend.WellFormed) ∧
  (∀ output ∈ value.saplingOutputs, output.WellFormed) ∧
  (∀ joinSplit ∈ value.joinSplits, joinSplit.WellFormed) ∧
  AuthorizationWellFormed value.joinSplits value.authorization ∧
  BindingWellFormed (decide (value.spends.length + value.saplingOutputs.length ≠ 0)) value.bindingSig

instance (value : Value) : Decidable value.WellFormed := by
  unfold Value.WellFormed
  infer_instance

end Zcash.Transaction.V4
