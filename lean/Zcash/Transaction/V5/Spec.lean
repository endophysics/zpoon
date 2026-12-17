module

public import Zcash.Pools.Orchard.WireV5.Spec
public import Zcash.Pools.Sapling.WireV5.Spec
public import Zcash.Transaction.Envelope.Spec
public import Zcash.Transaction.Transparent.Wire.Spec

@[expose] public section

namespace Zcash.Transaction.V5

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Pools

def nu5GroupId : UInt32 := 0x26a7270a

/-- The selected ZIP 225 representation, not a branch or era admission test. -/
def SelectsV5 (version : VersionWord.Word) (groupId : UInt32) : Prop :=
  version.overwintered = true ∧ version.raw = 5 ∧ groupId = nu5GroupId

instance (version : VersionWord.Word) (groupId : UInt32) : Decidable (SelectsV5 version groupId) := by
  unfold SelectsV5
  infer_instance

/-- Full physical fields, including opaque authorization bytes, for ZIP 225 only. -/
structure Value where
  version : VersionWord.Word
  groupId : UInt32
  branchId : UInt32
  lockTime : UInt32
  expiryHeight : UInt32
  inputs : List Transparent.Wire.Input
  outputs : List Transparent.Wire.Output
  sapling : Sapling.WireV5.Value
  orchard : Orchard.WireV5.Value
  deriving DecidableEq

/-- One backing array, retaining the exact physical interval and opaque field coordinates. -/
structure View where
  cursor : Cursor
  span : Span
  version : VersionWord.Word
  groupId : UInt32
  branchId : UInt32
  lockTime : UInt32
  expiryHeight : UInt32
  inputs : List Transparent.Wire.InputView
  outputs : List Transparent.Wire.OutputView
  sapling : Sapling.WireV5.View
  orchard : Orchard.WireV5.View
  deriving DecidableEq

namespace View

def bytes (view : View) : ByteArray := view.cursor.bytes

def next (view : View) : Cursor := { view.cursor with position := view.span.stop }

def versionSpan (view : View) : Span := ⟨view.span.start, view.span.start + 4⟩

def groupSpan (view : View) : Span := ⟨view.span.start + 4, view.span.start + 8⟩

def branchSpan (view : View) : Span := ⟨view.span.start + 8, view.span.start + 12⟩

def lockSpan (view : View) : Span := ⟨view.span.start + 12, view.span.start + 16⟩

def expirySpan (view : View) : Span := ⟨view.span.start + 16, view.span.start + 20⟩

def replaceSource (view : View) (replacement : Cursor) : View := { view with cursor := replacement }

def materialize (view : View) : Value where
  version := view.version
  groupId := view.groupId
  branchId := view.branchId
  lockTime := view.lockTime
  expiryHeight := view.expiryHeight
  inputs := view.inputs.map (Transparent.Wire.InputView.materialize view.bytes)
  outputs := view.outputs.map (Transparent.Wire.OutputView.materialize view.bytes)
  sapling := view.sapling.materialize view.bytes
  orchard := view.orchard.materialize view.bytes

end View

/-- Resource limits, independent of activation, message policy, or consensus. -/
structure Budget where
  inputs : Nat
  outputs : Nat
  spends : Nat
  saplingOutputs : Nat
  actions : Nat
  orchardProofBytes : Nat
  deriving DecidableEq

namespace Budget

def forCursor (cursor : Cursor) : Budget where
  inputs := cursor.remaining / 41
  outputs := cursor.remaining / 9
  spends := cursor.remaining / 96
  saplingOutputs := cursor.remaining / 756
  actions := cursor.remaining / 820
  orchardProofBytes := cursor.remaining

def Allows (budget : Budget) (view : View) : Prop :=
  view.inputs.length ≤ budget.inputs ∧ view.outputs.length ≤ budget.outputs ∧
  view.sapling.spends.length ≤ budget.spends ∧ view.sapling.outputs.length ≤ budget.saplingOutputs ∧
  view.orchard.actions.length ≤ budget.actions ∧ view.orchard.proofLength ≤ budget.orchardProofBytes

end Budget

inductive Error where
  | envelope (error : Envelope.Error)
  | unsupported (envelope : Envelope.Value)
  | malformed (error : DecodeError)
  | resourceRefused
  deriving Repr, DecidableEq

/-- Three independent little-endian words, then the transparent and shielded regions.
The embedded branch is neither selected by nor interpreted as a known upgrade. -/
def BodyWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  ∃ afterBranch afterLock afterExpiry afterInputs afterOutputs afterSapling,
    UInt32WireSpec cursor view.branchId afterBranch ∧
    UInt32WireSpec afterBranch view.lockTime afterLock ∧
    UInt32WireSpec afterLock view.expiryHeight afterExpiry ∧
    CountedSpec Transparent.Wire.InputWireSpec afterExpiry view.inputs afterInputs ∧
    CountedSpec Transparent.Wire.OutputWireSpec afterInputs view.outputs afterOutputs ∧
    Sapling.WireV5.ViewWireSpec afterOutputs view.sapling afterSapling ∧
    Orchard.WireV5.ViewWireSpec afterSapling view.orchard next

/-- The physical V5 front is neutral in the selected version/group pair.  It
retains the flagged envelope followed by the common body through Orchard. -/
def FrontWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  view.cursor = cursor ∧ view.span.start = cursor.position ∧ view.span.stop = next.position ∧
  ∃ afterEnvelope,
    Envelope.ViewWireSpec cursor
      ⟨⟨cursor.position, afterEnvelope.position⟩, ⟨view.version, some view.groupId⟩⟩ afterEnvelope ∧
    BodyWireSpec afterEnvelope view next

def ViewWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  view.cursor = cursor ∧ view.span.start = cursor.position ∧ view.span.stop = next.position ∧
  ∃ afterEnvelope,
    Envelope.ViewWireSpec cursor
      ⟨⟨cursor.position, afterEnvelope.position⟩, ⟨view.version, some view.groupId⟩⟩ afterEnvelope ∧
    SelectsV5 view.version view.groupId ∧ BodyWireSpec afterEnvelope view next

def WireSpec (cursor : Cursor) (value : Value) (next : Cursor) : Prop :=
  ∃ view, ViewWireSpec cursor view next ∧ view.materialize = value

def Value.WellFormed (value : Value) : Prop :=
  SelectsV5 value.version value.groupId ∧
  value.inputs.length ≤ maxCompactSize64 ∧ value.outputs.length ≤ maxCompactSize64 ∧
  (∀ input ∈ value.inputs, input.WellFormed) ∧
  (∀ output ∈ value.outputs, output.WellFormed) ∧
  value.sapling.WellFormed ∧ value.orchard.WellFormed

/-- Writer conditions for the version-neutral physical front. -/
def Value.FrontWellFormed (value : Value) : Prop :=
  value.version.overwintered = true ∧
  value.inputs.length ≤ maxCompactSize64 ∧ value.outputs.length ≤ maxCompactSize64 ∧
  (∀ input ∈ value.inputs, input.WellFormed) ∧
  (∀ output ∈ value.outputs, output.WellFormed) ∧
  value.sapling.WellFormed ∧ value.orchard.WellFormed

instance (value : Value) : Decidable value.FrontWellFormed := by
  unfold Value.FrontWellFormed
  infer_instance

instance (value : Value) : Decidable value.WellFormed := by
  unfold Value.WellFormed
  infer_instance

end Zcash.Transaction.V5
