module

public import Zcash.Encoding.Fields.CompositionSpec
public import Zcash.Encoding.Words.Spec
public import Zcash.Pools.Sprout.Wire.Spec
public import Zcash.Transaction.Envelope.Spec
public import Zcash.Transaction.JoinSplitAuthorization.Spec
public import Zcash.Transaction.Transparent.Wire.Spec
public import Zcash.Transaction.VersionWord.Spec

@[expose] public section

namespace Zcash.Transaction.V3

open Zcash.Encoding.Fields
open Zcash.Transaction.JoinSplitAuthorization

/-- The exact Overwinter V3 version-group identifier retained on the wire. -/
def overwinterV3GroupId : UInt32 := UInt32.ofNat 0x03c48270

/-- The V3 body is selected only by the original flagged raw-three word and its
exact version-group identifier.  This is format identification, not expiry
admission. -/
def SelectsV3 (version : VersionWord.Word) (groupId : UInt32) : Prop :=
  version.overwintered = true ∧ version.raw = 3 ∧ groupId = overwinterV3GroupId

instance (version : VersionWord.Word) (groupId : UInt32) : Decidable (SelectsV3 version groupId) :=
  inferInstanceAs (Decidable (version.overwintered = true ∧ version.raw = 3 ∧
    groupId = overwinterV3GroupId))

/-- The complete value-level V3 transaction representation.  The original
version word, group identifier, and expiry field are source fields, never
reconstructed from policy. -/
structure Value where
  version : VersionWord.Word
  groupId : UInt32
  inputs : List Transparent.Wire.Input
  outputs : List Transparent.Wire.Output
  lockTime : UInt32
  expiryHeight : UInt32
  joinSplits : List Pools.Sprout.Wire.Value
  authorization : Option AuthorizationValue
deriving DecidableEq

/-- A lossless source view of a complete Overwinter V3 transaction. -/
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
  joinSplits : List Pools.Sprout.Wire.View
  authorization : Option AuthorizationView
deriving DecidableEq

namespace View

/-- The bounded backing source for this view. -/
def bytes (view : View) : ByteArray := view.cursor.bytes

/-- The grammar-derived endpoint of this transaction. -/
def next (view : View) : Cursor :=
  { view.cursor with position := view.span.stop }

/-- The fixed group identifier interval immediately follows the retained word. -/
def groupSpan (view : View) : Span :=
  ⟨view.cursor.position + 4, view.cursor.position + 8⟩

/-- The exact four-byte expiry interval retained by the decoder. -/
def expirySpan (view : View) : Span :=
  ⟨view.expiryStart, view.expiryStart + 4⟩

/-- Keep all recorded ranges while changing only the backing cursor. -/
def replaceSource (view : View) (replacement : Cursor) : View :=
  { view with cursor := replacement }

/-- Materialize opaque contents while retaining parsed scalar source fields. -/
def materialize (view : View) : Value :=
  { version := view.version
    groupId := view.groupId
    inputs := view.inputs.map (Transparent.Wire.InputView.materialize view.bytes)
    outputs := view.outputs.map (Transparent.Wire.OutputView.materialize view.bytes)
    lockTime := view.lockTime
    expiryHeight := view.expiryHeight
    joinSplits := view.joinSplits.map (Pools.Sprout.Wire.View.materialize view.bytes)
    authorization := view.authorization.map (AuthorizationView.materialize view.bytes) }

end View

/-- Operational traversal bounds derived from mandatory field minima.  They are
not consensus limits and do not impose an expiry policy. -/
structure Budget where
  inputs : Nat
  outputs : Nat
  joinSplits : Nat
deriving DecidableEq

namespace Budget

def forCursor (cursor : Cursor) : Budget :=
  { inputs := cursor.remaining / 41
    outputs := cursor.remaining / 9
    joinSplits := cursor.remaining / 1802 }

end Budget

/-- Public V3 decoding failures preserve envelope, unsupported-format, malformed
body, and local-resource distinctions. -/
inductive Error where
  | envelope (error : Envelope.Error)
  | unsupported (envelope : Envelope.Value)
  | malformed (error : DecodeError)
  | resourceRefused
deriving Repr, DecidableEq

/-- The independently ordered complete V3 source grammar.  It explicitly binds
the leading original word and group bytes before the selected V3 body. -/
def ViewWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  view.cursor = cursor ∧
  view.span.start = cursor.position ∧
  view.span.stop = next.position ∧
  ∃ afterVersion afterGroup afterInputs afterOutputs afterLockTime afterExpiry afterJoinSplits,
    VersionWord.WireSpec cursor view.version afterVersion ∧
    Zcash.Encoding.Words.UInt32WireSpec afterVersion view.groupId afterGroup ∧
    SelectsV3 view.version view.groupId ∧
    CountedSpec Transparent.Wire.InputWireSpec afterGroup view.inputs afterInputs ∧
    CountedSpec Transparent.Wire.OutputWireSpec afterInputs view.outputs afterOutputs ∧
    Zcash.Encoding.Words.UInt32WireSpec afterOutputs view.lockTime afterLockTime ∧
    view.expiryStart = afterLockTime.position ∧
    Zcash.Encoding.Words.UInt32WireSpec afterLockTime view.expiryHeight afterExpiry ∧
    CountedSpec Pools.Sprout.Wire.ViewWireSpec afterExpiry view.joinSplits afterJoinSplits ∧
    AuthorizationOptionWireSpec afterJoinSplits view.joinSplits view.authorization next

/-- A value is represented only through a complete source view that materializes
all opaque ranges to it. -/
def WireSpec (cursor : Cursor) (value : Value) (next : Cursor) : Prop :=
  ∃ view, ViewWireSpec cursor view next ∧ view.materialize = value

/-- Representation-domain conditions for the checked V3 writer. -/
def Value.WellFormed (value : Value) : Prop :=
  SelectsV3 value.version value.groupId ∧
  value.inputs.length ≤ maxCompactSize64 ∧
  value.outputs.length ≤ maxCompactSize64 ∧
  value.joinSplits.length ≤ maxCompactSize64 ∧
  (∀ input, input ∈ value.inputs → input.WellFormed) ∧
  (∀ output, output ∈ value.outputs → output.WellFormed) ∧
  (∀ joinSplit, joinSplit ∈ value.joinSplits → joinSplit.WellFormed) ∧
  AuthorizationWellFormed value.joinSplits value.authorization

instance (value : Value) : Decidable value.WellFormed := by
  unfold Value.WellFormed
  infer_instance

end Zcash.Transaction.V3
