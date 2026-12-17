module

public import Zcash.Encoding.Fields.CompositionSpec
public import Zcash.Encoding.Words.Spec
public import Zcash.Transaction.VersionWord.Spec

@[expose] public section

namespace Zcash.Transaction.Envelope

open Zcash.Encoding.Fields (Cursor DecodeError Span)
open Zcash.Encoding.Words (UInt32WireSpec)

/-- The original header word and its conditional group word, before selecting a
supported body. An unknown or zero group remains representable. -/
structure Value where
  version : VersionWord.Word
  groupId : Option UInt32
  deriving DecidableEq, Repr

/-- Coordinates of just the envelope, not an extent for an unknown body. -/
structure View where
  span : Span
  value : Value
  deriving DecidableEq

def View.versionSpan (view : View) : Span :=
  ⟨view.span.start, view.span.start + 4⟩

def View.groupSpan (view : View) : Option Span :=
  view.value.groupId.map fun _ => ⟨view.span.start + 4, view.span.stop⟩

/-- Representation errors keep a missing group distinct from a missing version. -/
inductive Error where
  | version (error : DecodeError)
  | group (error : DecodeError)
  | trailingBytes
  deriving DecidableEq, Repr

/-- The flag, not the version number or group value, controls group presence. -/
def GroupWireSpec (cursor : Cursor) (overwintered : Bool) (groupId : Option UInt32)
    (next : Cursor) : Prop :=
  match overwintered, groupId with
  | false, none => next = cursor
  | true, some group => UInt32WireSpec cursor group next
  | _, _ => False

def ViewWireSpec (cursor : Cursor) (view : View) (next : Cursor) : Prop :=
  view.span.start = cursor.position ∧ view.span.stop = next.position ∧
  ∃ afterWord, VersionWord.WireSpec cursor view.value.version afterWord ∧
    GroupWireSpec afterWord view.value.version.overwintered view.value.groupId next

def WireSpec (cursor : Cursor) (value : Value) (next : Cursor) : Prop :=
  ∃ view, ViewWireSpec cursor view next ∧ view.value = value

def Value.WellFormed (value : Value) : Prop :=
  value.groupId.isSome = value.version.overwintered

instance (value : Value) : Decidable value.WellFormed := by
  unfold Value.WellFormed
  infer_instance

/-- Overwinter V3 has a specific flagged version/group pair. This selects a
wire layout only: network context and expiry are separate. -/
def SelectsV3 (version : VersionWord.Word) (groupId : UInt32) : Prop :=
  version.overwintered = true ∧ version.raw = 3 ∧ groupId = 0x03c48270

end Zcash.Transaction.Envelope
