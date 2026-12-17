module

public import Zcash.Encoding.Words.Exec
public import Zcash.Transaction.Envelope.Spec
public import Zcash.Transaction.VersionWord.Exec

@[expose] public section

namespace Zcash.Transaction.Envelope

open Zcash.Encoding.Fields (Cursor DecodeError)
open Zcash.Encoding.Words (readUInt32 appendUInt32)

/-- Called after reading the flag-bearing word. A flagged envelope with
truncated group bytes is malformed, not a complete envelope with group zero. -/
def readGroup (flag : Bool) (cursor : Cursor) : Except DecodeError (Option UInt32 × Cursor) := do
  if flag then
    let (group, next) ← readUInt32 cursor
    pure (some group, next)
  else
    pure (none, cursor)

/-- Read just the envelope, leaving any body at the returned cursor. -/
def read (cursor : Cursor) : Except Error (View × Cursor) := do
  let (version, afterWord) ← (VersionWord.read cursor).mapError Error.version
  let (groupId, next) ← (readGroup version.overwintered afterWord).mapError Error.group
  pure (⟨⟨cursor.position, next.position⟩, ⟨version, groupId⟩⟩, next)

def readExact (cursor : Cursor) : Except Error View := do
  let (view, next) ← read cursor
  if next.position = cursor.limit then pure view else throw .trailingBytes

def append (out : ByteArray) (value : Value) : ByteArray :=
  let out := VersionWord.append out value.version
  match value.groupId with
  | none => out
  | some group => appendUInt32 out group

/-- Refuse flag/group disagreement; never insert or drop a supplied field. -/
def encode (value : Value) : Option ByteArray :=
  if _ : value.WellFormed then some (append ByteArray.empty value) else none

def selectsV3 (version : VersionWord.Word) (groupId : UInt32) : Bool :=
  version.overwintered && decide (version.raw = 3) && decide (groupId = 0x03c48270)

end Zcash.Transaction.Envelope
