module

public import Zcash.Transaction.Legacy.Spec
public import Zcash.Transaction.V1.Exec
public import Zcash.Transaction.EffectiveV2.Exec

@[expose] public section

namespace Zcash.Transaction.Legacy

open Zcash.Encoding.Fields (Cursor)

def wrapV1 : Except V1.Error (V1.View × Cursor) → Except Error (View × Cursor)
  | .ok (body, next) => .ok (.v1 body, next)
  | .error error => .error (.v1 error)

def wrapEffectiveV2 : Except EffectiveV2.Error (EffectiveV2.View × Cursor) → Except Error (View × Cursor)
  | .ok (body, next) => .ok (.effectiveV2 body, next)
  | .error (.unsupportedVersion word) => .error (.unsupportedVersion word)
  | .error error => .error (.effectiveV2 error)

/-- Read the original word once and give the same cursor and word to the
selected child reader. Unsupported layouts are not skipped. -/
def decodePrefix (cursor : Cursor) : Except Error (View × Cursor) :=
  match VersionWord.read cursor with
  | .error error => .error (.malformed error)
  | .ok (word, afterWord) =>
    if V1.selectsV1 word then wrapV1 (V1.decodeSelected (V1.Budget.forCursor cursor) cursor word afterWord)
    else wrapEffectiveV2 (EffectiveV2.decodeSelected (EffectiveV2.Budget.forCursor cursor) cursor word afterWord)

def decodeExact (cursor : Cursor) : Except Error View := do
  let (view, next) ← decodePrefix cursor
  if next.position = cursor.limit then pure view else throw (.malformed .trailingBytes)

def append (out : ByteArray) : Value → ByteArray
  | .v1 body => V1.append out body
  | .effectiveV2 body => EffectiveV2.append out body

def encode (value : Value) : Option ByteArray :=
  if _ : value.WellFormed then some (append ByteArray.empty value) else none

end Zcash.Transaction.Legacy
