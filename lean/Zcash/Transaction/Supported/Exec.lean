module

public import Zcash.Transaction.Envelope.Exec
public import Zcash.Transaction.EffectiveV2.Exec
public import Zcash.Transaction.Legacy.Exec
public import Zcash.Transaction.Supported.Spec
public import Zcash.Transaction.V1.Exec
public import Zcash.Transaction.V3.Exec
public import Zcash.Transaction.V4.Exec
public import Zcash.Transaction.V5.Exec
public import Zcash.Transaction.V6.Exec

@[expose] public section

namespace Zcash.Transaction.Supported

open Zcash.Encoding.Fields (Cursor DecodeError)

/-- Classify only complete envelopes.  No default group is supplied and no
unrecognized envelope enters a body reader. -/
def bodyFormat (envelope : Envelope.Value) : Option BodyFormat :=
  match envelope.groupId with
  | none =>
    if V1.selectsV1 envelope.version then
      some .v1
    else if EffectiveV2.selectsEffectiveV2 envelope.version then
      some .effectiveV2
    else none
  | some groupId =>
    if V3.selectsV3 envelope.version groupId then some .v3
    else if V4.selectsV4 envelope.version groupId then some .v4
    else if V5.selectsV5 envelope.version groupId then some .v5
    else if V6.selectsV6 envelope.version groupId then some .v6
    else none

def wrapV1 : Except V1.Error (V1.View × Cursor) → Except Error (View × Cursor)
  | .ok (body, next) => .ok (.legacy (.v1 body), next)
  | .error error => .error (.v1 error)

def wrapEffectiveV2 : Except EffectiveV2.Error (EffectiveV2.View × Cursor) → Except Error (View × Cursor)
  | .ok (body, next) => .ok (.legacy (.effectiveV2 body), next)
  | .error error => .error (.effectiveV2 error)

def wrapV3 : Except V3.Error (V3.View × Cursor) → Except Error (View × Cursor)
  | .ok (body, next) => .ok (.v3 body, next)
  | .error error => .error (.v3 error)

def wrapV4 : Except V4.Error (V4.View × Cursor) → Except Error (View × Cursor)
  | .ok (body, next) => .ok (.v4 body, next)
  | .error error => .error (.v4 error)

def wrapV5 : Except V5.Error (V5.View × Cursor) → Except Error (View × Cursor)
  | .ok (body, next) => .ok (.v5 body, next)
  | .error error => .error (.v5 error)

def wrapV6 : Except V6.Error (V6.View × Cursor) → Except Error (View × Cursor)
  | .ok (body, next) => .ok (.v6 body, next)
  | .error error => .error (.v6 error)

/-- Read the complete lossless envelope once before selecting a body.  Complete
unsupported envelopes are reported without claiming a body endpoint. -/
def decodePrefix (cursor : Cursor) : Except Error (View × Cursor) :=
  match Envelope.read cursor with
  | .error error => .error (.envelope error)
  | .ok (envelope, afterEnvelope) =>
    match bodyFormat envelope.value with
    | none => .error (.unsupported envelope.value)
    | some .v1 =>
      wrapV1 (V1.decodeSelected (V1.Budget.forCursor cursor) cursor envelope.value.version afterEnvelope)
    | some .effectiveV2 =>
      wrapEffectiveV2 (EffectiveV2.decodeSelected (EffectiveV2.Budget.forCursor cursor) cursor
        envelope.value.version afterEnvelope)
    | some .v3 =>
      match envelope.value.groupId with
      | none => .error (.unsupported envelope.value)
      | some groupId => wrapV3 (V3.decodeSelected (V3.Budget.forCursor cursor) cursor
        envelope.value.version groupId afterEnvelope)
    | some .v4 =>
      match envelope.value.groupId with
      | none => .error (.unsupported envelope.value)
      | some groupId => wrapV4 (V4.decodeSelected (V4.Budget.forCursor cursor) cursor
        envelope.value.version groupId afterEnvelope)
    | some .v5 =>
      match envelope.value.groupId with
      | none => .error (.unsupported envelope.value)
      | some groupId => wrapV5 (V5.decodeSelected (V5.Budget.forCursor cursor) cursor
        envelope.value.version groupId afterEnvelope)
    | some .v6 =>
      match envelope.value.groupId with
      | none => .error (.unsupported envelope.value)
      | some groupId => wrapV6 (V6.decodeSelected (V6.Budget.forCursor cursor) cursor
        envelope.value.version groupId afterEnvelope)

def decodeExact (cursor : Cursor) : Except Error View := do
  let (view, next) ← decodePrefix cursor
  if next.position = cursor.limit then pure view else throw .trailingBytes

def append (out : ByteArray) : Value → ByteArray
  | .legacy body => Legacy.append out body
  | .v3 body => V3.append out body
  | .v4 body => V4.append out body
  | .v5 body => V5.append out body
  | .v6 body => V6.append out body

def encode (value : Value) : Option ByteArray :=
  if _ : value.WellFormed then some (append ByteArray.empty value) else none

end Zcash.Transaction.Supported
