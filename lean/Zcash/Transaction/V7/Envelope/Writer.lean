module

public import Zcash.Transaction.V7.Envelope.Maps
public import Zcash.Encoding.Fields.CompositionExec

@[expose] public section

namespace Zcash.Transaction.V7.Envelope
open Zcash.Encoding.Fields

def appendKey (out : ByteArray) (k : Key) : ByteArray :=
  appendCompactSize64 (appendCompactSize64 out k.typeId) k.variant

def appendDelta (out : ByteArray) (entry : Entry Int) : ByteArray :=
  appendI64 (appendKey out entry.key) entry.body

def appendBundle (out : ByteArray) (entry : Entry ByteArray) : ByteArray :=
  appendVarBytes (appendKey out entry.key) entry.body

def append (out : ByteArray) (v : Value) : ByteArray :=
  let out := appendLE out 4 v.header.word
  let out := appendLE out 4 v.header.group
  let out := appendLE out 4 v.header.branch
  let out := appendLE out 4 v.header.expiry
  let out := appendCounted out appendDelta v.deltas
  let out := appendCounted out appendBundle v.effects
  appendCounted out appendBundle v.auths

def keySize (k : Key) : Nat := compactSizeWidth k.typeId + compactSizeWidth k.variant

def deltaSize (e : Entry Int) : Nat := keySize e.key + 8

def bundleSize (e : Entry ByteArray) : Nat :=
  keySize e.key + compactSizeWidth e.body.size + e.body.size

def encodedSize (v : Value) : Nat :=
  16 + compactSizeWidth v.deltas.length + v.deltas.foldl (fun n e => n + deltaSize e) 0 +
    compactSizeWidth v.effects.length + v.effects.foldl (fun n e => n + bundleSize e) 0 +
    compactSizeWidth v.auths.length + v.auths.foldl (fun n e => n + bundleSize e) 0

def validKey (k : Key) : Bool :=
  decide (k.typeId ≤ maxCompactSize64 ∧ k.variant ≤ maxCompactSize64)

def validDelta (e : Entry Int) : Bool :=
  validKey e.key && decide (I64InRange e.body ∧ e.body ≠ 0)

def validBundle (e : Entry ByteArray) : Bool :=
  validKey e.key && decide (e.body.size ≤ maxCompactSize64)

def validValue (v : Value) : Bool :=
  decide (v.header.Selected ∧ v.header.branch < 256 ^ 4 ∧
    v.header.expiry < 256 ^ 4) &&
  decide (v.deltas.length ≤ maxCompactSize64) && v.deltas.all validDelta &&
  decide (v.effects.length ≤ maxCompactSize64) && v.effects.all validBundle &&
  decide (v.auths.length ≤ maxCompactSize64) && v.auths.all validBundle &&
  checkMaps (v.deltas.map Entry.key) (v.effects.map Entry.key) (v.auths.map Entry.key)

/-- The budget includes the supplied prefix and is checked before constructing output. -/
def encodeWithBudget (maxOutput : Nat) (out : ByteArray) (v : Value) : Except DecodeError ByteArray :=
  if validValue v then
    if out.size + encodedSize v ≤ maxOutput then .ok (append out v)
    else .error .resourceRefused
  else .error .nonCanonical

def encode (v : Value) : Except DecodeError ByteArray :=
  if validValue v then .ok (append ByteArray.empty v) else .error .nonCanonical

end Zcash.Transaction.V7.Envelope
