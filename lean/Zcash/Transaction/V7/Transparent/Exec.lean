module

public import Zcash.Transaction.V7.Transparent.Spec
public import Zcash.Transaction.Transparent.Wire.Exec
public import Zcash.Transaction.V7.Shielded.Exec

@[expose] public section

namespace Zcash.Transaction.V7.Transparent
open Zcash.Encoding.Fields Zcash.Encoding.Words

def readInput (c : Cursor) : Except DecodeError (InputView × Cursor) := do
  let (hash, a) ← readHash32 c
  let (index, b) ← readUInt32 a
  let (sequence, n) ← readUInt32 b
  return (⟨c.position, ⟨⟨hash, index⟩, sequence⟩⟩, n)

def readPQ (c : Cursor) : Except DecodeError (PQView × Cursor) := do
  let (value, a) ← readI64 c
  let (format, b) ← readLE 1 a
  let (scheme, d) ← readLE 1 b
  let (commitment, n) ← readHash32 d
  return (⟨c.position, ⟨value, UInt8.ofNat format, UInt8.ofNat scheme, commitment⟩⟩, n)

def readRawRecord (c : Cursor) : Except DecodeError (AuthView × Cursor) := do
  let (info, a) ← readVarBytes c
  let (script, n) ← readVarBytes a
  return (⟨info, script⟩, n)

def readRecord (c : Cursor) : Except DecodeError (AuthView × Cursor) := do
  let (r, n) ← readRawRecord c
  if Metadata r.info.length (r.variant c.bytes) then .ok (r, n) else .error .nonCanonical

def readLock (count : Nat) (c : Cursor) : Except DecodeError (Option UInt32 × Cursor) :=
  if count = 0 then .ok (none, c) else do
    let (t, n) ← readUInt32 c
    return (some t, n)

/-- Each count is checked against remaining physical bytes and the residual
shared cap before iteration. The last two prefixes are never optional. -/
def readEffects (cap : Nat) (c : Cursor) : Except DecodeError (Effects × Cursor) := do
  let (ins, a) ← readCounted 40 cap readInput c
  let (outs, b) ← readCounted 9 (cap - ins.length) Zcash.Transaction.Transparent.Wire.readOutput a
  let left := cap - ins.length - outs.length
  let (pIns, d) ← readCounted 40 left readInput b
  let (pOuts, f) ← readCounted 42 (left - pIns.length) readPQ d
  let (lock, n) ← readLock (ins.length + pIns.length) f
  return (⟨ins, outs, pIns, pOuts, lock⟩, n)

/-- The effects paid for the authorizations. Three bytes is the minimum
for a checked record: one-byte size, variant, one-byte script length. -/
def readAuth (legacy pq : Nat) (c : Cursor) : Except DecodeError (Auth Span × Cursor) := do
  let (xs, a) ← Shielded.readSeries 3 legacy readRecord c
  let (ys, n) ← Shielded.readSeries 3 pq readRecord a
  return (⟨xs, ys⟩, n)

inductive BodyError where
  | effect (error : DecodeError)
  | auth (error : DecodeError)
  | empty | missingAuth | surplusAuth
  deriving DecidableEq, Repr

def readPair (legacy pq : Nat) (a : Option Cursor) : Except BodyError (Option (Auth Span)) :=
  if legacy + pq = 0 then
    match a with
    | none => .ok none
    | some _ => .error .surplusAuth
  else
    match a with
    | none => .error .missingAuth
    | some c => do
      let x ← (Shielded.readExact (readAuth legacy pq) c).mapError BodyError.auth
      return some x

def decode (cap : Nat) (effect : Cursor) (auth : Option Cursor) : Except BodyError View := do
  let e ← (Shielded.readExact (readEffects cap) effect).mapError BodyError.effect
  if 0 < e.cost then
    let x ← readPair e.inputs.length e.pqInputs.length auth
    return ⟨e, x⟩
  else .error .empty

end Zcash.Transaction.V7.Transparent
