module

public import Zcash.Transaction.V7.Shielded.Spec
public import Zcash.Pools.Sapling.WireV5.Exec
public import Zcash.Pools.Orchard.WireV5.Exec

@[expose] public section

namespace Zcash.Transaction.V7.Shielded
open Zcash.Encoding.Fields

abbrev Reader (α : Type) := Cursor → Except DecodeError (α × Cursor)

/-- The cursor form of Envelope.runPayload. Also usable on a writer's two outputs. -/
def readExact {α} (read : Reader α) (c : Cursor) : Except DecodeError α := do
  let (x, n) ← read c
  if n = {c with position := c.limit} then .ok x else .error .trailingBytes

def readSignature (c : Cursor) : Except DecodeError (Record × Cursor) := do
  let (info, a) ← readVarBytes c
  let (sig, n) ← readBytes 64 a
  return (⟨info, sig⟩, n)

def readRecord (c : Cursor) : Except DecodeError (Record × Cursor) := do
  let (r, n) ← readSignature c
  if Wrapper r.info.length (r.variant c.bytes) then .ok (r, n) else .error .nonCanonical

/-- These counts were charged to the item budget when admitting effects. No
second CompactSize; still check remaining bytes before entering the loop. -/
def readSeries {α} (width count : Nat) (read : Reader α) : Reader (List α) :=
  readCountedBody width count count read (fun _ err => err) id

inductive BodyError where
  | effect (error : DecodeError)
  | auth (error : DecodeError)
  | empty | flags | proofSize
  deriving DecidableEq, Repr

namespace Sapling
open Zcash.Pools.Sapling.WireV5

def readEffects (cap : Nat) (c : Cursor) : Except DecodeError (Effects × Cursor) := do
  let (spends, a) ← readCounted 96 cap Spend.read c
  let (outputs, n) ← readCounted 756 (cap - spends.length) Output.read a
  return (⟨spends, outputs⟩, n)

def readAnchor (spends : Nat) (c : Cursor) : Except DecodeError (Option Span × Cursor) :=
  if spends = 0 then .ok (none, c) else do
    let (anchor, n) ← readBytes 32 c
    return (some anchor, n)

def readAuth (spends outputs : Nat) (c : Cursor) : Except DecodeError (Auth Span × Cursor) := do
  let (anchor, p) ← readAnchor spends c
  let (spendProofs, q) ← readSeries 192 spends (readBytes 192) p
  let (spendSigs, r) ← readSeries 66 spends readRecord q
  let (outputProofs, s) ← readSeries 192 outputs (readBytes 192) r
  let (binding, n) ← readRecord s
  return (⟨anchor, spendProofs, spendSigs, outputProofs, binding⟩, n)

def decode (cap : Nat) (effect auth : Cursor) : Except BodyError View := do
  let e ← (readExact (readEffects cap) effect).mapError BodyError.effect
  if Present e then
    let a ← (readExact (readAuth e.spends.length e.outputs.length) auth).mapError BodyError.auth
    return ⟨e, a⟩
  else .error .empty

end Sapling

namespace Protocol
open Zcash.Pools.Orchard.WireV5

def readFlags (count : Nat) (c : Cursor) : Except DecodeError (Option UInt8 × Cursor) :=
  if count = 0 then .ok (none, c) else do
    let (flags, n) ← readLE 1 c
    return (some (UInt8.ofNat flags), n)

def readEffects (cap : Nat) (c : Cursor) : Except DecodeError (Effects × Cursor) := do
  let (actions, a) ← readCounted 820 cap Action.read c
  let (flags, n) ← readFlags actions.length a
  return (⟨actions, flags⟩, n)

def readAuth (actions : Nat) (c : Cursor) : Except DecodeError (Auth Span × Cursor) := do
  let (anchor, p) ← readBytes 32 c
  let (proof, q) ← readVarBytes p
  let (actionSigs, r) ← readSeries 66 actions readRecord q
  let (binding, n) ← readRecord r
  return (⟨anchor, proof, actionSigs, binding⟩, n)

def decode (pool : Pool) (cap : Nat) (effect auth : Cursor) : Except BodyError View := do
  let e ← (readExact (readEffects cap) effect).mapError BodyError.effect
  if Present pool e then
    let a ← (readExact (readAuth e.actions.length) auth).mapError BodyError.auth
    if a.proof.length = proofSize e.actions.length then .ok ⟨e, a⟩ else .error .proofSize
  else .error (if e.actions.isEmpty then .empty else .flags)

end Protocol
end Zcash.Transaction.V7.Shielded
