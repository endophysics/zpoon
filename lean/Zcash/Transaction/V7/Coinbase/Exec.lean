module

public import Zcash.Transaction.V7.Coinbase.Spec
public import Zcash.Encoding.Fields.CompositionExec

@[expose] public section

namespace Zcash.Transaction.V7.Coinbase
open Zcash.Encoding.Fields

def appendDeposit (out : ByteArray) (v : Nat × Int) : ByteArray :=
  appendLE (appendCompactSize64 out v.1) 8 v.2.toNat

def appendSignal (out : ByteArray) (v : Nat × Nat) : ByteArray :=
  appendLE (appendLE out 1 v.1) 1 v.2

/-- Re-encode the economic values and copy the miner-selected opaque spans. -/
def appendView (out bytes : ByteArray) (v : View) : ByteArray :=
  let out := appendLE out 4 v.height
  let out := appendLE out 8 v.subsidy.toNat
  let out := appendCounted out appendDeposit v.deposits
  let out := appendVarBytes out (v.minerData.extract bytes)
  let out := appendCounted out appendSignal v.signals
  match v.pollDigest with
  | none => out
  | some digest => out ++ digest.extract bytes

def readDeposit (c : Cursor) : Except DecodeError ((Nat × Int) × Cursor) := do
  let (id, a) ← readCompactSize64 c
  let (value, n) ← readLE 8 a
  return ((id, Int.ofNat value), n)

def readSignal (c : Cursor) : Except DecodeError ((Nat × Nat) × Cursor) := do
  let (code, a) ← readLE 1 c
  let (level, n) ← readLE 1 a
  return ((code, level), n)

def readTail (signals : List (Nat × Nat)) (c : Cursor) : Except DecodeError (Option Span × Cursor) :=
  if signals.isEmpty then .ok (none, c) else do
    let (digest, n) ← readBytes 16 c
    pure (some digest, n)

def read (c : Cursor) : Except DecodeError (View × Cursor) := do
  let (height, a) ← readLE 4 c
  let (subsidy, b) ← readLE 8 a
  let (deposits, d) ← readCounted 9 2 readDeposit b
  let (minerData, e) ← readVarBytes d
  let (signals, f) ← readCounted 2 256 readSignal e
  let (digest, n) ← readTail signals f
  return (⟨height, Int.ofNat subsidy, deposits, minerData, signals, digest⟩, n)

def decode (maxMoney : Int) (c : Cursor) : Option View := do
  let (v, n) ← (read c).toOption
  if n = {c with position := c.limit} ∧ Shape maxMoney v then some v else none

end Zcash.Transaction.V7.Coinbase
