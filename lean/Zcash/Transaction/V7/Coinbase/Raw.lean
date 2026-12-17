module

public import Zcash.Transaction.V7.Coinbase.Exec

@[expose] public section

namespace Zcash.Transaction.V7.Coinbase
open Zcash.Encoding.Fields

/-- Mechanical framing only. Economic shape and registry checks are separate. -/
def RawSource (c : Cursor) (v : View) : Prop :=
  ∃ a b d e f subsidy,
    LESpec 4 c v.height a ∧ LESpec 8 a subsidy b ∧ v.subsidy = Int.ofNat subsidy ∧
    CountedSpec DepositSpec b v.deposits d ∧ VarBytesSpec d v.minerData e ∧
    CountedSpec SignalSpec e v.signals f ∧
    TailSpec f v.signals v.pollDigest {c with position := c.limit}

/-- The counted reader checks the remaining bytes before allocating elements. -/
def readRaw (c : Cursor) : Except DecodeError (View × Cursor) := do
  let (height, a) ← readLE 4 c
  let (subsidy, b) ← readLE 8 a
  let (deposits, d) ← readCounted 9 b.remaining readDeposit b
  let (minerData, e) ← readVarBytes d
  let (signals, f) ← readCounted 2 e.remaining readSignal e
  let (digest, n) ← readTail signals f
  return (⟨height, Int.ofNat subsidy, deposits, minerData, signals, digest⟩, n)

def decodeRaw (c : Cursor) : Option View := do
  let (v, n) ← (readRaw c).toOption
  if n = {c with position := c.limit} then some v else none

end Zcash.Transaction.V7.Coinbase
