module

public import Zcash.Experimental.NU8.Coins.InventorySpec
public import Zcash.Experimental.NU8.Fees.BatchExec

@[expose] public section

namespace Zcash.Experimental.NU8.Coins
open Zcash.Types Zcash.Network.Historical

/-- The order of parent entry checks is immaterial: no two keys may coincide. -/
def load (co : Consensus) (cut : Fees.Cut) : List (OutPoint × Coin) → Except String Table
  | [] => .ok ∅
  | (key,c) :: xs => do
    if LocalEntry co cut key c then
      let t ← load co cut xs
      if t[key]? = none then .ok (t.insert key c) else .error "parent"
    else .error "parent"

instance (i c) : Decidable (Matched i c) := by
  unfold Matched; cases c.payload <;> infer_instance

def consume (co : Consensus) (h : Nat) : Table → List Input → Except String (Table × List Coin)
  | t, [] => .ok (t, [])
  | t, i :: rest => do
    Fees.enforce (i.point.isNull = false) "null"
    let c ← Fees.need "missing" t[i.point]?
    Fees.enforce (Matched i c) "kind"
    Fees.enforce (c.coinbase = false ∨ c.created + co.subsidy.coinbaseMaturity ≤ h) "immature"
    let (u, cs) ← consume co h (t.erase i.point) rest
    return (u, c :: cs)

def coinAt (h : Nat) (f : Frame) (index : UInt32) (payload : Payload) : Coin :=
  ⟨⟨f.txid,index⟩,payload,h,f.coinbase,f.version,some f.request.ordinal⟩

/-- Diagnostic readback of source slots, not the set of outputs still live
at the end. `install` checks the same width before any conversion. -/
def creations (h : Nat) (f : Frame) : List Coin :=
  f.outputs.zipIdx.filterMap fun (o,i) =>
    if fits : i < UInt32.size then
      if Eligible o then some (coinAt h f (.ofNatLT i fits) o) else none
    else none

def install (h : Nat) (f : Frame) : Nat → List Payload → Table → Except String Table
  | _, [], t => .ok t
  | i, o :: os, t =>
    if Eligible o then
      if fits : i < UInt32.size then
        let c := coinAt h f (.ofNatLT i fits) o
        install h f (i+1) os (t.insert c.point c)
      else .error "output"
    else install h f (i+1) os t

/-- Both collision guards use immutable identities. In particular, erasing a
parent's last unspent output does not make its creator ID available. -/
def walk (co : Consensus) (h : Nat) (read : Occurrence → Except String Frame) (parent : Ids) :
    Nat → Ids → Table → List Occurrence → Except String (List Resolved × Table)
  | _, _, t, [] => .ok ([],t)
  | i, seen, t, x :: xs => do
    Fees.enforce (x.ordinal = i) "ordinal"
    let f ← read x
    Fees.enforce (f.txid ∉ seen) "duplicate"
    Fees.enforce (f.txid ∉ parent) "overwrite"
    Fees.enforce (Shape i f) "shape"
    Fees.enforce (OutputDomain co f) "output"
    let (mid,cs) ← consume co h t f.inputs
    let r : Resolved := ⟨f,cs⟩
    Fees.enforce (SpendPolicy co r) "coinbaseSpend"
    let next ← install h f 0 f.outputs mid
    let (rs,u) ← walk co h read parent (i+1) (seen.insert f.txid) next xs
    return (r :: rs,u)

end Zcash.Experimental.NU8.Coins
