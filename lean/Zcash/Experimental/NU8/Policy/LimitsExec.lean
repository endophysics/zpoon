module

public import Zcash.Experimental.NU8.Policy.LimitsSpec
public import Zcash.Experimental.NU8.Policy.AdmissionSpec

@[expose] public section

namespace Zcash.Experimental.NU8.Policy

open Zcash.Upgrades.Historical

def finalCheck (height time : Nat) (t : Tx) : Bool :=
  txLockTime t == 0 || (txSequences t).all (fun s => s == 0xffffffff) ||
    if txLockTime t < 500000000 then txLockTime t < height else txLockTime t < time

def timing (height time : Nat) (t : Tx) : Except TxRule Unit :=
  if !finalCheck height time t then .error .nonfinal
  else if t.coinbase then
    if txExpiry t = height then .ok () else .error .coinbaseExpiry
  else if txExpiry t < 500000000 ∧ (txExpiry t = 0 ∨ height ≤ txExpiry t) then .ok ()
  else .error .expiry

def counts (xs : List Tx) : Nu7ShieldedCounts :=
  xs.foldl (fun c t => c.add (transactionCounts t)) .zero

inductive LimitRule where
  | description | orchard | ironwood | sapling | shared
  deriving DecidableEq, Repr

def checkLimits (xs : List Tx) : Except LimitRule Unit :=
  let c := counts xs
  if ¬ (∀ t ∈ xs, DescriptionBound t) then .error .description
  else if ¬ c.orchardActions ≤ 330 then .error .orchard
  else if ¬ c.ironwoodActions ≤ 330 then .error .ironwood
  else if ¬ c.saplingSpends + c.saplingOutputs ≤ 300 then .error .sapling
  else if c.joinSplits ≠ 0 then .error .description
  else if ¬ c.sharedActions ≤ 330 then .error .shared
  else .ok ()

end Zcash.Experimental.NU8.Policy
