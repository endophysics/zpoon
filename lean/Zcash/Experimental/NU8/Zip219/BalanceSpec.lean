module

public import Zcash.Experimental.NU8.Zip219.Facts
public import Zcash.Accounting.Historical.Spec

@[expose] public section

namespace Zcash.Experimental.NU8.Zip219

open Zcash.Network.Historical Zcash.Validation.Historical

/-- Ordered public-coordinate steps; each operand and every installed balance
satisfies the inherited amount domains. -/
inductive BalanceSteps (consensus : Consensus) : Int → List Facts → List Int → Prop where
  | nil (start : Int) : BalanceSteps consensus start [] []
  | cons {start : Int} {x : Facts} {xs : List Facts} {next : Int} {after : List Int}
      (operand : SourceSignedMoney consensus x.balance)
      (range : SourceMoney consensus next)
      (recurrence : next = start + x.flow.delta)
      (rest : BalanceSteps consensus next xs after) :
      BalanceSteps consensus start (x :: xs) (next :: after)

def Transition (consensus : Consensus) (start : Int) (xs : List Facts)
    (after : List Int) : Prop :=
  SourceMoney consensus start ∧ BalanceSteps consensus start xs after

/-- Each prefix records its recurrence, range, and monotonicity. -/
inductive NonIncreasingSteps (consensus : Consensus) : Int → List Facts → List Int → Prop where
  | nil (start : Int) : NonIncreasingSteps consensus start [] []
  | cons {start : Int} {x : Facts} {xs : List Facts} {next : Int} {after : List Int}
      (range : SourceMoney consensus next)
      (recurrence : next = start - x.balance)
      (decreasing : next ≤ start)
      (rest : NonIncreasingSteps consensus next xs after) :
      NonIncreasingSteps consensus start (x :: xs) (next :: after)

def NonIncreasing (consensus : Consensus) (start : Int) (xs : List Facts)
    (after : List Int) : Prop :=
  SourceMoney consensus start ∧ NonIncreasingSteps consensus start xs after ∧
  after.getLastD start = start - (xs.map Facts.balance).sum ∧
  SourceMoney consensus (after.getLastD start) ∧ after.getLastD start ≤ start

end Zcash.Experimental.NU8.Zip219
