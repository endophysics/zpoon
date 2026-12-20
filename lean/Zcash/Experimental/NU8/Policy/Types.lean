module

public import Zcash.Experimental.NU8.Block.Types
public import Zcash.Experimental.NU8.Coins.Types
public import Zcash.Network.NU8
public import Zcash.Upgrades.HistoricalShieldedLimits

@[expose] public section

namespace Zcash.Experimental.NU8.Policy

open Zcash.Encoding.Fields Zcash.Network.Historical Zcash.Types

/-- Identity-free views of the original bodies, before any commitment work.
No TxID or authorization digest is needed to decide inclusion timing. -/
inductive Tx where
  | old (body : Fees.LegacyBody)
  | v7 (view : Zcash.Transaction.Digest.V7.Joined)

def Tx.coinbase : Tx → Bool
  | .old b => b.coinbase
  | .v7 v => Fees.isCB7 v.envelope

def Tx.version : Tx → Nat
  | .old b => b.version
  | .v7 _ => 7

def Tx.ofFrame (f : Coins.Frame) : Tx := match f.body with
  | .old b => .old b
  | .modern v _ => .v7 v

/-- Policy reads the prior root, never the candidate's new history. Authenticity
of a supplied retained projection is separate from checking the fields. -/
structure Retained where
  profile : Profile
  height : Nat
  tip : Hash32
  history : Option Hash32

/-- Unknown successor upgrades stop the selected interval rather than silently
extending this revision. Public metadata does not schedule research profiles. -/
structure Deployment where
  retained : Retained
  stop : Option Nat := none

structure Context where
  deployment : Deployment
  block : Block.Context
  source : Cursor
  time : Nat

def Context.height (c : Context) := c.block.cut.height
def Context.profile (c : Context) := c.deployment.retained.profile
def Context.branch (c : Context) := c.block.epoch

end Zcash.Experimental.NU8.Policy
