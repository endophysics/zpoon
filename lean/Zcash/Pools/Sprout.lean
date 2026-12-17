module

public import Zcash.Types
public import Std.Data.TreeMap

@[expose] public section

namespace Zcash.Pools.Sprout

open Zcash.Types (Hash32)

/-- A decoded JoinSplit projection, not an authorization decision. -/
structure JoinSplit where
  vpubOld : Int
  vpubNew : Int
  anchor : Hash32
  nullifiers : Hash32 × Hash32
  commitments : Hash32 × Hash32
  deriving DecidableEq, BEq

inductive ProofRevision where
  | phgr
  | groth16
  deriving DecidableEq, BEq

inductive DepositPolicy where
  | permitted
  | forbidden
  deriving DecidableEq, BEq

structure HistoricalRules where
  proof : ProofRevision
  deposits : DepositPolicy
  deriving DecidableEq, BEq

def DepositPolicy.accepts (policy : DepositPolicy) (joinsplits : List JoinSplit) : Bool :=
  if policy = .forbidden then joinsplits.all (fun joinSplit => joinSplit.vpubOld = 0) else true

def validJoinSplit (maxMoney : Int) (joinSplit : JoinSplit) : Bool :=
  (0 ≤ joinSplit.vpubOld && joinSplit.vpubOld ≤ maxMoney) &&
  (0 ≤ joinSplit.vpubNew && joinSplit.vpubNew ≤ maxMoney) &&
    !(joinSplit.vpubOld != 0 && joinSplit.vpubNew != 0)

end Zcash.Pools.Sprout

namespace Zcash.Validation.Historical

open Zcash.Types

abbrev HashSet := Std.TreeMap Hash32 Hash32

end Zcash.Validation.Historical
