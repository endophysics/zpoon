module

public import Zcash.Pools.Sapling.Recovery.Exec

@[expose] public section

namespace Zcash.Pools.Sapling.Recovery.Local

/-- The reached prefix and failing operation, independent of how the plan was executed. -/
structure Stop where
  stage : Error
  operation : Option String
  calls : List Call
  deriving DecidableEq

def Stop.contractFailure (s : Stop) : Bool :=
  s.stage == .transcript || s.stage == .outputWidth

end Zcash.Pools.Sapling.Recovery.Local
