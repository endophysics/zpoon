module

public import Zcash.Pools.Orchard.Recovery.Exec

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery.LocalExec

/-- The reached prefix and failing operation, independent of how the plan was executed. -/
structure Stop where
  stage : Recovery.Error
  operation : Option String := none
  calls : List Recovery.Call := []
  deriving DecidableEq

end Zcash.Pools.Orchard.Recovery.LocalExec
