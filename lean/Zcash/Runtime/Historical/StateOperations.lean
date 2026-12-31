module

public import Zcash.Validation.Historical.LocalStateExec

@[expose] public section

namespace Zcash.Runtime.Historical.StateOperations

open Zcash.Validation.Historical Zcash.Primitives.Historical

/-- The frame carries only the residual provider rows. Production does not
inspect them; the compatibility fold gets its values at the original slots. -/
def collect (p : LocalState.Plan) (rows : List Receipt) :
    Except LocalState.Error (LocalState.Materialized p) := do
  let produced ← p.produce
  p.materialize produced rows

end Zcash.Runtime.Historical.StateOperations
