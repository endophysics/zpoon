module
import Zcash.Experimental.NU8.Acceptance.State
open Zcash.Experimental.NU8.Acceptance

-- The activation embedding copies the already-handled historical reserve.
example (old : Zcash.Validation.Historical.State) :
    (embed old).nsmValueBalance = old.nsmValueBalance := rfl
