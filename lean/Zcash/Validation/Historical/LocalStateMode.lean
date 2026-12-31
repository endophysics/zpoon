module

public import Zcash.Primitives.Historical.Types

@[expose] public section

namespace Zcash.Validation.Historical.LocalState

open Zcash.Primitives.Historical (JobKind)

/-- Independent replacement of tree and coinbase-recovery operations. These
selections do not change the authorization or hashing route. -/
structure Mode where
  trees : Bool := false
  recovery : Bool := false
  deriving BEq, DecidableEq, Inhabited

def Mode.enabled (mode : Mode) : Bool := mode.trees || mode.recovery

inductive Owner where
  | native | tree | saplingRecovery | ironwoodRecovery
  deriving DecidableEq

def Mode.owner (mode : Mode) : JobKind → Owner
  | .sproutAppend | .sproutAnchorTrace | .saplingAppend | .orchardAppend
  | .ironwoodAppend | .historyAppend => if mode.trees then .tree else .native
  | .coinbaseRecovery => if mode.recovery then .saplingRecovery else .native
  | .ironwoodCoinbaseRecovery => if mode.recovery then .ironwoodRecovery else .native
  | _ => .native

def Mode.external (mode : Mode) (kind : JobKind) : Bool :=
  decide (mode.owner kind = .native)

end Zcash.Validation.Historical.LocalState
