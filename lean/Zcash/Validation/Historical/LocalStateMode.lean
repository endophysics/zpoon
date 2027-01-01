module

public import Zcash.Primitives.Historical.Types

@[expose] public section

namespace Zcash.Validation.Historical.LocalState

open Zcash.Primitives.Historical (JobKind)

/-- State and full-verdict ownership are independent of proof authorization.
The original recovery switch selects Sapling and Ironwood only. -/
structure Mode where
  trees : Bool := false
  recovery : Bool := false
  orchardRecovery : Bool := false
  verdicts : Bool := false
  deriving BEq, DecidableEq, Inhabited

def Mode.enabled (mode : Mode) : Bool :=
  mode.trees || mode.recovery || mode.orchardRecovery || mode.verdicts

inductive Owner where
  | native | tree | saplingRecovery | ironwoodRecovery | orchardRecovery
  | header | scripts | commitment
  deriving DecidableEq

def Mode.owner (mode : Mode) : JobKind → Owner
  | .sproutAppend | .sproutAnchorTrace | .saplingAppend | .orchardAppend
  | .ironwoodAppend | .historyAppend => if mode.trees then .tree else .native
  | .coinbaseRecovery => if mode.recovery then .saplingRecovery else .native
  | .ironwoodCoinbaseRecovery => if mode.recovery then .ironwoodRecovery else .native
  | .orchardCoinbaseRecovery => if mode.orchardRecovery then .orchardRecovery else .native
  | .header => if mode.verdicts then .header else .native
  | .scripts => if mode.verdicts then .scripts else .native
  | .historyAuthCommitment => if mode.verdicts then .commitment else .native
  | _ => .native

def Mode.external (mode : Mode) (kind : JobKind) : Bool :=
  decide (mode.owner kind = .native)

end Zcash.Validation.Historical.LocalState
