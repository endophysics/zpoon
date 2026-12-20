module

public import Zcash.Experimental.NU8.Policy.SelectionSpec
public import Zcash.Experimental.NU8.Zip219.RuleExec

@[expose] public section

namespace Zcash.Experimental.NU8.Policy

open Zcash.Encoding.Fields Zcash.Network.Historical

inductive SelectionError where
  | profile | unscheduled | before | unsupported | overflow | history | parent | source
  deriving DecidableEq, Repr

def SelectionError.code : SelectionError → String
  | .profile => "profile" | .unscheduled => "unscheduled" | .before => "before"
  | .unsupported => "unsupported" | .overflow => "overflow" | .history => "history"
  | .parent => "parent" | .source => "source"

def select (d : Deployment) (source : Cursor) (h : Zcash.Header.Wire.View) : Except SelectionError Context :=
  if Zip219.validProfile d.retained.profile != true then .error .profile
  else match d.retained.profile.consensus.activations.nu8 with
  | none => .error .unscheduled
  | some start =>
    let height := d.retained.height + 1
    if (match d.stop with | none => false | some stop => stop ≤ start || UInt32.size ≤ stop)
      then .error .profile
    else if height < start then .error .before
    else if (match d.stop with | none => false | some stop => stop ≤ height) then .error .unsupported
    else if UInt32.size ≤ height then .error .overflow
    else if !source.Valid || h.cursor != source then .error .source
    else if h.parentHash != d.retained.tip then .error .parent
    else match d.retained.history with
      | none => .error .history
      | some root => .ok (selectedContext d source h root)

end Zcash.Experimental.NU8.Policy
