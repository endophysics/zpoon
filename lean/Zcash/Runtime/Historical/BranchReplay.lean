module

public import Zcash.Runtime.Historical.BranchRuntime
public import Zcash.Chain.Historical.SelectionExec

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe

open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection Zcash.Validation.Historical

/-- Retained receipts include locally generated JoinSplit signature rows. Only
standalone replay must drop those rows before the fresh authorizer recomputes
them. Work checks still pass external receipts through unmodified. -/
def replayBackend (p : Providers) (realize : Backend Transport → Backend Transport)
    (backend : Backend Transport) : Backend Transport :=
  let original := realize backend
  match p.joinSplitSignatures with
  | some (.standalone deployment) =>
    { original with authorize := fun scope receipts =>
        original.authorize scope (JoinSplitSignatures.replayReceipts (.standalone deployment) receipts) }
  | _ => original

/-- The actual publication boundary uses the same checker and selector as
ordinary retained publication, but reconstitutes the private replay inputs. -/
def publishRetained (p : Providers) (limit : Nat) (realize : Backend Transport → Backend Transport)
    (localSprout : Bool) (actions : Option ActionPolicy) (book : Book) (owner : Ticket) : IO Result :=
  publishM (attemptWith p limit (replayBackend p realize) localSprout actions) book owner

end Zcash.Runtime.Historical.BranchProbe
