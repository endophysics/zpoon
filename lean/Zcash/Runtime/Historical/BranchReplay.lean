module

public import Zcash.Runtime.Historical.BranchRuntime
public import Zcash.Chain.Historical.SelectionExec

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe

open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection Zcash.Validation.Historical

/-- Replaying an installed edge drops the internally produced state rows and
standalone JoinSplit signatures before the fresh authorizer recomputes them.
Work checks still pass external receipts through unmodified. -/
def replayBackend (p : Providers) (realize : Backend Transport → Backend Transport)
    (backend : Backend Transport) : Backend Transport :=
  let base := realize backend
  let original := if p.state.enabled then
      { base with authorize := fun scope receipts =>
          base.authorize scope (receipts.filter fun row => p.state.external row.job.kind) }
    else base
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
