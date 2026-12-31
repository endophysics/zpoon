module

public import Zcash.Runtime.Historical.BranchRuntime
public import Zcash.Chain.Historical.SelectionExec

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe

open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection Zcash.Validation.Historical
open Zcash.Primitives.Historical (Receipt)

public def Providers.wireJobs (p : Providers) (jobs : List Zcash.Primitives.Historical.Job) :
    List Zcash.Primitives.Historical.Job :=
  p.sproutGroth16.mode.wireJobs (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state jobs))

/-- Replaying an installed edge drops internally produced state rows and
standalone JoinSplit proof/signature rows before the fresh authorizer recomputes them.
Work checks still pass external receipts through unmodified. -/
def replayReceipts (p : Providers) (receipts : List Receipt) : List Receipt :=
  let proofs := if p.sproutGroth16.mode = .standalone then
      receipts.filter (fun row => p.sproutGroth16.mode.external row.job)
    else receipts
  let signed := match p.joinSplitSignatures with
    | some mode => JoinSplitSignatures.replayReceipts mode proofs
    | none => proofs
  if p.state.enabled then signed.filter (fun row => p.state.external row.job.kind) else signed

def replayBackend (p : Providers) (realize : Backend Transport → Backend Transport)
    (backend : Backend Transport) : Backend Transport :=
  let base := realize backend
  { base with authorize := fun scope receipts => base.authorize scope (replayReceipts p receipts) }

/-- The actual publication boundary uses the same checker and selector as
ordinary retained publication, but reconstitutes the private replay inputs. -/
def publishRetained (p : Providers) (limit : Nat) (realize : Backend Transport → Backend Transport)
    (localSprout : Bool) (actions : Option ActionPolicy) (book : Book) (owner : Ticket) : IO Result :=
  publishM (attemptWith p limit (replayBackend p realize) localSprout actions) book owner

end Zcash.Runtime.Historical.BranchProbe
