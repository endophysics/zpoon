module

public import Zcash.Runtime.Historical.BranchRuntime
public import Zcash.Runtime.Historical.StateOperations
public import Zcash.Validation.Historical.ConcretePedersen
public import Zcash.Validation.Historical.SinsemillaExchange

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical

def produceFailure : LocalState.Error → Failure
  | .sapling job (.note index stop) => .localRecovery (.sapling job index stop)
  | .ironwood job (.note index stop) => .localRecovery (.ironwood job index stop)
  | .orchard job (.note index stop) => .localRecovery (.orchard job index stop)
  | .header _ (.equihash .unsupportedProfile) => .provider
  | .header _ (.equihash .invalidSolution) => .localHeader .equihash
  | .header _ .proofOfWork => .localHeader .proofOfWork
  | .header _ .merkle => .localHeader .merkle
  | .header _ .mutated => .localHeader .mutated
  | .commitment _ .mismatch => .prepare .headerCommitment
  | error => .finish error.validation

/-- The locally produced Script traces were never captured by the residual
authorizer. Recompute their signing batches without moving its replay cursor.
Lower coordinates belong to other checks and retain the selected exchange. -/
def localScriptBlake
    (other : List Zcash.Primitives.Blake2b256.Batch.Request →
      Transport (List Zcash.Primitives.Blake2b256.Batch.Reply))
    (requests : List Zcash.Primitives.Blake2b256.Batch.Request) :
    Transport (List Zcash.Primitives.Blake2b256.Batch.Reply) :=
  if 4 ≤ (requests.head?.bind (·.signingRequest)).getD 0 then
    pure (ConcreteBlake.exchange requests)
  else other requests

/-- Only exchanges owned by the selected state mode are replaced; the
residual inspector still checks the capture that the authorizer actually made. -/
def stateExchanges (mode : LocalState.Mode) (calls : Exchanges Transport)
    (rows : List Zcash.Primitives.Historical.Receipt) : Exchanges Transport :=
  let blake := if mode.verdicts then localScriptBlake calls.blake else calls.blake
  if mode.trees then
    { calls with
      receipts := rows
      blake := blake
      history := fun call req => pure (ConcreteBlake.historyExchange call req)
      note := fun req => pure (ConcreteSinsemilla.exchange req)
      sapling := fun req => pure (ConcretePedersen.exchange req) }
  else { calls with receipts := rows, blake := blake }

/-- Local producers run before the residual authorizer. Script enrichment
and local JoinSplit signatures see only residual slots; they cannot supply or
alter any of the results later woven into the compatibility fold. -/
def withState (mode : LocalState.Mode) (authorization : MixedBlockValidation.ReceiptMode)
    (base : Backend Transport) : Backend Transport :=
  if !mode.enabled then base else
  { base with authorize := fun scope rows => do
      let plan : LocalState.Plan := ⟨mode, authorization, scope⟩
      let produced ← ExceptT.mk (pure (plan.produce.mapError produceFailure))
      let calls ← base.authorize scope rows
      let packet ← ExceptT.mk (pure ((plan.materialize produced calls.receipts).mapError
        (Failure.finish ∘ LocalState.Error.validation)))
      return stateExchanges mode calls packet.receipts }

/-- Bind direct uses of the state authorizer to the deployment of the supplied
prepared scope. The retained attempt checks its parent's next era earlier,
before entering the checker or issuing its backend. -/
def withSelectedState (p : Providers) (base : Backend Transport) : Backend Transport :=
  let state := withState p.state p.receiptMode base
  if p.config.isNone then state else
  { state with authorize := fun scope rows => do
      ExceptT.mk (pure (p.checkEra scope))
      state.authorize scope rows }

end Zcash.Runtime.Historical.BranchProbe
