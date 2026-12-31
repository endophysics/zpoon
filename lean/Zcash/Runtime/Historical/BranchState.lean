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
  | error => .finish error.validation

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
      if mode.trees then
        return { calls with
          receipts := packet.receipts
          history := fun call req => pure (ConcreteBlake.historyExchange call req)
          note := fun req => pure (ConcreteSinsemilla.exchange req)
          sapling := fun req => pure (ConcretePedersen.exchange req) }
      return { calls with receipts := packet.receipts } }

end Zcash.Runtime.Historical.BranchProbe
