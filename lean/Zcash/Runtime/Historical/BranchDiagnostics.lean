module

public import Zcash.Chain.Historical.BranchExec
public import Lean.Data.Json
public import Zcash.Runtime.Historical.BranchReport

public section

namespace Zcash.Runtime.Historical.BranchDiagnostics

open Lean Zcash.Chain.Historical.Branch
open Zcash.Primitives.Historical (Job)

def recoveryCode : String := "local-coinbase-recovery"

def recoveryOrdinal : RecoveryFailure → Nat
  | .sapling job _ _ | .orchard job _ _ | .ironwood job _ _ => job.txIndex

/-- The typed stop retains the actual prefix; diagnostics report its length
and attempted operation without exposing intermediate cryptographic data. -/
def recoveryFields (failure : RecoveryFailure) : List (String × Json) :=
  let fields (pool : String) (index : Nat) (operation : Option String) (calls : Nat) :=
    [("pool", toJson pool), ("index", toJson index), ("operation", toJson operation),
      ("completedCalls", toJson calls)]
  match failure with
  | .sapling _ i stop => fields "sapling" i stop.operation stop.calls.length
  | .orchard _ i stop => fields "orchard" i stop.operation stop.calls.length
  | .ironwood _ i stop => fields "ironwood" i stop.operation stop.calls.length

def nativeActionSignature (job : Job) : Report.Document :=
  Report.object [("stage", Report.value "completion"), ("reason", Report.value "native_invalid"),
    ("job", Protocol.jobDocument job)]

end Zcash.Runtime.Historical.BranchDiagnostics
