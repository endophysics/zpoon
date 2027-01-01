module

public import Lean.Data.Json
public import Zcash.Experimental.NU8.Acceptance.Contract
public import Zcash.Experimental.NU8.Acceptance.MixedShieldedFinish

public section
namespace Zcash.Runtime.NU8LocalAction
open Lean Zcash.Experimental.NU8 Acceptance

abbrev Observer := Json → IO Unit

inductive SpendAuth where
  | individual | audit | conditional

def SpendAuth.name : SpendAuth → String
  | .individual => "individual"
  | .audit => "audit"
  | .conditional => "conditional"

def failure (j : MixedShielded.Job) (error : LocalActionCheck.Error) : Failure :=
  match j.pool with
  | .sapling => .operation .association "local Action on a Sapling job"
  | .orchard | .ironwood =>
    let tx := j.occurrence
    let pool : ActionPool := if j.pool == .ironwood then .ironwood else .orchard
    match error with
    | .association => .provider "local-action-association"
    | .fields => .rejected (.actionSource tx pool)
    | .variant => .unsupportedCause .mode "shielded signature variant"
    | .invalidProof => .rejected (.actionProof tx pool)
    | .unsupported => .unsupportedCause .deployment "local Action proof parameters"
    | .spend i => .rejected (.actionSpend tx pool i)
    | .binding => .rejected (.actionBinding tx pool)

private def position (i : Nat) (j : MixedShielded.Job) : List (String × Json) :=
  let (tx,version) : Nat × Nat := match j with
    | .old r _ => (r.ordinal, match r.view with | .v5 _ => 5 | .v6 _ => 6)
    | .modern row => (row.ordinal, 7)
  let pool := match j.pool with
    | .orchard => "orchard" | .ironwood => "ironwood" | .sapling => "sapling"
  [("job",toJson i),("transaction",toJson tx),("version",toJson version),("pool",.str pool)]

private def refused : LocalActionCheck.Error → List (String × Json)
  | .association => [("role",.str "association")]
  | .fields => [("role",.str "representation")]
  | .variant => [("role",.str "variant")]
  | .invalidProof | .unsupported => [("role",.str "proof")]
  | .spend i => [("role",.str "spendAuth"),("index",toJson i)]
  | .binding => [("role",.str "binding")]

private def reject (observe : Observer) (i : Nat) (j : MixedShielded.Job)
    (cause : LocalActionCheck.Error) : IO (Except Failure α) := do
  observe (.mkObj ([("accepted",.bool false)] ++ position i j ++ refused cause))
  return .error (failure j cause)

def ownerRefused (observe : Observer) (i : Nat) (j : MixedShielded.Job) : IO Unit :=
  observe (.mkObj ([("accepted",.bool false),("role",.str "spendAuthOwner")] ++ position i j))

def accept (observe : Observer) (i : Nat) (j : MixedShielded.Job)
    (mode : SpendAuth) (r : LocalActionCheck.Residual) : IO Unit := do
  let count := r.prepared.wire.actions.length
  let individual := match mode with | .conditional => 0 | _ => count
  observe (.mkObj (position i j ++ [("accepted",.bool true),("proof",.bool true),("binding",.bool true),
    ("spendAuth",.str mode.name),("spends",toJson count),("individualChecks",toJson individual)]))

/-- An ordinary action checks all physical signing sites, irrespective of
whether it would be eligible for an owned SpendAuth group. -/
def check (verify : LocalActionCheck.Checker) (session : Nat) (p : MixedShielded.Plan)
    (observe : Observer) (i : Nat) (j : MixedShielded.Job) : IO (Except Failure MixedShielded.Evidence) := do
  let owner := LocalActionCheck.owner session p.prepared i
  match LocalActionCheck.run verify owner j with
  | .error e => reject observe i j e
  | .ok none => reject observe i j .association
  | .ok (some e) =>
    accept observe i j .individual e.residual
    return .ok (.localAction e)

/-- The caller has already entered the live SpendAuth owner. Neither audit
nor conditional-positive processing checks these individual signatures twice. -/
def checkResidual (verify : LocalActionCheck.Checker) (session : Nat) (p : MixedShielded.Plan)
    (observe : Observer) (i : Nat) (j : MixedShielded.Job) :
    IO (Except Failure LocalActionCheck.Residual) := do
  let owner := LocalActionCheck.owner session p.prepared i
  match LocalActionCheck.runResidual verify owner j with
  | .error e => reject observe i j e
  | .ok none => reject observe i j .association
  | .ok (some e) => return .ok e

end Zcash.Runtime.NU8LocalAction
