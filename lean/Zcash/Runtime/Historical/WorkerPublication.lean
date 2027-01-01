module

public import Zcash.Runtime.Historical.BranchReport
public import Zcash.Runtime.Historical.BranchAttemptReport
public import Zcash.Runtime.Historical.BranchReplay
public import Zcash.Runtime.Report

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerPublication

open Zcash.Chain.Historical.Branch
open Zcash.Chain.Historical
open Zcash.Runtime.Report

structure AttemptContext where
  invocation : Nat
  owner : List Nat
  operation : Option String
  mode : Document
  failedAttempt : IO.Ref (Option Document)

/-- The spool is monotone: a torn append invalidates further writes for this
invocation, without erasing any previously acknowledged prefix. -/
def persistPublication (spool : Attempts) (spoolFailed : IO.Ref Bool) (body : Document) : IO Bool := do
  if ← spoolFailed.get then return false
  let saved ← spool.recordMandatory body
  unless saved do spoolFailed.set true
  return saved

private def attemptIdentity (context : AttemptContext) (c : Controller) (input : Candidate) :
    List (String × Document) :=
  [("invocation", value context.invocation), ("owner", value context.owner), ("operation", value context.operation),
    ("mode", context.mode), ("generation", value c.generation), ("parent", value c.active.state.tip.displayHex),
    ("height", value (c.active.state.height + 1)), ("profile", value c.active.state.profile.profileId),
    ("profileSha256", value c.active.state.profile.profileSha256), ("receivedAt", value input.source.receivedAt)]

/-- Record authorization against the exact entered parent, original bytes,
received time and caller receipts. A successful row contains both the exact
finisher receipts and the local authorizations absent from that schedule. -/
@[no_expose] def attemptDocument (context : AttemptContext) (c : Controller) (input : Candidate)
    (answer : Except Failure (Checked c input)) : Document :=
  let (status, reason, normalized, localAuthorization) := match answer with
    | .error e => ("refused", code e, text "null", text "null")
    | .ok ok => ("checked", "ok", Protocol.encodeReceiptsDocument ok.result.receipts,
        localAuthorizationDocument ok)
  object (attemptIdentity context c input ++ [("kind", value "attempt"), ("sourceHex", hex input.source.raw),
    ("supplied", Protocol.encodeReceiptsDocument input.receipts), ("normalized", normalized),
    ("localAuthorization", localAuthorization), ("status", value status), ("reason", value reason)])

/-- The wrapper cannot return the checker's successful result before its
mandatory record is acknowledged. On spool failure retain small identifying
metadata only; it is not replayable evidence and never licenses publication. -/
@[no_expose] def persistAttempt (context : AttemptContext) (spool : Attempts) (spoolFailed : IO.Ref Bool)
    (check : Checker IO) : Checker IO := fun c input => do
  let answer ← check c input
  if ← persistPublication spool spoolFailed (attemptDocument context c input answer) then return answer
  context.failedAttempt.set (some (object (attemptIdentity context c input ++
    [("incomplete", value "spool"), ("sourceBytes", value input.source.raw.size),
     ("reason", value (match answer with | .error e => code e | .ok _ => "checked"))])))
  return .error .resource

/-- Actual retained replay uses freshly checked occurrences and the selected
provider's residual receipt projection at the original normalization site. -/
def chooseRetained (p : Providers) (localSprout : Bool) (actions : Option ActionPolicy)
    (realize : Backend Transport → Backend Transport)
    (wrap : Checker IO → Checker IO) (limit : Nat) (book : Selection.Book) (key : Selection.Ticket) :
    IO Selection.Result :=
  Selection.publishM (wrap (attemptWith p limit (replayBackend p realize) localSprout actions)) book key

/-- Do not replay a selected action on failure. `false` means that the
caller must retain the incumbent rather than install the private result. -/
def sealSelected (spool : Attempts) (failed : IO.Ref Bool) (choose : IO α)
    (evidence : α → Option Document) : IO (α × Bool) := do
  let chosen ← choose
  let saved ← match evidence chosen with
    | some row => persistPublication spool failed row
    | none => pure (!(← failed.get))
  return (chosen, saved)

def installAndReport (state : IO.Ref α) (chosen : α) (deliver : α → IO β) : IO β := do
  state.set chosen
  deliver chosen

/-- Retire all attempted generations without installing any private state. -/
def rollback (before proposed : Controller) : Controller :=
  ⟨before.active, max (before.generation + 1) proposed.generation⟩

/-- A mandatory publication record is prepared only for the already chosen
controller. Report transport can neither substitute it nor rerun validation. -/
def identity (invocation : Nat) (c : Controller) : Document :=
  object [("invocation", value invocation), ("generation", value c.generation),
    ("height", value c.active.state.height), ("tip", value c.active.state.tip.displayHex),
    ("head", value (c.active.records.head?.map Edge.issued))]

end Zcash.Runtime.Historical.BranchProbe.WorkerPublication
