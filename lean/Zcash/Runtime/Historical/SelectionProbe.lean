module

public import Zcash.Chain.Historical.SelectionExec
public import Zcash.Runtime.LegacyIdentity.Sha256
public import Zcash.Runtime.ReportSeries
import Zcash.Runtime.Historical.Ironwood
import Zcash.Runtime.Historical.BranchDiagnostics
import Zcash.Runtime.Historical.JoinSplitSignatures

public section

namespace Zcash.Runtime.Historical.SelectionProbe

open Lean Zcash.Chain.Historical Zcash.Chain.Historical.Selection
open Zcash.Runtime.Report

structure Session where
  book : Book
  saved : Option Ticket := none

private def policy (j : Json) : Except String Limits := do
  let value ← j.getObjVal? "anchor"
  let anchor ← if value == .null then pure Anchor.missing
    else if value == .str "research" then pure Anchor.research
    else do
      unless (← value.getObj?).size == 2 do throw "invalid anchor"
      pure (Anchor.settled (← value.getObjValAs? Nat "height") (← value.getObjValAs? String "block"))
  unless (← j.getObj?).size == 3 do throw "invalid policy"
  return ⟨anchor, ← j.getObjValAs? Nat "retainedFrom", ← j.getObjValAs? (Option Nat) "maxUndo"⟩

def label (status : Status) := ((reprStr status).splitOn ".").getLast!

private def describe (s : Book) (t : Tip) : Series := Series.object [
  ("rank", Series.value t.rank), ("height", Series.value t.path.state.height),
  ("tip", Series.value t.path.state.tip.displayHex), ("work", Series.value (toString (score t))),
  ("cut", Series.value (cut s.current.active t.path)),
  ("status", Series.value (label (assess s.limits s.current.active t.path)))]

private def failureDetail (e : Branch.Failure) : Document :=
  let (stage, reason) := match e with
    | .prepare (.prepare .localFuture) => ("prepare", "local-future")
    | .prepare (.prepare (.rejected _ .headerTime)) => ("prepare", "header-time")
    | .prepare (.prepare (.rejected _ .difficulty)) => ("prepare", "difficulty")
    | .prepare (.prepare (.rejected _ .parent)) => ("prepare", "parent")
    | .prepare (.prepare (.unsupported .nu8)) => ("capability", "nu8")
    | .prepare .transactionRoot => ("prepare", "transaction-root")
    | .prepare _ => ("prepare", "validation")
    | .finish (.joinSplitInputs (.localSignatureUnsupported _)) => ("capability", "joinsplit-signature")
    | .finish (.joinSplitInputs (.localSignatureInvalid ..)) => ("finish", "joinsplit-signature")
    | .finish (.joinSplitInputs (.localSignatureDisagreement ..)) => ("provider", "joinsplit-signature-disagreement")
    | .signatureDeployment => ("capability", "joinsplit-signature")
    | .finish (.joinSplitInputs (.localGroth16Invalid ..)) => ("finish", "sprout-groth16")
    | .finish (.joinSplitInputs (.localGroth16Disagreement ..)) => ("provider", "sprout-groth16-disagreement")
    | .finish (.joinSplitInputs (.localPhgrInvalid ..)) => ("finish", "sprout-phgr")
    | .finish (.joinSplitInputs (.localPhgrDisagreement ..)) => ("provider", "sprout-phgr-disagreement")
    | .finish (.completion .receipt) => ("finish", "receipt")
    | .finish _ => ("finish", "validation")
    | .nativeActionSignature _ => ("finish", "validation")
    | .localRecovery stop =>
      (if stop.contractFailure then "operational" else "finish", BranchDiagnostics.recoveryCode)
    | .localSapling .. => ("finish", "local-sapling")
    | .localAction error =>
      let stage := match error with
        | .source _ => "source"
        | .plan _ cause => if cause.invalidField then "finish" else if cause.providerFailure then "provider" else "source"
        | .unsupported _ => "capability"
        | .invalid _ | .invalidSignature .. | .disagreement _ => "finish"
      (stage, Ironwood.branchCode error)
    | .provider => ("operational", "provider")
    | .resource | .attemptBudget => ("operational", "resource")
    | .spool => ("report", "spool")
    | .wire _ => ("receive", "wire")
    | .localHeader _ => ("finish", "validation")
    | .stale | .unavailable => ("operational", "context")
    | .record => ("input", "record")
  let fields := match e with
    | .finish (.joinSplitInputs (.localSignatureInvalid tx adapter input))
    | .finish (.joinSplitInputs (.localSignatureDisagreement tx adapter input)) =>
      [("detail", json (JoinSplitSignatures.signatureDetail tx adapter input))]
    | .finish (.joinSplitInputs (.localGroth16Invalid tx js reason)) =>
      [("detail", object [("txIndex", value tx), ("joinSplitIndex", value js), ("checkError", value (reprStr reason))])]
    | .finish (.joinSplitInputs (.localGroth16Disagreement tx js)) =>
      [("detail", object [("txIndex", value tx), ("joinSplitIndex", value js)])]
    | .finish (.joinSplitInputs (.localPhgrInvalid tx js reason)) =>
      [("detail", object [("txIndex", value tx), ("joinSplitIndex", value js), ("checkError", value (reprStr reason))])]
    | .finish (.joinSplitInputs (.localPhgrDisagreement tx js)) =>
      [("detail", object [("txIndex", value tx), ("joinSplitIndex", value js)])]
    | .localRecovery stop => ("ordinal", value (BranchDiagnostics.recoveryOrdinal stop)) ::
        (BranchDiagnostics.recoveryFields stop).map (fun (name, field) => (name, json field))
    | .nativeActionSignature job => [("detail", BranchDiagnostics.nativeActionSignature job)]
    | _ => []
  object (("stage", value stage) :: ("reason", value reason) :: fields)

/-- A private command result. The enclosing actor persists mandatory evidence
before storing this session and only then delivers the chosen observation. -/
structure Transition where
  next : Option Session
  status : Status
  rank : Option Nat
  progress : Nat
  committed : Bool := false
  failure : Option Branch.Failure := none

def observation (snapshot : Zcash.Validation.Historical.State → IO Document)
    (s : Book) (step : Transition) (full : Bool) (spoolFailed : Bool) : IO (List (String × Document)) := do
  let active := s.current.active.state
  let state ← if full then snapshot active else pure (Series.text "null").document
  let checked := if full then Series.arrayList s.tips (describe s) else Series.text "null"
  let scalars := [("status", Series.value (if spoolFailed then "report" else label step.status)), ("rank", Series.value step.rank),
    ("generation", Series.value s.current.generation), ("revision", Series.value s.revision),
    ("height", Series.value active.height), ("tip", Series.value active.tip.displayHex),
    ("work", Series.value (toString active.chainWork)), ("progress", Series.value step.progress),
    ("checked", checked)]
  return scalars.map (fun entry => (entry.1,entry.2.document)) ++ [("state", state)] ++
    (if spoolFailed then [("failure", object [("stage", value "report"), ("reason", value "spool")])]
     else step.failure.toList.map (fun failure => ("failure", failureDetail failure)))

/-- One command can check one contender. Publication replays exactly the
selected suffix; applicant budgets are never clamped to a fixed maximum. -/
def checkAllowance (budget : Option Nat) : Nat := budget.getD 1

def publishAllowance (book : Book) (key : Ticket) (budget : Option Nat) : Nat :=
  match budget with
  | some n => n
  | none => ((findTip book key.rank).map (fun tip => tip.path.records.length - key.ancestor)).getD 0

/-- The CLI and the library submit the same operations. A typed input can
retain a malformed-framing distinction that the original CLI coalesces
with unavailable transaction formats. -/
inductive Command where
  | configure (limits : Limits)
  | receive (notice : Notice) (badWire : Zcash.Block.Supported.Error → Status)
  | rewind (rank : Nat)
  | plan
  | check (rank : Nat) (block : Branch.Candidate) (budget : Option Nat)
  | publish (key : Ticket) (budget : Option Nat)

def Command.name : Command → String
  | .configure _ => "workPolicy"
  | .receive .. => "workReceive"
  | .rewind _ => "workRewind"
  | .plan => "workPlan"
  | .check .. => "workCheck"
  | .publish .. => "workPublish"

def perform (checker : Nat → Branch.Checker IO) (publish : Nat → Book → Ticket → IO Result)
    (run : Session) (command : Command) : IO Transition := do
  let s := run.book
  let keep := fun book => some {run with book}
  let refuse := fun st => Transition.mk (some run) st none 0 false none
  match command with
  | .configure limits => return ⟨keep (configure s limits), .checked, none, 0, false, none⟩
  | .receive notice badWire =>
    match receiveExact s notice with
    | .error .unknownParent => return refuse .unknownParent
    | .error (.wire reason) => return {refuse (badWire reason) with failure := some (.wire reason)}
    | .ok (next, rank) =>
      let status := if s.revision == next.revision then Status.duplicate else .pending
      return ⟨keep next, status, some rank, 0, false, none⟩
  | .rewind rank =>
    match rewindKnown s rank with
    | .error reason => return refuse reason
    | .ok next =>
      return ⟨keep next, .checked, some rank, 0,
        next.current.active.state.height < s.current.active.state.height, none⟩
  | .plan =>
    match plan s with
    | .error reason => return ⟨some ⟨s, none⟩, reason, none, 0, false, none⟩
    | .ok key => return ⟨some ⟨s, some key⟩, .checked, some key.rank, 0, false, none⟩
  | .check rank block budget =>
    let (next, status) ← completeM (checker (s.current.generation + checkAllowance budget)) s rank block
    if status == .stale then return refuse .stale
    -- Only a real failed check contributes a new failure, not a duplicate.
    let failure := if next.revision != s.revision && status != .checked then
        next.refusals.head?.map Prod.snd else none
    return ⟨keep next, status, some rank, 0, false, failure⟩
  | .publish key budget =>
    let result ← publish (s.current.generation + publishAllowance s key budget) s key
    return ⟨some ⟨result.book, none⟩, result.status, some key.rank, result.progress,
      result.status == .published, result.failure⟩

/-- The stateful actor retains its own ticket. The transport cannot post a
path, a score, an ancestor index or a generation for the captured evidence.
The outer generation/revision compare is separate from pending ticket checks. -/
def operate (decode : Json → Except String Branch.Candidate) (checker : Nat → Branch.Checker IO)
    (publish : Nat → Book → Ticket → IO Result)
    (c : Branch.Controller) (session : Option Session) (j : Json) : IO Transition := do
  let s := (session.map (·.book)).getD (start c ⟨.missing, 0, none⟩)
  let refuse := fun st => Transition.mk session st none 0 false none
  let malformed := { (refuse .blocked) with failure := some .record }
  let .ok obj := j.getObj? | return malformed
  let .ok op := j.getObjValAs? String "op" | return malformed
  unless (j.getObjValAs? Nat "generation").toOption == some c.generation &&
      (j.getObjValAs? Nat "revision").toOption == some s.revision do return refuse .stale
  unless (j.getObjValAs? Bool "observe").isOk do return malformed
  let some run := session | do
    unless op == "workOpen" && obj.size == 8 do return refuse .blocked
    let profile := c.active.state.profile
    unless (j.getObjValAs? String "profile").toOption == some profile.profileId &&
        (j.getObjValAs? String "digest").toOption == some profile.profileSha256 &&
        (j.getObjValAs? String "genesis").toOption == some profile.consensus.genesis.blockHash.displayHex do
      return refuse .wrongContext
    let .ok limits := (j.getObjVal? "policy").bind policy | return malformed
    return ⟨some ⟨start c limits, none⟩, .checked, some 0, 0, false, none⟩
  let submit := perform checker publish run
  if op == "workAnnounce" && obj.size == 5 && (j.getObjValAs? Nat "advertised").isOk then
    return refuse .announced
  if op == "workPolicy" && obj.size == 5 then
    let .ok limits := (j.getObjVal? "policy").bind policy | return malformed
    return ← submit (.configure limits)
  if op == "workReceive" && obj.size == 7 then
    let .ok parent := j.getObjValAs? Nat "parent" | return malformed
    let .ok source := j.getObjVal? "sourceHex" | return malformed
    let .ok encoded := source.getStr? | return malformed
    let .ok time := j.getObjValAs? Nat "receivedAt" | return malformed
    unless encoded.utf8ByteSize ≤ 2 * 2100000 && time < 2^64 do return malformed
    let .ok raw := LegacyIdentity.decodeHex source | return malformed
    return ← submit (.receive ⟨parent, ⟨raw, time⟩⟩ (fun _ => .unsupported))
  if op == "workRewind" && obj.size == 5 then
    let .ok rank := j.getObjValAs? Nat "rank" | return malformed
    return ← submit (.rewind rank)
  if op == "workPlan" && obj.size == 4 then
    return ← submit (.plan)
  let budget := (j.getObjValAs? Nat "budget").toOption
  let extra := if budget.isSome then 1 else 0
  if op == "workCheck" && obj.size == 6 + extra then
    let .ok rank := j.getObjValAs? Nat "rank" | return malformed
    let .ok block := (j.getObjVal? "block").bind decode | return malformed
    return ← submit (.check rank block budget)
  if op == "workPublish" && obj.size == 5 + extra then
    let some key := run.saved | return refuse .stale
    unless (j.getObjValAs? (List Nat) "owner").toOption == some [key.generation, key.revision] do
      return refuse .stale
    return ← submit (.publish key budget)
  return malformed

end Zcash.Runtime.Historical.SelectionProbe
