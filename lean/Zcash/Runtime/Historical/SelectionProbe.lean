module

public import Zcash.Chain.Historical.SelectionExec
public import Zcash.Runtime.LegacyIdentity.Sha256
import Zcash.Runtime.Historical.Ironwood
import Zcash.Runtime.Historical.BranchDiagnostics

public section

namespace Zcash.Runtime.Historical.SelectionProbe

open Lean Zcash.Chain.Historical Zcash.Chain.Historical.Selection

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

private def label (status : Status) := ((reprStr status).splitOn ".").getLast!

private def describe (s : Book) (t : Tip) : Json := Json.mkObj [
  ("rank", toJson t.rank), ("height", toJson t.path.state.height),
  ("tip", .str t.path.state.tip.displayHex), ("work", .str (toString (score t))),
  ("cut", toJson (cut s.current.active t.path)),
  ("status", .str (label (assess s.limits s.current.active t.path)))]

private def failureDetail (e : Branch.Failure) : Json :=
  let (stage, reason) := match e with
    | .prepare (.prepare .localFuture) => ("prepare", "local-future")
    | .prepare (.prepare (.rejected _ .headerTime)) => ("prepare", "header-time")
    | .prepare (.prepare (.rejected _ .difficulty)) => ("prepare", "difficulty")
    | .prepare (.prepare (.rejected _ .parent)) => ("prepare", "parent")
    | .prepare (.prepare (.unsupported .nu8)) => ("capability", "nu8")
    | .prepare _ => ("prepare", "validation")
    | .finish (.joinSplitInputs (.localGroth16Invalid ..)) => ("finish", "sprout-groth16")
    | .finish (.joinSplitInputs (.localGroth16Disagreement ..)) => ("provider", "sprout-groth16-disagreement")
    | .finish (.completion .receipt) => ("finish", "receipt")
    | .finish _ => ("finish", "validation")
    | .nativeActionSignature _ => ("finish", "validation")
    | .localRecovery stop =>
      (if stop.contractFailure then "operational" else "finish", BranchDiagnostics.recoveryCode)
    | .localSapling .. => ("finish", "local-sapling")
    | .localAction error =>
      let stage := match error with
        | .source _ => "source"
        | .unsupported _ => "capability"
        | .invalid _ | .invalidSignature .. | .disagreement _ => "finish"
      (stage, Ironwood.branchCode error)
    | .provider => ("operational", "provider")
    | .resource => ("operational", "resource")
    | .stale | .record | .unavailable => ("operational", "context")
  let fields := match e with
    | .finish (.joinSplitInputs (.localGroth16Invalid tx js reason)) =>
      [("detail", Json.mkObj [("txIndex", toJson tx), ("joinSplitIndex", toJson js), ("checkError", toJson reason)])]
    | .finish (.joinSplitInputs (.localGroth16Disagreement tx js)) =>
      [("detail", Json.mkObj [("txIndex", toJson tx), ("joinSplitIndex", toJson js)])]
    | .localRecovery stop => ("ordinal", toJson (BranchDiagnostics.recoveryOrdinal stop)) ::
        BranchDiagnostics.recoveryFields stop
    | .nativeActionSignature job => [("detail", BranchDiagnostics.nativeActionSignature job)]
    | _ => []
  Json.mkObj (("stage", .str stage) :: ("reason", .str reason) :: fields)

private def emit (snapshot : Zcash.Validation.Historical.State → IO Json)
    (s : Book) (status : Status) (rank : Option Nat) (progress : Nat) (full : Bool)
    (failure : Option Branch.Failure := none) : IO Unit := do
  let active := s.current.active.state
  let out ← IO.getStdout
  let state ← if full then snapshot active else pure Json.null
  let checked := if full then Json.arr (s.tips.toArray.map (describe s)) else .null
  let row := Json.mkObj [("status", .str (label status)), ("rank", toJson rank),
    ("generation", toJson s.current.generation), ("revision", toJson s.revision),
    ("height", toJson active.height), ("tip", .str active.tip.displayHex),
    ("work", .str (toString active.chainWork)), ("progress", toJson progress),
    ("checked", checked), ("state", state)]
  let row := match failure with
    | none => row
    | some e => row.setObjVal! "failure" (failureDetail e)
  out.putStrLn row.compress
  out.flush

/-- The stateful actor retains its own ticket. The transport cannot post a
path, a score, an ancestor index or a generation for the captured evidence.
The outer generation/revision compare is separate from pending ticket checks. -/
def operate (decode : Json → Except String Branch.Candidate) (checker : Nat → Branch.Checker IO)
    (publish : Nat → Book → Ticket → IO Result)
    (snapshot : Zcash.Validation.Historical.State → IO Json) (c : Branch.Controller)
    (session : Option Session) (j : Json) : IO (Option Session) := do
  let s := (session.map (·.book)).getD (start c ⟨.missing, 0, none⟩)
  let full := (j.getObjValAs? Bool "observe").toOption.getD false
  let report := fun (next : Option Session) (status : Status) (rank : Option Nat) (progress : Nat) => do
    emit snapshot ((next.map (·.book)).getD s) status rank progress full
    pure next
  let refuse := fun st => report session st none 0
  let .ok obj := j.getObj? | return ← refuse .blocked
  let .ok op := j.getObjValAs? String "op" | return ← refuse .blocked
  unless (j.getObjValAs? Nat "generation").toOption == some c.generation &&
      (j.getObjValAs? Nat "revision").toOption == some s.revision do return ← refuse .stale
  unless (j.getObjValAs? Bool "observe").isOk do return ← refuse .blocked
  let some run := session | do
    unless op == "workOpen" && obj.size == 8 do return ← refuse .blocked
    let profile := c.active.state.profile
    unless (j.getObjValAs? String "profile").toOption == some profile.profileId &&
        (j.getObjValAs? String "digest").toOption == some profile.profileSha256 &&
        (j.getObjValAs? String "genesis").toOption == some profile.consensus.genesis.blockHash.displayHex do
      return ← refuse .wrongContext
    let .ok limits := (j.getObjVal? "policy").bind policy | return ← refuse .blocked
    return ← report (some ⟨start c limits, none⟩) .checked (some 0) 0
  let keep := fun book => some { run with book }
  if op == "workAnnounce" && obj.size == 5 && (j.getObjValAs? Nat "advertised").isOk then
    return ← refuse .announced
  if op == "workPolicy" && obj.size == 5 then
    let .ok limits := (j.getObjVal? "policy").bind policy | return ← refuse .blocked
    return ← report (keep (configure s limits)) .checked none 0
  if op == "workReceive" && obj.size == 7 then
    let .ok parent := j.getObjValAs? Nat "parent" | return ← refuse .blocked
    let .ok raw := (j.getObjVal? "sourceHex").bind LegacyIdentity.decodeHex | return ← refuse .blocked
    let .ok time := j.getObjValAs? Nat "receivedAt" | return ← refuse .blocked
    unless raw.size ≤ 2100000 && time < 2^64 do return ← refuse .blocked
    match receive s ⟨parent, ⟨raw, time⟩⟩ with
    | .error reason => return ← refuse reason
    | .ok (next, rank) =>
      let status := if s.revision == next.revision then Status.duplicate else .pending
      return ← report (keep next) status (some rank) 0
  if op == "workRewind" && obj.size == 5 then
    let .ok rank := j.getObjValAs? Nat "rank" | return ← refuse .blocked
    match rewindKnown s rank with
    | .error reason => return ← refuse reason
    | .ok next => return ← report (keep next) .checked (some rank) 0
  if op == "workPlan" && obj.size == 4 then
    match plan s with
    | .error reason => return ← report (some ⟨s, none⟩) reason none 0
    | .ok key => return ← report (some ⟨s, some key⟩) .checked (some key.rank) 0
  let .ok budget := j.getObjValAs? Nat "budget" | return ← refuse .blocked
  if budget > 1024 then return ← refuse .blocked
  let limit := c.generation + budget
  if op == "workCheck" && obj.size == 7 then
    let .ok rank := j.getObjValAs? Nat "rank" | return ← refuse .blocked
    let .ok block := (j.getObjVal? "block").bind decode | return ← refuse .blocked
    let (next, status) ← completeM (checker limit) s rank block
    if status == .stale then return ← refuse .stale
    -- Only a real failed check contributes a new failure; never report
    -- an earlier refusal on a duplicate, a preflight error or a success.
    if next.revision != s.revision && status != .checked then
      emit snapshot next status (some rank) 0 full (next.refusals.head?.map Prod.snd)
      return keep next
    return ← report (keep next) status (some rank) 0
  if op == "workPublish" && obj.size == 6 then
    let some key := run.saved | return ← refuse .stale
    unless (j.getObjValAs? (List Nat) "owner").toOption == some [key.generation, key.revision] do
      return ← refuse .stale
    let result ← publish limit s key
    return ← report (some ⟨result.book, none⟩) result.status (some key.rank) result.progress
  return ← refuse .blocked

end Zcash.Runtime.Historical.SelectionProbe
