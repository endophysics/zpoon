module

import Zcash.Runtime.NU8SpendReadback
meta import Zcash.Runtime.NU8SpendReadback

open Lean Zcash.Runtime.NU8SpendBatch

private def replaceFirst (j : Json) (name : String) (change : Json → Except String Json) :
    Except String Json := do
  let first :: tail ← j.getObjValAs? (List Json) name | throw s!"missing {name}"
  return j.setObjVal! name (toJson ((← change first) :: tail))

private def controls (ledger : Json) : Except String Unit := do
  let issued ← ledger.getObjValAs? (List Json) "issued"
  let first :: _ := issued | throw "need an issued allocation"
  let observed ← first.getObjVal? "trial"
  let allocation ← observed.getObjValAs? String "allocation"
  let c :: rest := allocation.toList | throw "empty first allocation"
  let replacement := String.ofList ((if c == 'a' then 'b' else 'a') :: rest)
  let other := observed.setObjVal! "allocation" (.str replacement)
  let changed ← replaceFirst ledger "issued" fun t => pure (t.setObjVal! "trial" other)
  unless (readClosedLedger changed).isOk == false do throw "different trial for the same retirement accepted"
  let duplicate ← replaceFirst ledger "issued" fun t => pure (t.setObjVal! "serial" (toJson 1))
  unless (readClosedLedger duplicate).isOk == false do throw "duplicate sequence accepted"
  let altered ← replaceFirst ledger "reports" fun report => replaceFirst report "chunks" fun c =>
    pure (c.setObjVal! "individual" (toJson [true, false]))
  unless (readClosedLedger altered).isOk == false do throw "different delivered individual result accepted"
  let foreign ← replaceFirst ledger "reports" fun report =>
    pure (report.setObjVal! "conditionalRanges" (toJson [[0, 2, 1]]))
  unless (readClosedLedger foreign).isOk == false do throw "borrowed conditional ticket accepted"
  let status ← replaceFirst ledger "reports" fun r => pure (r.setObjVal! "status" (.str "rejected"))
  if (readClosedLedger status).isOk then throw "relabelled acceptance"
  let cause ← replaceFirst ledger "reports" fun r => pure (r.setObjVal! "reason" (.str "quota"))
  if (readClosedLedger cause).isOk then throw "invented operational refusal"
  for field in ["fallback", "discrepancy"] do
    let bad ← replaceFirst ledger "reports" fun report => replaceFirst report "chunks" fun c =>
      pure (c.setObjVal! field (.bool true))
    if (readClosedLedger bad).isOk then throw s!"wrong {field} label"
  let reports ← ledger.getObjValAs? (Array Json) "reports"
  let some failed := reports[3]? | throw "no negative result"
  let forgery := reports.set! 3 (failed.setObjVal! "status" (.str "accepted"))
  if (readClosedLedger (ledger.setObjVal! "reports" (.arr forgery))).isOk then throw "relabelled rejection"

open Zcash.Experimental.NU8.Parallel.SpendBatch

example (r : ReservedChunk) (row : TicketReadback) (different : row.gate.mode ≠ r.mode) :
    row.check r = false := by
  cases h : row.check r with
  | false => rfl
  | true => exact (different (TicketReadback.checked_gate h).2.2.2.2.2.1).elim

example (r : ReservedChunk) (row : TicketReadback) (different : row.gate.quota ≠ r.quota) :
    row.check r = false := by
  cases h : row.check r with
  | false => rfl
  | true => exact (different (TicketReadback.checked_gate h).2.2.2.2.2.2.1).elim

private def failureControls (base : System.FilePath) : IO Unit := do
  let retry ← IO.ofExcept (Json.parse (← IO.FS.readFile (base / "preflight-retry.json")))
  let retried ← IO.ofExcept (readClosedLedger retry)
  unless retried.cap == 1 && retried.issued.length == 1 && retried.conditionalTickets == [0] &&
      retried.acceptedGroups == [(2, [0])] do throw (IO.userError "preflight changed retry attribution")
  let falseClaim ← IO.ofExcept (replaceFirst retry "reports" fun report =>
    pure (report.setObjVal! "conditionalRanges" (toJson [[0, 2, 0]])))
  if (readClosedLedger falseClaim).isOk then throw (IO.userError "preflight claimed the retry ticket")
  IO.println "preflight transport-eof: no debit, retry owns ticket 0, borrowed range rejected"
  for cause in ["entropy", "draw-check", "abandoned"] do
    let raw ← IO.ofExcept (Json.parse (← IO.FS.readFile (base / (cause ++ ".json"))))
    let ledger ← IO.ofExcept (readClosedLedger raw)
    let [row] := ledger.issued | throw (IO.userError "expected exactly one charged failure")
    let ok := match cause, row.allocation, row.aggregate with
      | "entropy", .fillFailure, .missing .notDispatched => true
      | "draw-check", .bytes _, .reply ⟨.error .drawCheck, some 32⟩ => true
      | "abandoned", .bytes _, .missing .abandoned => true
      | _, _, _ => false
    unless ok && ledger.conditionalTickets.isEmpty && ledger.acceptedGroups.isEmpty do
      throw (IO.userError s!"incorrect terminal observation: {cause}")
    IO.println s!"{cause}: charged, no certified ticket or successful group"

/-- Read the real session log. The source and native-lane checks are made by
    the accompanying offline reader, not by manufacturing a Plan from JSON. -/
public def main (args : List String) : IO Unit := do
  let file :: extra := args | throw (IO.userError "supply the format-2 pilot run.json [failure controls directory]")
  let run ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let ledger ← IO.ofExcept (run.getObjVal? "transcript")
  let closed ← IO.ofExcept (readClosedLedger ledger)
  unless closed.cap == 8 && closed.issued.length == 8 && closed.conditionalTickets == [1, 7] &&
      closed.acceptedGroups == [(2, [1])] && closed.controlTickets == [2, 3, 4, 5, 6] do throw (IO.userError "unexpected pilot coverage")
  IO.ofExcept (controls ledger)
  for base in extra do failureControls base
  IO.println s!"{closed.issued.length}/{closed.cap} charged slots; original conditional tickets {closed.conditionalTickets}; primitive controls {closed.controlTickets}"
  IO.println "Rejected trial substitution, duplicate ticket, changed individual, range, status, reason, fallback and discrepancy"
