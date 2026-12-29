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

/-- Read the real session log. The source and native-lane checks are made by
    the accompanying offline reader, not by manufacturing a Plan from JSON. -/
public def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "supply the format-2 pilot run.json")
  let run ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let ledger ← IO.ofExcept (run.getObjVal? "transcript")
  let closed ← IO.ofExcept (readClosedLedger ledger)
  unless closed.cap == 8 && closed.issued.length == 8 && closed.conditionalTickets == [1, 7] &&
      closed.controlTickets == [2, 3, 4, 5, 6] do throw (IO.userError "unexpected pilot coverage")
  IO.ofExcept (controls ledger)
  IO.println s!"{closed.issued.length}/{closed.cap} charged slots; original conditional tickets {closed.conditionalTickets}; primitive controls {closed.controlTickets}"
  IO.println "Rejected trial substitution, duplicate ticket, changed individual result and borrowed conditional range"
