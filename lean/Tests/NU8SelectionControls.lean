module

import Zcash.Runtime.NU8Selection

open Zcash.Experimental.NU8.Acceptance

/-- Test-only exchange. Save a genuine success and substitute it exactly once
at a later check of the identical header under a different owner. The normal
backend still runs; neither validation nor the verdict is overridden. -/
public def main (args : List String) : IO Unit := do
  if let "--tree-faults" :: rest := args then
    -- Generation numbers are from the fixed H505 script. Discovery and
    -- all other publication edges use the production providers.
    return ← Zcash.Runtime.NU8Selection.runWith rest id fun g => do
      let kind ← match g with
        | 604 => some "timeout"
        | 797 => some "association"
        | 898 => some "refusal"
        | _ => none
      return #["python3","-I","-S","-B","tools/nu8_selection_tree_fault.py",kind]
  let saved ← IO.mkRef (none : Option Header.Request)
  let used ← IO.mkRef false
  Zcash.Runtime.NU8Selection.runWith args fun b => {b with header := fun req => do
    let answer ← b.header req
    let .result owner true := answer | return answer
    unless owner = req do throw (IO.userError "foreign control requires healthy provider")
    match ← saved.get with
    | none => saved.set (some owner)
    | some old =>
      if !(← used.get) && old.raw == owner.raw && old.n == owner.n && old.k == owner.k && old.job != owner.job then
        used.set true
        b.milestone s!"foreign-header:{old.job}:{owner.job}"
        return .result old true
    return answer}
  unless ← used.get do throw (IO.userError "foreign control did not reach repeated operation")
