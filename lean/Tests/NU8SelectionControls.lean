module

import Zcash.Runtime.NU8Selection

open Zcash.Experimental.NU8.Acceptance
open Lean Zcash.Runtime.Historical

/-- Trigger the peer only after the healthy exchange has returned. Observe
exit, not stdout: the next real exchange must consume the pending control. -/
private def exitIdle (marker : System.FilePath) (b : NoteTree.Backend) : IO Unit := do
  let some session ← b.session.get | throw (IO.userError "missing healthy stream")
  if (← session.child.tryWait).isSome then throw (IO.userError "premature supervisor exit")
  IO.FS.writeFile marker "exit\n"
  let limit := (← IO.monoMsNow) + 5000
  repeat
    -- Lean 4.37 reaps on its event loop. Wait for the cached status without
    -- reading stdout; the production exchange must still consume the control.
    if (← session.child.tryWait).isSome then break
    if (← IO.monoMsNow) ≥ limit then throw (IO.userError "idle supervisor still running")
    IO.sleep 5

/-- Component peer only. Exercise the shared exchange, ownership and latch
rather than a Python approximation of the Lean consumer. -/
private def lifecycle (channel provider marker : String) : IO Unit := do
  let initial ← match channel with
    | "sapling" => NoteTree.Backend.createSapling provider
    | "action" => NoteTree.Backend.create provider
    | _ => throw (IO.userError "unknown tree channel")
  let record ← IO.mkRef (none : Option Json)
  let monitor : NoteTree.Supervision := {broken := ← IO.mkRef false, capture := some record}
  let b := initial.supervise monitor
  let send := fun (job : Nat) => do
    let .ok n ← b.allocateJob | throw (IO.userError "missing job")
    unless n == job do throw (IO.userError "reused job")
    let query ← if channel == "sapling" then
      IO.ofExcept <| (SaplingTree.requestWire (⟨⟨job, 1, 2, 3⟩, 0,
        ⟨.empty, ⟨0, by decide⟩,
          Zcash.Pools.Sapling.NoteTree.uncommitted, Zcash.Pools.Sapling.NoteTree.uncommitted⟩⟩ :
        Zcash.Validation.Historical.SaplingTreeStaged.Request)).mapError reprStr
    else
      IO.ofExcept <| (NoteTree.requestWire (⟨⟨job, 1, 2, 3⟩, 0,
        ⟨.empty, ⟨0, by decide⟩,
          Zcash.Pools.Orchard.NoteTree.uncommitted, Zcash.Pools.Orchard.NoteTree.uncommitted⟩⟩ :
        Zcash.Validation.Historical.NoteTreeStaged.Request)).mapError reprStr
    b.exchangeJson query
  let positive := fun (job : Nat) => do
    let .ok rows ← send job | throw (IO.userError "missing positive")
    let .ok value := rows[0]!.getObjVal? "result" | throw (IO.userError "missing result")
    unless value == toJson (job + 40) do throw (IO.userError "wrong positive")
    monitor.confirm
  try
    positive 1
    exitIdle marker b
    record.set none
    let failure ← match ← send 2 with
      | .error .nativeRefusal => pure "refusal"
      | .error .transportFailure => pure "transport"
      | _ => throw (IO.userError "unexpected terminal outcome")
    unless (← b.session.get).isNone && (← b.activeJob.get).isNone do
      throw (IO.userError "stream or job not retired")
    monitor.confirm
    let some event ← record.get | throw (IO.userError "missing control")
    positive 3
    IO.println (Json.mkObj [("failure", .str failure), ("control", event)]).compress
  finally b.stop

/-- Test-only exchange. Save a genuine success and substitute it exactly once
at a later check of the identical header under a different owner. The normal
backend still runs; neither validation nor the verdict is overridden. -/
public def main (args : List String) : IO Unit := do
  if let ["--tree-lifecycle",channel,provider,marker] := args then
    return ← lifecycle channel provider marker
  if let "--late-recheck" :: height :: rest := args then
    let some h := height.toNat? | throw (IO.userError "expected height")
    unless 600 ≤ h do throw (IO.userError "expected active height")
    let owner ← IO.mkRef (none : Option Header.Request)
    let current ← IO.mkRef (none : Option Header.Request)
    let used ← IO.mkRef false
    Zcash.Runtime.NU8Selection.runWith rest fun b => {b with
      header := fun req => do
        current.set (some req)
        b.header req
      compare := fun mmr => do
        let actual ← b.compare mmr
        if mmr.leafCount != h - 599 then return actual
        let some now ← current.get | throw (IO.userError "missing checked owner")
        match ← owner.get with
        | none =>
          owner.set (some now)
          return actual
        | some prior =>
          if !(← used.get) && prior.raw == now.raw && prior.job != now.job then
            used.set true
            b.milestone "comparison:late"
            return .error (.operational "late comparison unavailable")
          return actual}
    unless ← used.get do throw (IO.userError "no rechecked late comparison")
    return
  if let "--tree-idle" :: rest := args then
    return ← IO.FS.withTempDir fun dir => do
      let marker := dir / "exit"
      let some native := rest[5]? | throw (IO.userError "missing native provider")
      Zcash.Runtime.NU8Selection.runWith rest id fun
        | 603 => some (.warm #["python3","-I","-S","-B","tools/nu8_selection_tree_fault.py",
                               "idle", native, marker.toString])
        | 604 => some (.reuse (exitIdle marker))
        | _ => none
  if let "--tree-faults" :: rest := args then
    -- Generation numbers are from the fixed H505 script. Discovery and
    -- all other publication edges use the production providers.
    return ← Zcash.Runtime.NU8Selection.runWith rest id fun g => do
      let kind ← match g with
        | 604 => some "timeout"
        | 797 => some "association"
        | 898 => some "refusal"
        | _ => none
      return .fault #["python3","-I","-S","-B","tools/nu8_selection_tree_fault.py",kind]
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
