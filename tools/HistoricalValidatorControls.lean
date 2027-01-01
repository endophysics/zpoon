import Zcash.Validator.Historical

open Zcash.Validator.Historical

private def expect (what : String) (run : IO (Except Error α)) : IO α := do
  let .ok x ← run | throw (IO.userError what)
  return x

private def require (condition : Bool) (what : String) : IO Unit :=
  unless condition do throw (IO.userError what)

/-- Use the same initialization profile as the selected CLI, and the original
fixed Sprout corpus at `fixtures/historical/sprout/blocks`. -/
def main (args : List String) : IO Unit := do
  let [init, blocks] := args | throw (IO.userError "expected initialization profile and blocks directory")
  let original := fun file => IO.FS.readBinFile (System.FilePath.mk blocks / file)
  let .ok cfg := Config.ofProfile (← IO.FS.readBinFile init) (.local .legacy)
    | throw (IO.userError "profile")
  let genesis ← original "0000000000.raw"
  let one : Input := ⟨← original "0000000001.raw", 1794911646⟩
  let two : Input := ⟨← original "0000000002.raw", 1794911646⟩
  let fail ← IO.mkRef false
  let frames ← IO.mkRef (0 : Nat)
  let terminal ← IO.mkRef ""
  let sink := fun line : String => do
    if ← fail.get then throw (IO.userError "unavailable output")
    frames.modify (· + 1)
    terminal.set line
  let policy : Limits := ⟨.research, 0, none⟩
  let old ← expect "open" (openGenesis {cfg with limits := policy, sink := some sink} genesis)
  let root ← expect "root" (current old)
  let .error (.malformed _) ← receive old root ⟨ByteArray.empty, one.receivedAt⟩
    | throw (IO.userError "malformed input")
  let .error (.malformed _) ← receive old root {one with receivedAt := 2^64}
    | throw (IO.userError "unrepresentable local time")
  let orphan ← expect "context receive" (receive old root two)
  let .error (.rejected .unknownParent) ← validate old orphan
    | throw (IO.userError "context refusal")
  let first ← expect "receive" (receive old root one)
  let .error (.quota _) ← validate old first 0 | throw (IO.userError "check quota")
  let .error .stale ← validate old first | throw (IO.userError "consumed occurrence")
  let x ← expect "receive retry" (receive old root one)
  require (x.rank == first.rank) "receipt ordinal changed"
  let a ← expect "check first" (validate old x)
  let y ← expect "receive successor" (receive old a two)
  let b ← expect "check successor" (validate old y)
  require (a.source == some one && b.source == some two && b.parent == some a.rank) "source association"
  let before ← expect "observe" (observe old)
  require (before.state.height == 0 && b.state.height == 2) "private checking installed a child"
  let obsolete ← expect "first nomination" (nominate old)
  let key ← expect "second nomination" (nominate old)
  let .error .stale ← install old obsolete | throw (IO.userError "replaced nomination")
  require (key.required == 2 && key.rank == b.rank && key.commonHeight == 0) "wrong work winner"
  let failed ← expect "refused replacement" (install old key (some 1))
  let some (.quota _) := failed.refusal | throw (IO.userError "refusal classification")
  require (!failed.committed && failed.progress == 1 && failed.installed.state.tip == root.state.tip &&
    failed.installed.generation > before.generation && failed.delivery == .complete) "private suffix escaped"
  let .error .stale ← install old key | throw (IO.userError "spent ticket")
  let next ← expect "renominate" (nominate old)
  fail.set true
  let out ← expect "publication with torn output" (install old next)
  require (out.committed && out.refusal.isNone && out.delivery == .incomplete && out.progress == 2 &&
    out.installed.state.tip == b.state.tip && out.installed.rank == b.rank) "delivery rolled back publication"
  fail.set false
  let cut ← expect "checkpoint" (checkpoint old)
  let .error .closed ← observe old | throw (IO.userError "use after transfer")
  let h ← expect "open cut" (openCut cut)
  try
    let .error .closed ← openCut cut | throw (IO.userError "cut reopened twice")
    let .error .stale ← rewind h root | throw (IO.userError "foreign retained capability")
    let h1 ← expect "retained parent" (retained h a.rank)
    let undo ← expect "rewind" (rewind h h1)
    require (undo.committed && undo.installed.state.tip == a.state.tip) "rewound wrong ancestor"
    let retry ← expect "retry winner" (nominate h)
    let final ← expect "healthy reinstall" (install h retry)
    let after ← expect "final state" (observe h)
    require (retry.required == 1 && retry.commonHeight == 1 && final.delivery == .complete && final.committed &&
      after.state.tip == b.state.tip && after.state.chainWork == b.state.chainWork &&
      after.incomplete.any (fun d => d.committed && d.generation == out.installed.generation)) "lost publication"
    let count ← frames.get
    let last ← terminal.get
    require (count > 0 && last.endsWith "\n" && last.contains "\"complete\"")
      s!"incomplete stream: {count} frames, last={last.take 160}"
    IO.println s!"checked H1,H2; refused progress={failed.progress}; installed={after.state.height} tip={after.state.tip.displayHex} generation={after.generation}; incomplete delivery retained; replay={final.progress}; frames={count}"
  finally discard (close h)
  let .error .closed ← current h | throw (IO.userError "use after close")
