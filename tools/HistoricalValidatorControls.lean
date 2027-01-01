import Zcash.Validator.Historical

open Zcash.Validator.Historical

private def expect (what : String) (run : IO (Except Error α)) : IO α := do
  let .ok x ← run | throw (IO.userError what)
  return x

private def require (condition : Bool) (what : String) : IO Unit :=
  unless condition do throw (IO.userError what)

/-- Extend the moved handle to the first original PHGR JoinSplit. Compare a
failed proof with the healthy submission at exactly the same retained parent. -/
private def phgr (h : Handle) (blocks : System.FilePath) (receivedAt : Nat) : IO Unit := do
  let input : System.FilePath → IO Input := fun path => do
    let bytes ← IO.FS.readBinFile path
    pure (⟨bytes, receivedAt⟩ : Input)
  let original := fun (height : Nat) =>
    let n := toString height
    input (blocks / (String.ofList (List.replicate (10 - n.length) '0') ++ n ++ ".raw"))
  let mut parent ← expect "H2" (current h)
  for height in [3:101] do
    let x ← expect s!"receive H{height}" (receive h parent (← original height))
    parent ← expect s!"check H{height}" (validate h x)
  let advance ← expect "nominate H100" (nominate h)
  let installed ← expect "install H100" (install h advance)
  require (installed.committed && installed.installed.state.tip == parent.state.tip &&
    parent.state.tip.displayHex == "0d304b9cc19e45b341a28ba20b0ab2139826fdcba8d47ad05557749ded329490") "H100"
  let bad ← input (blocks / ".." / "controls" / "malformed-phgr.raw")
  let rejected ← expect "receive malformed proof" (receive h parent bad)
  let .error (.rejected .rejected) ← validate h rejected | throw (IO.userError "PHGR negative")
  let raw ← original 101
  let issued ← expect "receive H101" (receive h parent raw)
  let checked ← expect "check H101" (validate h issued)
  let before ← expect "current H100" (current h)
  require (before.state.tip == parent.state.tip && checked.parent == some parent.rank &&
    checked.source == some raw && checked.state.height == 101) "H101 association or premature installation"
  let winner ← expect "nominate H101" (nominate h)
  let result ← expect "publish H101" (install h winner)
  let after ← expect "current H101" (current h)
  require (winner.commonHeight == 100 && winner.required == 1 && result.committed && result.progress == 1 &&
    result.delivery == .complete && after.state.tip == checked.state.tip &&
    after.state.tip.displayHex == "0cdbe1955e945ec1204cf5055417b5feec0df952b13baf5b6269850de189c8fb") "H101 publication"
  IO.println s!"H101 PHGR: malformed rejected, original checked and freshly installed {after.state.tip.displayHex}"

/-- Use the shipped original deployment and the original fixed Sprout corpus. -/
def main (args : List String) : IO Unit := do
  let [profile, blocks] := args | throw (IO.userError "expected original profile and blocks directory")
  let original := fun file => IO.FS.readBinFile (System.FilePath.mk blocks / file)
  let bytes ← IO.FS.readBinFile profile
  let .ok cfg := Config.ofProfile bytes (.local .legacy) | throw (IO.userError "profile")
  require (cfg.profile.profileSha256 == "fdc2c7a4c93340ddddc08427f3b683fd06bfeda51f8e1b27e26fb544da0a9218")
    "original profile fingerprint"
  let .ok spaced := Config.ofProfile (bytes.push 32) cfg.execution | throw (IO.userError "profile whitespace")
  require (spaced.profile.profileSha256 != cfg.profile.profileSha256) "profile hash did not bind original bytes"
  let some text := String.fromUTF8? bytes | throw (IO.userError "profile encoding")
  let .ok doc := Lean.Json.parse text | throw (IO.userError "profile JSON")
  let forged := doc.setObjVal! "profileSha256" (.str (String.ofList (List.replicate 64 '0')))
  let .error (.malformed _) := Config.ofProfile forged.compress.toUTF8 cfg.execution
    | throw (IO.userError "accepted supplied fingerprint")
  let oversize := ByteArray.mk (Array.replicate (Zcash.Types.maxBlockBytes + 1) 0)
  let .error (.malformed _) ← openGenesis cfg oversize | throw (IO.userError "oversize genesis")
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
  let .error (.malformed _) ← receive old root ⟨oversize, one.receivedAt⟩
    | throw (IO.userError "oversize block")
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
    IO.println s!"original profile {cfg.profile.profileSha256}; supplied fingerprint and oversize inputs refused"
    phgr h blocks one.receivedAt
  finally discard (close h)
  let .error .closed ← current h | throw (IO.userError "use after close")
