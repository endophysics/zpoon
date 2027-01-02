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
  let .error (.rejected (.finish (.joinSplitInputs (.localPhgrInvalid tx js _)))) ← validate h rejected
    | throw (IO.userError "PHGR negative did not reach the original proof verifier")
  let unchanged ← expect "after PHGR refusal" (observe h)
  require (unchanged.state.tip == parent.state.tip &&
    unchanged.last.any (fun d => !d.committed && d.generation == unchanged.generation)) "PHGR refusal published"
  let .error .stale ← validate h rejected | throw (IO.userError "failed original submission reused")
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
  IO.println s!"H101 PHGR: original proof ({tx},{js}) rejected; healthy original freshly installed {after.state.tip.displayHex}"

/-- Supply an exclusive TMPDIR to let this process exercise real mandatory
spool failure without touching the parent process's temporary storage. -/
def main (args : List String) : IO Unit := do
  let sessionOnly := args.drop 3 == ["--session"]
  let [profile, blocks, tmp] := if sessionOnly then args.take 3 else args
    | throw (IO.userError "expected original profile, blocks directory, exclusive TMPDIR and optional --session")
  require ((← IO.getEnv "TMPDIR") == some tmp) "TMPDIR is not the exclusive test directory"
  let spool := System.FilePath.mk tmp
  let unavailable := System.FilePath.mk (tmp ++ ".unavailable")
  require ((← spool.isDir) && !(← unavailable.pathExists)) "expected unused exclusive spool directory"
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
  let .error (.malformed .transport _) := Config.ofProfile forged.compress.toUTF8 cfg.execution
    | throw (IO.userError "supplied fingerprint did not report profile document failure")
  let oversize := ByteArray.mk (Array.replicate (Zcash.Types.maxBlockBytes + 1) 0)
  let .error (.malformed .caller _) ← openGenesis cfg oversize | throw (IO.userError "oversize genesis")
  let genesis ← original "0000000000.raw"
  let one : Input := ⟨← original "0000000001.raw", 1794911646⟩
  let two : Input := ⟨← original "0000000002.raw", 1794911646⟩
  if sessionOnly then
    let .ok consensus := doc.getObjVal? "consensus" | throw (IO.userError "consensus")
    let .ok start := consensus.getObjVal? "genesis" | throw (IO.userError "genesis")
    for (field, cause) in [("emptySproutFrontier", "sprout-empty-tree"),
                            ("emptySaplingFrontier", "sapling-empty-tree")] do
      let .ok (.str prior) := start.getObjVal? field | throw (IO.userError field)
      let changed := start.setObjVal! field (.str (prior ++ "00"))
      let raw := doc.setObjVal! "consensus" (consensus.setObjVal! "genesis" changed)
      let .ok altered := Config.ofProfile raw.compress.toUTF8 cfg.execution | throw (IO.userError field)
      let .error (.unsupported .deployment reason) ← openGenesis altered genesis | throw (IO.userError field)
      require (reason.contains cause) "wrong startup gate"
    let test ← expect "empty-block handle" (openGenesis cfg genesis)
    try
      let parent ← expect "empty-block parent" (current test)
      let header := one.raw.extract 0 177
      let .error (.wire _) ← receive test parent ⟨header,one.receivedAt⟩
        | throw (IO.userError "missing transaction count accepted")
      let empty ← expect "framed empty block" (receive test parent ⟨header.push 0,one.receivedAt⟩)
      let issued ← expect "empty submission" (observe test)
      let .error (.rejected f) ← validate test empty
        | throw (IO.userError "empty block not rejected")
      let refused ← expect "empty rejection" (observe test)
      require (Error.code (.rejected f) == "empty-block" && refused.state.tip == parent.state.tip &&
        refused.generation == issued.generation + 1 && refused.revision == issued.revision + 1 &&
        refused.last.any (fun d => !d.committed && d.generation == refused.generation))
        "wrong empty-block cause or installed footprint"
      let .error .stale ← validate test empty | throw (IO.userError "empty rejection not retired")
      let healthy ← expect "same-parent H1" (receive test parent one)
      let child ← expect "same-parent healthy check" (validate test healthy)
      require (child.state.height == 1 && child.parent == some parent.rank) "same-parent H1 association"
      IO.println "H1 header missing count: wire; count zero: empty-block, retired; original H1 at same parent: checked"
    finally discard (close test)
    let test ← expect "fresh handle" (openGenesis cfg genesis)
    try
      let parent ← expect "fresh parent" (current test)
      let first ← expect "first registration" (receive test parent one)
      let before ← expect "registered first" (observe test)
      let second ← expect "second registration" (receive test parent two)
      let .error .stale ← validate test first | throw (IO.userError "older notice was still fresh")
      let after ← expect "registered second" (observe test)
      require (second.rank == first.rank + 1 && after.generation == before.generation &&
        after.revision == before.revision + 1 && after.last.any fun d =>
          before.last.any (·.invocation + 1 == d.invocation)) "token refusal changed the registration report"
      let next ← expect "first reopen" (openCut (← expect "first cut" (checkpoint test)))
      try
        let fresh ← expect "second reopen" (openCut (← expect "second cut" (checkpoint next)))
        try
          let .error .stale ← validate fresh second | throw (IO.userError "pre-transfer notice still usable")
          let seen ← expect "use twice-reopened handle" (observe fresh)
          require (seen.state.tip == after.state.tip && seen.generation == after.generation &&
            seen.revision == after.revision) "stale use changed twice-reopened handle"
        finally discard (close fresh)
      finally discard (close next)
      IO.println "second reopen: prior submission stale; new owner observation retained"
    finally discard (close test)
    IO.println "both empty-tree cache refusals; second notice superseded first without checking it"
  let fail ← IO.mkRef false
  let frames ← IO.mkRef (0 : Nat)
  let terminal ← IO.mkRef ""
  -- Preserve the contiguous prefix before the deliberate sink interruption.
  let capture ← IO.mkRef (← (← IO.getEnv "ZPOON_CAPTURE_PREFIX").mapM fun file =>
    IO.FS.Handle.mk file .write)
  let sink := fun line : String => do
    if ← fail.get then throw (IO.userError "unavailable output")
    if let some file ← capture.get then file.putStr line
    frames.modify (· + 1)
    terminal.set line
  let policy : Limits := ⟨.research, 0, none⟩
  let old ← expect "open" (openGenesis {cfg with limits := policy, sink := some sink} genesis)
  let root ← expect "root" (current old)
  let .error (.malformed .caller _) ← receive old root ⟨oversize, one.receivedAt⟩
    | throw (IO.userError "oversize block")
  let .error (.wire _) ← receive old root ⟨ByteArray.empty, one.receivedAt⟩
    | throw (IO.userError "malformed wire input")
  let .error (.malformed .caller _) ← receive old root {one with receivedAt := 2^64}
    | throw (IO.userError "unrepresentable local time")
  let orphan ← expect "context receive" (receive old root two)
  let .error (.selection .wrongContext) ← validate old orphan
    | throw (IO.userError "framed block checked against the wrong parent did not refuse context")
  let first ← expect "receive" (receive old root one)
  if sessionOnly then
    let earlier ← expect "earlier receipt" (receive old root {one with receivedAt := one.receivedAt - 1})
    let pre ← expect "before earlier check" (observe old)
    let .error .stale ← validate old earlier | throw (IO.userError "earlier receipt associated")
    let post ← expect "after earlier check" (observe old)
    require (earlier.rank == first.rank && post.generation == pre.generation && post.revision == pre.revision &&
      post.last.any fun d => !d.committed && d.progress == 0 && pre.last.any (·.invocation + 1 == d.invocation))
      "reported stale treated as an early token error or an attempt"
    let x ← expect "zero storage occurrence" (receive old root one)
    IO.FS.rename spool unavailable
    let denied ← try validate old x 0 finally IO.FS.rename unavailable spool
    let .error (.operational .spool _) := denied | throw (IO.userError "quota masked mandatory spool denial")
    let after ← expect "after denied quota" (observe old)
    require (after.generation == post.generation + 1 && after.revision == post.revision &&
      after.state.tip == root.state.tip) "denied quota installed or revised the book"
    IO.println "earlier receipt reported stale; denied zero-budget check withheld; prior rank retained"
  let first ← if sessionOnly then expect "reacquire receipt" (receive old root one) else pure first
  let .error (.quota quota) ← validate old first 0 | throw (IO.userError "check quota")
  require (quota.resource == .attemptBudget && quota.available == some 0 && quota.reached == some 0)
    "wrong attempt quota kind or counts"
  let .error .stale ← validate old first | throw (IO.userError "consumed occurrence")
  let x ← expect "receive retry" (receive old root one)
  require (x.rank == first.rank) "receipt ordinal changed"
  let a ← expect "check first" (validate old x 2)
  let early ← expect "receive early successor" (receive old a {two with receivedAt := 0})
  let .error (.deferred .time) ← validate old early (if sessionOnly then 2 else 1) | throw (IO.userError "early receipt was not deferred")
  let .error .stale ← validate old early | throw (IO.userError "deferred submission reused")
  let y ← expect "receive successor" (receive old a two)
  require (y.rank == early.rank) "new receipt time changed original ordinal"
  let b ← expect "check successor" (validate old y)
  require (a.source == some one && b.source == some two && b.parent == some a.rank) "source association"
  let before ← expect "observe" (observe old)
  require (before.state.height == 0 && b.state.height == 2) "private checking installed a child"
  let obsolete ← expect "first nomination" (nominate old)
  let key ← expect "second nomination" (nominate old)
  let .error .stale ← install old obsolete | throw (IO.userError "replaced nomination")
  require (key.required == 2 && key.rank == b.rank && key.commonHeight == 0) "wrong work winner"
  let failed ← expect "refused replacement" (install old key (some 1))
  let some (.quota quota) := failed.refusal | throw (IO.userError "refusal classification")
  require (quota.resource == .replacementBudget && quota.reached == some 1) "wrong replacement quota"
  require (!failed.committed && failed.progress == 1 && failed.installed.state.tip == root.state.tip &&
    failed.installed.generation > before.generation && failed.delivery == .complete) "private suffix escaped"
  let .error .stale ← install old key | throw (IO.userError "spent ticket")
  if sessionOnly then
    let zero ← expect "nominate before denied quota" (nominate old)
    let pre ← expect "observe before denied quota" (observe old)
    IO.FS.rename spool unavailable
    let stop ←
      try expect "deny mandatory quota row" (install old zero (some 0))
      finally IO.FS.rename unavailable spool
    let some (.operational .spool _) := stop.refusal | throw (IO.userError "quota masked denied installation row")
    let .error .stale ← install old zero | throw (IO.userError "quota-row failure retained ticket")
    let seen ← expect "observe withheld quota" (observe old)
    require (!stop.committed && stop.progress == 0 && stop.installed.state.tip == root.state.tip &&
      seen.generation == pre.generation + 1 && seen.generation == stop.installed.generation &&
      seen.revision == pre.revision && seen.rank == pre.rank && seen.state.tip == pre.state.tip &&
      seen.last.any fun d => !d.committed && d.generation == seen.generation && d.progress == 0)
      "denied installation quota changed selection or reported wrong progress"
    IO.println "denied zero-budget install row withheld; ticket spent and incumbent retained"
  let denied ← expect "nominate before mandatory spool failure" (nominate old)
  IO.FS.rename spool unavailable
  let notSaved ←
    try expect "install with unavailable spool" (install old denied)
    finally IO.FS.rename unavailable spool
  let some (.operational .spool _) := notSaved.refusal | throw (IO.userError "missing typed spool refusal")
  let still ← expect "observe after spool failure" (observe old)
  let kept ← expect "retained tip after spool failure" (retained old b.rank)
  require (!notSaved.committed && notSaved.progress == 0 && notSaved.delivery == .complete &&
    still.state.tip == root.state.tip && still.generation == notSaved.installed.generation &&
    still.generation > failed.installed.generation && kept.source == some two &&
    still.last.any (fun d => !d.committed && d.generation == still.generation)) "spool refusal lost or installed state"
  let .error .stale ← install old denied | throw (IO.userError "spool-refused ticket reused")
  let still ← if sessionOnly then do
    let ticket ← expect "nominate for denied checked row" (nominate old)
    let pre ← expect "before denied checked row" (observe old)
    IO.FS.rename spool unavailable
    let withheld ←
      try expect "deny first checked row" (install old ticket (some 1))
      finally IO.FS.rename unavailable spool
    let seen ← expect "after denied checked row" (observe old)
    let some (.operational .spool _) := withheld.refusal | throw (IO.userError "quota masked denied first row")
    require (ticket.required == 2 && !withheld.committed && withheld.progress == 0 &&
      seen.generation == pre.generation + 1 && seen.revision == pre.revision &&
      seen.rank == pre.rank && seen.state.tip == pre.state.tip && seen.generation == withheld.installed.generation)
      "explicit budget denial changed the incumbent or advanced the wrong clock"
    let .error .stale ← install old ticket | throw (IO.userError "denied first row retained ticket")
    IO.println "explicit one-attempt budget: first mandatory row denied, progress zero; observed and spent"
    pure seen
  else pure still
  let next ← expect "renominate" (nominate old)
  if sessionOnly then
    let refused ← expect "rewind to checked non-ancestor" (rewind old b)
    let some (.selection .wrongContext) := refused.refusal | throw (IO.userError "wrong non-ancestor result")
    require (!refused.committed && refused.progress == 0 && refused.installed.generation == still.generation &&
      refused.installed.revision == still.revision && refused.installed.state.tip == root.state.tip)
      "refused non-ancestor rewind changed the book"
  if let some file ← capture.get then file.flush
  capture.set none
  fail.set true
  let out ← expect "publication with torn output" (install old next)
  require (out.committed && out.refusal.isNone && out.delivery == .incomplete && out.progress == 2 &&
    out.installed.state.tip == b.state.tip && out.installed.rank == b.rank) "delivery rolled back publication"
  let published ← expect "observe after torn publication" (observe old)
  require (published.state.tip == out.installed.state.tip &&
    published.revision == out.installed.revision && published.generation == out.installed.generation &&
    published.last.any (fun d => d.committed && d.operation == some "workPublish" &&
      d.progress == out.progress && d.delivery == .incomplete &&
      published.incomplete.any (fun missing => missing.invocation == d.invocation))) "torn delivery changed observation"
  if sessionOnly then
    let active ← expect "current after torn delivery" (current old)
    require (active.rank == b.rank && active.state.tip == b.state.tip) "torn report lost current rank"
    IO.println "non-ancestor refused; same ticket committed despite torn output; observe and current agree"
  let .error .stale ← install old next | throw (IO.userError "torn delivery allowed stale replay")
  fail.set false
  let cut ← expect "checkpoint" (checkpoint old)
  let .error .closed ← observe old | throw (IO.userError "use after transfer")
  let h ← expect "open cut" (openCut cut)
  try
    if sessionOnly then
      let .error .closed ← current old | throw (IO.userError "old owner revived on reopen")
      let resumed ← expect "observe reopened" (observe h)
      require (resumed.state.tip == b.state.tip && resumed.rank == b.rank) "spent probe changed new owner"
    let .error .closed ← openCut cut | throw (IO.userError "cut reopened twice")
    let .error .stale ← rewind h root | throw (IO.userError "foreign retained capability")
    let .error .stale ← install h next | throw (IO.userError "foreign election capability")
    let h1 ← expect "retained parent" (retained h a.rank)
    let undo ← expect "rewind" (rewind h h1)
    require (undo.committed && undo.installed.state.tip == a.state.tip) "rewound wrong ancestor"
    let retry ← expect "retry winner" (nominate h)
    let allowance := if sessionOnly then retry.required + 1 else retry.required
    let final ← expect "healthy reinstall" (install h retry (some allowance))
    if sessionOnly then
      require (final.progress == retry.required && allowance == 2) "surplus charged as replacement work"
      IO.println "deferred with budget 2; current old refused after reopen; surplus publication consumed one of two"
    let after ← expect "final state" (observe h)
    require (retry.required == 1 && retry.commonHeight == 1 && final.delivery == .complete && final.committed &&
      after.state.tip == b.state.tip && after.state.chainWork == b.state.chainWork &&
      after.incomplete.any (fun d => d.committed && d.generation == out.installed.generation)) "lost publication"
    let count ← frames.get
    let last ← terminal.get
    require (count > 0 && last.endsWith "\n" && last.contains "\"complete\"")
      s!"incomplete stream: {count} frames, last={last.take 160}"
    IO.println s!"checked H1,H2 after time/context/quota contrast; quota progress={failed.progress}; mandatory spool withheld progress={notSaved.progress}; installed={after.state.height} tip={after.state.tip.displayHex} generation={after.generation}; incomplete delivery retained; replay={final.progress}; frames={count}"
    IO.println s!"original profile {cfg.profile.profileSha256}; supplied fingerprint and oversize inputs refused"
    unless sessionOnly do phgr h blocks one.receivedAt
  finally discard (close h)
  let .error .closed ← current h | throw (IO.userError "use after close")
