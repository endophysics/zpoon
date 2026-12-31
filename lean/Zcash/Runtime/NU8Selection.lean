module

import all Zcash.Runtime.NU8Acceptance
public import Zcash.Runtime.NU8Acceptance
public import Zcash.Experimental.NU8.Selection.Exec
import Zcash.Runtime.NU8ProtocolPedersen
import Zcash.Runtime.NU8BatchOwner
import Zcash.Runtime.NU8MonetaryReadback

public section
namespace Zcash.Runtime.NU8Selection
open Lean Zcash.Chain.Historical Zcash.Runtime.Historical
open Zcash.Experimental.NU8.Selection
open Zcash.Chain.Historical.Selection (Anchor Limits Status Notice)

structure Session where
  book : Book
  saved : Option Ticket := none
  capacity : Nat := defaultCapacity
  batch : Option NU8BatchOwner.Handle := none

private def cost (t : Ticket) (limit : Nat) : Json := Json.mkObj [
  ("capacity", toJson limit), ("required", toJson t.required),
  ("withinCapacity", toJson (t.withinCapacity limit))]

/-- Only the test executable supplies a different tree command. The real
backend still allocates the job and checks every reply. -/
inductive TreeChange where
  | fault (command : Array String)
  | warm (command : Array String)
  | reuse (prepare : NoteTree.Backend → IO Unit)

abbrev TreeControl := Nat → Option TreeChange

private def withTree {α : Type} (b : NoteTree.Backend) (control : TreeControl) (g : Nat)
    (traces : IO.Ref (Array Json)) (act : NoteTree.Backend → IO α) : IO α := do
  let some supervisor := b.supervision | throw (IO.userError "missing selector deadline")
  let (command, deadlineMs) ← match control g with
    | none =>
      let result ← act b
      supervisor.confirm
      return result
    | some (.warm command) =>
      b.stop
      let result ← act (b.supervise {supervisor with command})
      supervisor.confirm
      return result
    | some (.fault command) =>
      b.stop
      pure (command, 1000)
    | some (.reuse prepare) =>
      prepare b
      pure (supervisor.command, supervisor.deadlineMs)
  let capture ← IO.mkRef (none : Option Json)
  let controlled := b.supervise {supervisor with command, deadlineMs, capture := some capture}
  let result ← act controlled
  supervisor.confirm
  let some observed ← capture.get | throw (IO.userError "controlled exchange not entered")
  unless (← b.session.get).isNone && (← b.activeJob.get).isNone do
    throw (IO.userError "tree stream or owner not retired")
  traces.modify fun rows => rows.modify (rows.size - 1) fun row =>
    row.setObjVal! "treeFault" (observed.setObjVal! "retired" (.bool true))
  return result

private def label (e : Status) := ((reprStr e).splitOn ".").getLast!

private def phase (i : Image) := if i.recent.isEmpty then "historical" else "modern"

private def tip (i : Image) := match i.phase with
  | .historical s => s.tip.displayHex
  | .modern s => s.tip.displayHex

private def describe (root : Branch.Path) (s : Book) (showAssurance : Bool) (t : Tip) : Json := Json.mkObj ([
  ("rank",toJson t.rank),("height",toJson t.path.image.height),("tip",.str (tip t.path.image)),
  ("phase",.str (phase t.path.image)),("work",.str (toString (score t))),
  ("cut",toJson (ancestor s.current.active t.path)),
  ("status",.str (label (assess s.journal.limits s.current.active t.path))),
  ("monetary",NU8MonetaryReadback.image root t.path.image)] ++
  (if showAssurance then [("assurance",toJson (t.path.image.recent.map NU8Acceptance.describeAssurance))] else []))

private def policy (j : Json) : Except String Limits := do
  let a ← j.getObjVal? "anchor"
  let anchor ← if a == .null then pure Anchor.missing else if a == .str "research" then pure Anchor.research
    else do
      unless (← a.getObj?).size == 2 do throw "invalid anchor"
      pure (Anchor.settled (← a.getObjValAs? Nat "height") (← a.getObjValAs? String "block"))
  unless (← j.getObj?).size == 3 do throw "invalid limits"
  return ⟨anchor,← j.getObjValAs? Nat "retainedFrom",← j.getObjValAs? (Option Nat) "maxUndo"⟩

private def input (j : Json) : Except String Branch.Input := do
  unless (← j.getObj?).size == 2 do throw "invalid block fields"
  let bytes ← LegacyIdentity.decodeHex (← j.getObjVal? "sourceHex")
  let time ← j.getObjValAs? Nat "receivedAt"
  unless bytes.size ≤ 2100000 && time < 2^64 do throw "source representation"
  return ⟨bytes,time⟩

private def candidate (j : Json) : Except String Branch.Candidate := do
  if (← j.getObj?).contains "request" then BranchProbe.candidate j else return ⟨← input j,[]⟩

private def readOwner (j : Json) : Except String Owner := do
  let [s,g,r] ← (fromJson? j : Except String (List Nat)) | throw "expected [session,generation,revision]"
  return ⟨s,g,r⟩

private def writeOwner (k : Owner) := toJson [k.session,k.generation,k.revision]

private def describeTicket (t : Ticket) : Json := .mkObj [
  ("owner",writeOwner t.owner),("rank",toJson t.rank),("cut",toJson t.height),
  ("length",toJson t.common),("modern",toJson (!t.phases.2))]

private def report (r : NU8Prefix.Replay) (s : Session) (status : Status) (rank : Option Nat)
    (progress : Nat) (full : Bool) (attempts : Array Json) (extra : Json := .null)
    (detailMonetary : Option Json := none) : IO Unit := do
  let active := s.book.current.active
  let observed ← if full then NU8Prefix.observe r active.image.phase.view else pure Json.null
  let root := r.controller.active
  let checked := if full then Json.arr (s.book.tips.toArray.map (describe root s.book s.batch.isSome)) else .null
  let monetary := if full then NU8MonetaryReadback.image root active.image else .null
  let issued := if full then toJson (active.frames.reverse.map fun f =>
    [f.request.rank,f.session,f.generation,f.request.block.source.receivedAt]) else .null
  let assurance ← NU8Acceptance.assuranceFields s.batch active.image.recent
  let result := Json.mkObj ([("status",.str (label status)),("rank",toJson rank),
    ("owner",writeOwner (owner s.book)),("notices",toJson s.book.journal.notices.length),
    ("height",toJson active.image.height),("phase",.str (phase active.image)),
    ("tip",.str (tip active.image)),("work",.str (toString active.image.work)),
    ("progress",toJson progress),("checked",checked),("issued",issued),("state",observed),("monetary",monetary),
    ("ticket",toJson (s.saved.map describeTicket)),("attempts",.arr attempts),("detail",extra)] ++ assurance ++
    (detailMonetary.toList.map ("detailMonetary", ·)))
  let out ← IO.getStdout
  out.putStrLn result.compress
  out.flush

/-- The historical job tag is not an owner. Re-prepare and authorize from
scratch, checking every retained observation against the new contextual jobs. -/
private def validators (old : BranchProbe.Providers) (modern : NU8Acceptance.Providers)
    (traces : IO.Ref (Array Json)) (exchange : NU8Acceptance.ExchangeMap) (tree : TreeControl)
    (memo : Option (IO.Ref Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla.Memo))
    (budget : Nat) (check : (p : NU8Acceptance.Providers) → Nat → IO.Ref (Array Json) →
      NU8Acceptance.ExchangeMap → Zcash.Experimental.NU8.Acceptance.Retained.Checker IO := NU8Acceptance.attempt)
    (actions : Option BranchProbe.ActionPolicy := none) :
    Validators IO :=
  { historical := fun session c x =>
      withTree old.sapling tree c.generation traces fun sapling => do
      let action ← if memo.isSome then some <$> IO.mkRef #[] else pure none
      let saplingTrace ← if modern.localPedersen then some <$> IO.mkRef #[] else pure none
      let actionBackend := (memo.map fun ref => NU8ProtocolSinsemilla.historical ref action).getD id
      let use := if modern.localPedersen then NU8ProtocolPedersen.historical saplingTrace ∘ actionBackend
        else actionBackend
      let outcome ← BranchProbe.attemptWith {old with sapling, localSapling := modern.localSapling}
        budget use (localSprout := false) (actions := actions) c x
      let code := match outcome with | .ok _ => "ok" | .error e => BranchProbe.code e
      let exchange ← if let some action := action then
        pure [("actionMode", .str "local-sinsemilla"), ("action", .arr (← action.get))] else pure []
      let exchange ← if let some trace := saplingTrace then
        pure ([("saplingTreeMode", .str "local-pedersen"), ("sapling", .arr (← trace.get))] ++ exchange)
        else pure exchange
      let saplingFields := if modern.localSapling.isSome then
        ("saplingProofMode",.str "local-sapling") :: exchange else exchange
      let authorizationFields := match actions with
        | none => saplingFields
        | some policy => ("ironwoodProofMode",.str policy.mode.name) :: saplingFields
      let exchange := if old.script.enabled then ("scriptMode",.str old.script.name) :: authorizationFields
        else authorizationFields
      traces.modify (·.push (.mkObj ([("session",toJson session),("generation",toJson c.generation),
        ("parent",.str c.active.state.tip.displayHex),("height",toJson (c.active.state.height + 1)),
        ("receivedAt",toJson x.source.receivedAt),("profile",.str c.active.state.profile.profileSha256),
        ("raw",.str (LegacyIdentity.encodeHex (Zcash.Experimental.NU8.Acceptance.Digest.sha x.source.raw).val)),
        ("status",.str code)] ++ exchange)))
      return outcome
    modern := fun session q => do
      if q.input.job ≥ budget then return .error (.operational "attempt budget")
      withTree modern.sapling tree q.input.job traces fun sapling =>
        check {modern with sapling} session traces exchange q }

/-- The same immutable Action choice applies to every rechecked historical
and modern occurrence, including the rewritten suffix of a publication. -/
def authorizedValidators (old : BranchProbe.Providers) (modern : NU8Acceptance.Providers)
    (action : Option NU8Acceptance.ActionCheck) (traces : IO.Ref (Array Json))
    (exchange : NU8Acceptance.ExchangeMap) (tree : TreeControl)
    (memo : Option (IO.Ref Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla.Memo))
    (budget : Nat) : Validators IO :=
  validators old modern traces exchange tree memo budget
    (fun p session traces exchange => NU8Acceptance.attemptAuthorized p action session traces exchange)
    (action.map NU8Acceptance.historicalAction)

private def operate (r : NU8Prefix.Replay) (session : Session) (line : String)
    (old : BranchProbe.Providers) (modern : NU8Acceptance.Providers)
    (exchange : NU8Acceptance.ExchangeMap) (tree : TreeControl)
    (memo : Option (IO.Ref Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla.Memo))
    (action : Option NU8Acceptance.ActionCheck := none) : IO Session := do
  let s := session.book
  let traces ← IO.mkRef #[]
  let immediate := fun (e : Status) => do
    report r session e none 0 false #[]
    pure session
  let .ok j := Json.parse line | return ← immediate .blocked
  unless j.compress == line do return ← immediate .blocked
  let .ok obj := j.getObj? | return ← immediate .blocked
  let .ok key := j.getObjVal? "owner" >>= readOwner | return ← immediate .blocked
  let .ok op := j.getObjValAs? String "op" | return ← immediate .blocked
  let .ok full := j.getObjValAs? Bool "observe" | return ← immediate .blocked
  let replyWith := fun (next : Session) (status : Status) (rank : Option Nat) (progress : Nat)
      (extra : Json) (monetary : Option Json) => do
    report r next status rank progress full (← traces.get) extra monetary
    pure next
  let reply := fun next status rank progress extra => replyWith next status rank progress extra none
  let refuse := fun st => reply session st none 0 .null
  unless key = owner s do return ← refuse .stale
  if op == "batchMode" && obj.size == 4 then
    let some h := session.batch | return ← refuse .blocked
    let .ok mode := NU8Acceptance.batchMode j | return ← refuse .blocked
    NU8BatchOwner.setMode h mode
    return ← reply {session with book := attempted s, saved := none} .checked none 0 .null
  if op == "announce" && obj.size == 4 && (j.getObjValAs? Nat "advertised").isOk then
    return ← refuse .announced
  if op == "policy" && obj.size == 4 then
    let .ok l := j.getObjVal? "limits" >>= policy | return ← refuse .blocked
    return ← reply {session with book := configure s l} .checked none 0 .null
  if op == "receive" && obj.size == 5 then
    let .ok parent := j.getObjValAs? Nat "parent" | return ← refuse .blocked
    let .ok source := j.getObjVal? "notice" >>= input | return ← refuse .blocked
    match receive s ⟨parent,source⟩ with
    | .error e => return ← refuse e
    | .ok (next,rank) =>
      let st := if next.journal.revision == s.journal.revision then Status.duplicate else .pending
      return ← reply {session with book := next} st (some rank) 0 .null
  if op == "capacity" && obj.size == 4 then
    let .ok edges := j.getObjValAs? Nat "edges" | return ← refuse .blocked
    return ← reply {session with capacity := edges} .checked none 0 (toJson edges)
  if op == "plan" && obj.size == 3 then
    match plan s with
    | .error e => return ← reply {session with saved := none} e none 0 .null
    | .ok t => return ← reply {session with saved := some t} .checked (some t.rank) 0 (cost t session.capacity)
  if op == "audit" && obj.size == 4 then
    let .ok k := j.getObjValAs? Nat "checkpoint" | return ← refuse .blocked
    let (book,a) := audit s k
    let detail := Json.mkObj [("historicalHeight",toJson book.current.active.image.past.state.height),
      ("checkpoint",toJson k),("backed",toJson a.backed),("lossTotal",toJson a.lossTotal),
      ("stored",toJson a.stored),("logical",toJson a.logical),("issued",toJson a.issued)]
    return ← reply {session with book} .checked none 0 detail
  if op == "inspect" && obj.size == 4 then
    let .ok rank := j.getObjValAs? Nat "rank" | return ← refuse .blocked
    let some t := findTip s rank | return ← refuse .unknownParent
    let observed ← NU8Prefix.observe r t.path.image.phase.view
    return ← replyWith session .checked (some rank) 0 observed
      (some (NU8MonetaryReadback.image r.controller.active t.path.image))
  if op == "detach" && obj.size == 4 then
    let .ok rank := j.getObjValAs? Nat "rank" | return ← refuse .blocked
    match detach s rank with
    | .error e => return ← refuse e
    | .ok next => return ← reply {session with book := next} .checked (some rank) 0 .null
  let .ok budget := j.getObjValAs? Nat "budget" | return ← refuse .blocked
  let v := authorizedValidators old modern action traces exchange tree memo (s.current.generation + budget)
  if op == "check" && obj.size == 6 then
    let .ok rank := j.getObjValAs? Nat "rank" | return ← refuse .blocked
    let .ok x := j.getObjVal? "block" >>= candidate | return ← refuse .blocked
    let (next,result) ← completeM v s key ⟨rank,x⟩
    return ← reply {session with book := next} result (some rank) 0 .null
  if op == "publish" && obj.size == 5 then
    let some saved := session.saved | return ← refuse .stale
    let .ok claimed := j.getObjVal? "ticket" >>= readOwner | return ← refuse .blocked
    unless claimed = saved.owner do return ← refuse .stale
    -- A stale plan never authorizes preflight. The capacity gate does not
    -- enter a checker or consume the ticket. publishM still rechecks all fields.
    if saved.owner = owner s ∧ saved.withinCapacity session.capacity = false then
      return ← reply session .blocked (some saved.rank) 0 (cost saved session.capacity)
    let result ← publishM v s saved
    return ← reply {session with book := result.book, saved := none}
      result.status (some saved.rank) result.progress .null
  refuse .blocked

/-- Both production and the separate damaged-exchange control start with
an actual replay, never a caller-provided inventory, score, or tip. -/
def runWith (args : List String) (exchange : NU8Acceptance.ExchangeMap)
    (tree : TreeControl := fun _ => none)
    (localCheck : Option NU8Acceptance.LocalCheck := none)
    (actionCheck : Option NU8Acceptance.ActionCheck := none) : IO Unit := do
  let (script,args) ← IO.ofExcept (NU8ScriptBackend.options args)
  let (workers,args) ← IO.ofExcept (NU8ParallelPool.options args)
  let maxFrame := 32 * 1024 * 1024
  let (limit,args) := match args with
    | "--frame-bytes" :: n :: rest => (n.toNat?.getD 0,rest)
    | _ => (maxFrame,args)
  unless 1 ≤ limit && limit ≤ maxFrame do throw (IO.userError "invalid frame byte limit")
  let (spendBatch,args) ← IO.ofExcept (NU8BatchOwner.options args)
  let (localSinsemilla,args) := NU8Acceptance.sinsemillaOption args
  let (authorization,args) ← IO.ofExcept (NU8Acceptance.authorizationOptions args localCheck actionCheck)
  let (localPedersen,args) := NU8Acceptance.pedersenOption args
  let (headerMode,args) := NU8Acceptance.equihashOption args
  let (recoveryMode,args) := NU8Recovery.options args
  let (localBonsai,args) := match args with | "--local-bonsai" :: rest => (true,rest) | _ => (false,args)
  let (legacy,args) := match args with | "--legacy-h600" :: rest => (true,rest) | _ => (false,args)
  let [profile,initPath,advance,sha,blake,native,pq,binarySha,lockSha,shielded,root] := args
    | throw (IO.userError "expected profile initialize advances sha blake historical-native bonsai binary-sha lock-sha shielded-native root-height")
  let some height := root.toNat? | throw (IO.userError "expected historical observation height")
  let localSapling ← authorization.saplingKeys
  let monitor : NoteTree.Supervision := {broken := ← IO.mkRef false}
  let replay ← NU8Prefix.replayTo ⟨profile,initPath,advance,sha,blake,native⟩
    legacy (some height) (some monitor) localSinsemilla localPedersen script localSapling
    (authorization.action.map NU8Acceptance.historicalAction)
  let session := (← IO.getRandomBytes 8).toUInt64LE!.toNat
  let batch ← spendBatch.mapM (NU8BatchOwner.create session)
  let mut state : Session := {book := start replay.controller session ⟨.missing,0,none⟩, batch}
  let old : BranchProbe.Providers := ⟨sha,blake,← History.Backend.create blake,
    (← NoteTree.Backend.create native).supervise monitor, (← NoteTree.Backend.createSapling native).supervise monitor,
    true,← IO.mkRef replay.controller.generation,script,none,{},none,localSapling⟩
  let p : NU8Acceptance.Providers := ⟨← NU8PolicyProviders.setup native pq binarySha lockSha "crates/bonsai-native/Cargo.lock" true localBonsai script,
    (← NoteTree.Backend.createSapling native).supervise monitor, (← NoteTree.Backend.create native).supervise monitor,shielded,
    #["python3","-I","-S","-B","tools/nu8_header_provider.py"],← IO.mkRef 60000,
    ← IO.mkRef NU8MixedShieldedWire.productionLimits,← IO.mkRef NU8OldScript.maxTranscriptBytes,
    workers,authorization.redpallas,localSinsemilla,authorization.sapling == .compareSignatures,
    localPedersen,headerMode,recoveryMode,batch,localSapling⟩
  let memo ← if localSinsemilla then some <$> IO.mkRef .empty else pure none
  try
    report replay state .checked (some 0) 0 true #[]
    -- The wire limit includes LF. Frames strips that byte and discards an
    -- oversized tail without retaining it before returning the next body.
    let reader ← Frames.Reader.ofStream (← IO.getStdin) (limit - 1)
    repeat
      match ← reader.readFrame with
      | .ok none => break
      | .error _ => report replay state .blocked none 0 false #[]
      | .ok (some body) => state ← operate replay state body old p exchange tree memo authorization.action
  finally
    try NU8Acceptance.close p finally
      try old.history.stop finally
        try old.note.stop finally old.sapling.stop

def run (args : List String) (localCheck : Option NU8Acceptance.LocalCheck := none)
    (actionCheck : Option NU8Acceptance.ActionCheck := none) : IO Unit :=
  runWith args id (localCheck := localCheck) (actionCheck := actionCheck)

end Zcash.Runtime.NU8Selection
