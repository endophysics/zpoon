module

import Zcash.Experimental.NU8.Acceptance.Digest
meta import Zcash.Experimental.NU8.Acceptance.Digest
import Zcash.Experimental.NU8.Parallel.SpendBatch.OwnedAction
meta import Zcash.Experimental.NU8.Parallel.SpendBatch.OwnedAction
import Zcash.Runtime.Historical.Protocol
meta import Zcash.Runtime.Historical.Protocol
import Zcash.Runtime.NU8BatchWire
meta import Zcash.Runtime.NU8BatchWire
import Zcash.Runtime.NU8OldScript
meta import Zcash.Runtime.NU8OldScript

/-! A nonpublishing control at the typed owner/collector boundary. The unchanged
H601 group also passes the actual native residual exchange. Only the controlled
group changes expected payloads, and only its terminal roster is mutated. -/
namespace Tests.NU8RepeatedSites

open Lean Zcash.Types Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch
open Zcash.Runtime
open Zcash.Runtime.LegacyIdentity (decodeHex encodeHex)

private def require (condition : Bool) (detail : String) : IO Unit :=
  unless condition do throw (IO.userError detail)

private def field [FromJson α] (j : Json) (name : String) : IO α :=
  IO.ofExcept ((j.getObjValAs? α name).mapError fun e => s!"{name}: {e}")

private def hex (j : Json) (name : String) : IO ByteArray :=
  IO.ofExcept (j.getObjVal? name >>= decodeHex)

private def hash (j : Json) (name : String) : IO Hash32 := do
  let some h := Hash32.ofDisplayHex (← field j name) | throw (IO.userError s!"invalid {name}")
  return h

private def lineAt (path : System.FilePath) (n : Nat) : IO Json :=
  IO.FS.withFile path .read fun file => do
    for _ in [:n-1] do discard file.getLine
    IO.ofExcept (Json.parse (← file.getLine))

private def unwrap (stage : String) : Except Failure α → IO α
  | .ok value => pure value
  | .error failure => throw (IO.userError s!"{stage}: {reprStr failure}")

private def coin (j : Json) : IO (OutPoint × Coins.Coin) := do
  let payload ← field (α := Json) j "payload"
  let index ← field (α := Nat) j "index"
  let creator ← field (α := Option Nat) j "creator"
  require ((← field payload "kind") == "legacy" && index < UInt32.size && creator.isNone)
    "unexpected H600 retained coin"
  let point := ⟨← hash j "hash", index.toUInt32⟩
  return (point, ⟨point, .legacy ⟨← field payload "value", ← hex payload "scriptPubKey"⟩,
    ← field j "created", ← field j "coinbase", ← field j "version", creator⟩)

private def tree (j : Json) (name : String) : IO Zcash.Validation.Historical.TreeState :=
  return ⟨← hash j (name ++ "Root"), ← hex j (name ++ "Frontier"), ← field j (name ++ "LeafCount")⟩

private def pool (j : Json) (name : String) : IO Zcash.Validation.Historical.NotePoolState :=
  return ⟨true, ← tree j name, ∅, ∅, ← field j (name ++ "ValueBalance")⟩

/-- Supply the recorded H600 economics, coin inventory and history root to
nonpublishing preparation. This is not a loader for a complete consensus
state: header windows, anchor/nullifier maps and ancestry are out of scope. -/
private def parent (reply : Json) : IO State := do
  require ((← field reply "status") == "ok" && (← field reply "height") == (600 : Nat))
    "expected serial H600 observation"
  let observed ← field (α := Json) reply "observed"
  let historical ← field (α := Json) observed "historical"
  let profile ← field (α := Json) historical "profile"
  let consensus ← IO.ofExcept (profile.getObjVal? "consensus" >>= Historical.Protocol.decodeConsensus)
  let frames ← field (α := Array Json) historical "snapshot"
  let some begin := frames[0]? | throw (IO.userError "missing serial snapshot")
  let state ← field (α := Json) begin "state"
  let mmr ← field (α := Json) state "history"
  let peakFrames := frames.filter fun j => (j.getObjValAs? String "component").toOption == some "historyPeaks"
  let peakRows ← peakFrames.toList.flatMapM (field (α := List Json) · "entries")
  let peaks ← peakRows.toArray.mapM fun j =>
    return (⟨← field j "index", ← hex j "entry"⟩ : Zcash.Commitments.Historical.HistoryPeak)
  let history : Zcash.Commitments.Historical.History :=
    ⟨← field mmr "branchId", ← field mmr "leafCount", ← field mmr "nodeCount", ← hash mmr "root", peaks⟩
  let some work := (← field (α := String) state "chainWork").toNat?
    | throw (IO.userError "missing retained work")
  return {
    profile := ⟨← field profile "profileId", ← field profile "profileSha256", consensus,
      ← field profile "zebraCompatible"⟩
    height := ← field state "height", tip := ← hash state "tip", chainWork := work, headers := #[]
    entries := ← (← field (α := List Json) observed "entries").mapM coin
    sprout := ⟨← tree state "sprout", ∅, ∅, ← field state "sproutValueBalance"⟩
    sapling := ← pool state "sapling", orchard := ← pool state "orchard", ironwood := ← pool state "ironwood"
    history := some history, transparentValueBalance := ← field state "transparentValueBalance"
    deferredValueBalance := ← field state "deferredValueBalance", fdldf := ← field observed "fdldf"
    nsmValueBalance := ← field historical "nsmRaw", «prefix» := ∅ }

private def width : Width := ⟨2, by decide, by decide⟩
private def quota : Quota := ⟨0, by decide⟩

private def owner (p : Parallel.Plan) (allocation : ByteArray) : IO NU8BatchOwner.Handle :=
  NU8BatchOwner.createForTest p.owner.session ⟨1, width, quota, .conditional⟩ fun n => do
    require (n == 32 && allocation.size == n) "expected both Action coefficients in one reservation"
    return allocation

private def collectEntry (g : Parallel.SpendBatch.Group p) (e : OwnedEntry) :
    Option (OwnedGroupRun g width ⟨e.request.invocation, e.request.requestBytes, e.request.lane⟩ [e]) :=
  let r := e.request
  collect g width .conditional quota ⟨r.invocation, r.requestBytes, r.lane⟩ [e]

private def checkedEntry (h : NU8BatchOwner.Handle) (g : Parallel.SpendBatch.Group p) (entries : List OwnedEntry)
    (allocation : ByteArray) : IO OwnedEntry := do
  let [e] := entries | throw (IO.userError "expected one collected certificate entry")
  let [(issued, row)] ← NU8BatchOwner.sessionTrace h | throw (IO.userError "expected one charged owner ticket")
  require (e.row == row && row.sequence == 0 && row.check issued &&
    e.request.opportunity.members == g.members && row.members == g.members &&
    row.members.map Member.index == [0, 1] && e.request.range == (0, 2) && row.prefix == some 2 &&
    row.allocation == .bytes allocation && row.aggregate == .reply ⟨.ok true, some 32⟩ &&
    row.individual == .notRun) "owner lost a site, debit or aggregate decision"
  let some collected := collectEntry g e | throw (IO.userError "collector refused the unchanged owner ticket")
  require (collected.verdict.toOption == some none && collected.observedIndividuals.isEmpty &&
    collected.certified.map (·.row) == [row]) "collector dropped the positive ticket or added individuals"
  return e

/-- The native provider sees only the unchanged original block projection.
Its newly executed proof/Binding response must match the captured worker pair. -/
private def originalControl (p : Parallel.Plan) (shielded : String) (wire : Json)
    (allocation : ByteArray) : IO Unit := do
  let h ← owner p allocation
  let token ← NU8BatchOwner.begin h p
  let trace ← IO.mkRef []
  try
    let limits := NU8MixedShieldedWire.productionLimits
    let replies ← unwrap "original wire" (← NU8BatchWire.run h token limits shielded trace
      (fun _ _ _ => pure (.error (.provider "expected only the original Ironwood residual")))
      (fun _ _ _ => pure (.ok ()))) -- native-only, no extra local comparison selected
    let [Batch.Reply.aggregate g residual cert] := replies
      | throw (IO.userError "expected one original residual and owner certificate")
    let [first, second] := g.members | throw (IO.userError "expected two original Actions")
    require ((← trace.get) == [wire] && g.occurrence == 3 && first.call.args != second.call.args &&
      residual.accepted && (Batch.finish p replies).toOption.isSome)
      "original H601 bytes, response or collector result changed"
    discard (checkedEntry h g cert.entries allocation)
    IO.println (Json.mkObj [("case", "genuine-original-H601"), ("publication", "not-run"),
      ("transaction", toJson g.occurrence), ("nativeProof", toJson residual.proof.accepted),
      ("nativeBinding", toJson residual.binding.accepted), ("owner", ← NU8BatchOwner.report h)]).compress
  finally NU8BatchOwner.retire h token

private def identicalControl (p : Parallel.Plan) (allocation : ByteArray) : IO Unit := do
  let some g := select p 0 | throw (IO.userError "expected the original Ironwood group")
  let [first, second] := g.bundle.actions | throw (IO.userError "expected two original Action sites")
  let a := first.auth.site.record.signature
  let b := second.auth.site.record.signature
  let bytes := second.auth.site.owner.authCursor.bytes
  require (first.auth.site.role.index == some 0 && second.auth.site.role.index == some 1 &&
    a.length == 64 && b.length == 64 && a.stop ≤ b.start && b.stop ≤ bytes.size)
    "expected distinct original signature intervals"
  -- Inject only at the owner input: keep both source intervals and indices,
  -- but supply the first Action's SpendAuth payload at the second site too.
  -- The modified plan is never used for native Proof/Binding or publication.
  let bytes := bytes.extract 0 b.start ++ first.auth.signature ++ bytes.extract b.stop bytes.size
  let first := {first with auth.site.owner.envelope.cursor.bytes := bytes}
  let second := { second with
    effect.rk := first.effect.rk
    auth.message := first.auth.message
    auth.site.owner.envelope.cursor.bytes := bytes }
  let job := {g.modern with bundle := .protocol {g.bundle with actions := [first, second]}}
  let controlled := {p with mixed.rows := [.modern [job]]}
  let some g := select controlled 0 | throw (IO.userError "missing controlled group")
  let [m0, m1] := g.members | throw (IO.userError "the two expected sites were collapsed")
  require (m0.index == 0 && m1.index == 1 && m0.call.args == m1.call.args)
    "not an equal-key/message/signature control at distinct indices"
  let h ← owner controlled allocation
  let token ← NU8BatchOwner.begin h controlled
  try
    let .inr cert ← unwrap "equal-payload owner" (← NU8BatchOwner.run h token g)
      | throw (IO.userError "expected successful conditional owner collection")
    let e ← checkedEntry h g cert.entries allocation
    let trials := [("omission", [m0]), ("duplicate-index", [m0, {m1 with index := m0.index}]),
      ("swap", [m1, m0])]
    let refused ← trials.mapM fun (label, members) => do
      -- Freeze the original request, gate, allocation and verdict. Only the
      -- returned occurrence roster is attacked; no new opportunity is issued.
      let changed := {e with row.members := members}
      let sameArity := members.length == g.members.length
      if sameArity then
        require (changed.row.checkInput 2 (some e.request.opportunity.prior))
          s!"{label}: expected the unchanged arithmetic result on identical payloads"
      require ((collectEntry g changed).isNone && !changed.row.check e.request)
        s!"{label}: changed occurrence roster bound to the unchanged owner request"
      return Json.mkObj [("case", toJson label), ("returned", toJson (members.map Member.index)),
        ("association", "refused"), ("sameArityAllocationRechecked", toJson sameArity)]
    IO.println (Json.mkObj [("case", "controlled-equal-payload-distinct-Action-sites"),
      ("publication", "not-run"), ("signatureSpans", toJson [[a.start, a.stop], [b.start, b.stop]]),
      ("collector", "accepted-both"), ("owner", ← NU8BatchOwner.report h), ("mutations", toJson refused)]).compress
  finally NU8BatchOwner.retire h token

public def _root_.main (args : List String) : IO Unit := do
  let [packet, shielded] := args | throw (IO.userError "expected publication-packet and shielded-native")
  let dir : System.FilePath := packet
  let p ← parent (← lineAt (dir / "lanes" / "serial" / "replies.jsonl") 2)
  let capture ← lineAt (dir / "lanes" / "mixed" / "replies.jsonl") 6
  require ((← field capture "status") == "ok" && (← field capture "height") == (601 : Nat))
    "expected original conditional H601 capture"
  let [attempt] ← field (α := List Json) capture "attempts" | throw (IO.userError "missing H601 attempt")
  let [wire] ← field (α := List Json) attempt "shielded" | throw (IO.userError "missing H601 native exchange")
  let batch ← field (α := Json) capture "batch"
  let some row := (← field (α := List Json) batch "rows").getLast?
    | throw (IO.userError "missing original charged ticket")
  let generation ← field (α := Nat) attempt "generation"
  require ((← field row "generation") == generation && (← field row "aggregate") == true &&
    (← field row "members") == ([0, 1] : List Nat)) "foreign H601 allocation"
  let allocation ← hex row "allocation"
  let raw ← IO.FS.readBinFile (dir / "inputs" / "legacy" / "h601.raw")
  let q := scope p generation ⟨raw, ← field attempt "receivedAt"⟩
  let c ← unwrap "H601 original preparation" (Economics.staged (Digest.send Digest.sha) q)
  let mixed ← IO.ofExcept (MixedShielded.prepare c.prepared)
  let run ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "run.json")))
  let actors ← field (α := Json) run "actors"
  let native ← field (α := Json) actors "native"
  let pq ← field (α := Json) actors "pq"
  let lock := "crates/bonsai-native/Cargo.lock"
  let lockHash := encodeHex (Digest.sha (← IO.FS.readBinFile lock)).val
  let realization : Parallel.Realization :=
    ⟨← field native "file", ← field pq "file", lock, ⟨← field pq "sha256", lockHash⟩, .native, shielded, "native"⟩
  let k := NU8MixedShieldedWire.productionLimits
  let limits : Parallel.Limits := {
    workers := 1
    oldTranscriptBytes := NU8OldScript.maxTranscriptBytes
    shielded := ⟨k.requestBytes, k.outputBytes, k.stderrBytes, k.deadlineMs, k.itemBound⟩ }
  let plan := Parallel.Plan.ofPrepared (← field capture "session") realization limits c mixed
  originalControl plan shielded wire allocation
  identicalControl plan allocation

end Tests.NU8RepeatedSites
