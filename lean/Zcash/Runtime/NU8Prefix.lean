module

public import Zcash.Runtime.NU8ProtocolSinsemilla
import Zcash.Runtime.NU8ProtocolPedersen
public import Zcash.Experimental.NU8.Acceptance.Domain
public import Zcash.Experimental.NU8.Acceptance.Digest
public import Zcash.Experimental.NU8.Acceptance.RetainedCore
public import Zcash.Runtime.NU8Report
import all Zcash.Runtime.Historical.Protocol
public import Zcash.Validation.Historical.SaplingGroth16.Route
import Zcash.Runtime.FeesProfile

public section
namespace Zcash.Runtime.NU8Prefix

open Lean Zcash.Types Zcash.Runtime.Historical
open Zcash.Chain.Historical.Branch
open Zcash.Experimental.NU8
open Zcash.Validation.Historical

structure Inputs where
  profile : System.FilePath
  initPath : System.FilePath
  advance : System.FilePath
  sha : String
  blake : String
  native : String

structure Replay where
  initial : Zcash.Validation.Historical.State
  consensus : Json
  controller : Controller

/-- Bind original file bytes, not a JSON reserialization. Only typed
consensus fields affect deployment selection. -/
def decodeProfile (bytes : ByteArray) : Except String Zcash.Network.Historical.Profile := do
  let some text := String.fromUTF8? bytes | throw "profile encoding"
  let j ← Json.parse text
  let network ← j.getObjVal? "network"
  return ⟨← j.getObjValAs? String "profileId", Protocol.hexOfBytes (Acceptance.Digest.sha bytes).val,
    ← j.getObjVal? "consensus" >>= Protocol.decodeConsensus,
    ← network.getObjValAs? Bool "zebraCompatible"⟩

structure ReplaySetup where
  initial : State
  consensus : Json
  deployment : Zcash.Network.Historical.Profile
  last : Nat
  providers : BranchProbe.Providers

/-- Only the explicitly selected, byte-pinned original regression has an
external schedule. Never overlay a generic or already scheduled profile. -/
def prepareReplay (input : Inputs) (legacyH600 : Bool) (cut : Option Nat)
    (supervision : Option NoteTree.Supervision) (localPedersen : Bool)
    (script : ScriptLocal.Profile) (localSapling : Option SaplingGroth16.Keys)
    (sprout : JoinSplitPlan.Groth16Route) : IO ReplaySetup := do
  let bytes ← IO.FS.readBinFile input.profile
  let profile ← IO.ofExcept (decodeProfile bytes)
  let line ← IO.FS.readFile input.initPath
  let init ← IO.ofExcept (Json.parse line)
  let original ← IO.ofExcept (init.getObjVal? "consensus")
  let supplied ← IO.ofExcept (Protocol.decodeConsensus original)
  unless decide (supplied = profile.consensus) &&
      (init.getObjValAs? String "profileId").toOption == some profile.profileId &&
      (init.getObjValAs? String "profileSha256").toOption == some profile.profileSha256 &&
      (init.getObjValAs? Bool "zebraCompatible").toOption == some profile.zebraCompatible do
    throw (IO.userError "foreign genesis deployment")
  let consensus ← if legacyH600 then do
      unless profile.profileSha256 == FeesProfile.baseSha256 && supplied.activations.nu8.isNone do
        throw (IO.userError "legacy overlay requires the original unscheduled fixture")
      let activations ← IO.ofExcept (original.getObjVal? "activations")
      pure (original.setObjVal! "activations" (activations.setObjVal! "nu8" (toJson (600 : Nat))))
    else pure original
  let co ← IO.ofExcept (Protocol.decodeConsensus consensus)
  let deployment := { profile with consensus := co }
  let some activation := co.activations.nu8 | throw (IO.userError "unsupported: unscheduled")
  match Acceptance.Deployment.select deployment activation with
  | .ok (.modern _) => pure ()
  | .error (.unsupported reason) => throw (IO.userError ("unsupported: " ++ reason))
  | _ => throw (IO.userError "invalid deployment")
  if localPedersen && !Zcash.Validation.Historical.ConcretePedersen.checkProfile deployment then
    throw (IO.userError "Sapling profile")
  let last := cut.getD (activation - 1)
  unless last < activation do throw (IO.userError "not a historical cut")
  let changed := init.setObjVal! "consensus" consensus
  let (.ready initial none, .single output) := Protocol.processLine .cold changed.compress
    | throw (IO.userError "invalid checked genesis")
  unless (output.getObjValAs? String "outcome").toOption == some "initialized" &&
      decide (initial.profile = deployment) do
    throw (IO.userError "genesis refused")
  let trees := fun (b : NoteTree.Backend) => (supervision.map b.supervise).getD b
  let p : BranchProbe.Providers := ⟨input.sha, input.blake, ← History.Backend.create input.blake,
    trees (← NoteTree.Backend.create input.native), trees (← NoteTree.Backend.createSapling input.native),
    true, ← IO.mkRef 0, script, none, {}, none, localSapling, sprout⟩
  return ⟨initial, consensus, deployment, last, p⟩

abbrev HistoricalUse := Backend BranchProbe.Transport → Backend BranchProbe.Transport

def historicalUse (localSinsemilla localPedersen : Bool) : IO HistoricalUse := do
  let action ← if localSinsemilla then pure (NU8ProtocolSinsemilla.historical (← IO.mkRef .empty)) else pure id
  return if localPedersen then NU8ProtocolPedersen.historical none ∘ action else action

/-- Decode one original line using the current controller's generation. -/
def decodeAdvance (h generation : Nat) (row : String) : Except String Candidate := do
  let frame ← Json.parse row
  unless (frame.getObj?).toOption.any (·.size == 4) &&
      (frame.getObjValAs? String "op").toOption == some "advance" &&
      (frame.getObjValAs? Bool "observe").isOk &&
      (frame.getObjValAs? Nat "generation").toOption == some generation do
    throw s!"invalid command at height {h}"
  let rows ← frame.getObjValAs? (List Json) "blocks"
  let [row] := rows | throw s!"invalid block count at height {h}"
  BranchProbe.candidate row

private def replayStep (file : IO.FS.Handle) (p : BranchProbe.Providers) (use : HistoricalUse)
    (actions : Option BranchProbe.ActionPolicy) (h : Nat) (c : Controller) : IO Controller := do
  let row ← file.getLine
  let block ← IO.ofExcept (decodeAdvance h c.generation row)
  let result ← switchM (BranchProbe.attemptWith p (c.generation + 1) use (actions := actions)) c [] [block]
  if let some failure := result.failure then
    throw (IO.userError s!"historical replay refused height {h}: {BranchProbe.code failure}")
  let next := result.published
  unless next.active.state.height == h do throw (IO.userError s!"wrong replay height {h}")
  return next

def replayFile (setup : ReplaySetup) (file : IO.FS.Handle) (use : HistoricalUse)
    (actions : Option BranchProbe.ActionPolicy) : IO Replay := do
  let mut c : Controller := ⟨⟨setup.initial, []⟩, 0⟩
  for h in [1:setup.last + 1] do
    c ← replayStep file setup.providers use actions h c
  unless (← file.getLine).isEmpty do throw (IO.userError "extra replay commands")
  unless c.active.state.height == setup.last && decide (c.active.state.profile = setup.deployment) do
    throw (IO.userError "wrong historical cut")
  return ⟨setup.initial, setup.consensus, c⟩

def stopReplay (p : BranchProbe.Providers) (supervision : Option NoteTree.Supervision) : IO Unit := do
  try p.note.stop finally
    try p.sapling.stop finally p.history.stop
  if let some s := supervision then s.confirm

def replayTo (input : Inputs) (legacyH600 : Bool) (cut : Option Nat)
    (supervision : Option NoteTree.Supervision := none) (localSinsemilla := false)
    (localPedersen := false) (script : ScriptLocal.Profile := {})
    (localSapling : Option SaplingGroth16.Keys := none)
    (actions : Option BranchProbe.ActionPolicy := none)
    (sprout : JoinSplitPlan.Groth16Route := .native) : IO Replay := do
  let setup ← prepareReplay input legacyH600 cut supervision localPedersen script localSapling sprout
  try
    let file ← IO.FS.Handle.mk input.advance .read
    let use ← historicalUse localSinsemilla localPedersen
    replayFile setup file use actions
  finally stopReplay setup.providers supervision

/-- The modern-only worker cannot opt into a partial prefix. -/
def replay (input : Inputs) (legacyH600 := false) (localSinsemilla := false) (localPedersen := false)
    (script : ScriptLocal.Profile := {}) (localSapling : Option SaplingGroth16.Keys := none)
    (actions : Option BranchProbe.ActionPolicy := none)
    (sprout : JoinSplitPlan.Groth16Route := .native) : IO Replay :=
  replayTo input legacyH600 none (localSinsemilla := localSinsemilla) (localPedersen := localPedersen)
    (script := script) (localSapling := localSapling) (actions := actions) (sprout := sprout)

open NU8Report (Document array object value json hex)

private def typedEntry (entry : OutPoint × Coins.Coin) : Document :=
  let (point, coin) := entry
  let payload := match coin.payload with
    | .legacy o => object [("kind", value "legacy"), ("value", value o.value),
        ("scriptPubKey", hex o.scriptPubKey)]
    | .pq o => object [("kind", value "pq"), ("value", value o.value),
        ("format", value o.format.toNat), ("scheme", value o.scheme.toNat),
        ("commitment", value o.commitment.displayHex)]
  object [("hash", value point.hash.displayHex), ("index", value point.index.toNat),
    ("payload", payload), ("created", value coin.created), ("coinbase", value coin.coinbase),
    ("version", value coin.version), ("creator", value coin.creator)]

private def legacyEntry (u : Utxo) : Document :=
  object [("hash",value u.point.hash.displayHex),("index",value u.point.index.toNat),
    ("value",value u.output.value),("scriptPubKey",hex u.output.scriptPubKey),
    ("originHeight",value u.originHeight),("coinbase",value u.coinbase),("originVersion",value u.originVersion)]

private def prefixEntry (e : PrefixEntry) : Document :=
  object [("height",value e.height),("blockHash",value e.blockHash.displayHex),
    ("rawSha256",value e.rawSha256.displayHex)]

private def pair (k v : Document) : Document := array fun emit => do emit k; emit v

private def inventory (m : HashSet) : Document := array fun emit => do
  for (k,v) in m do emit (pair (value k.displayHex) (value v.displayHex))

private def page (component : Protocol.SnapshotComponent) (ordinal : Nat) (entries : Document) : Document :=
  object [("schemaVersion",value Protocol.workerSchemaVersion),("outcome",value "snapshot_page"),
    ("component",value (Protocol.componentName component)),("ordinal",value ordinal),("entries",entries)]

private def pageCount (n : Nat) := (n + Protocol.snapshotPageEntries - 1) / Protocol.snapshotPageEntries

private def legacyPages (coins : ((OutPoint × Utxo) → IO Unit) → IO Unit)
    (emit : Document → IO Unit) : IO Unit := do
  let r ← IO.mkRef ((0, #[]) : Nat × Array Utxo)
  coins fun (_,u) => do
    let (ordinal, items) ← r.get
    let items := items.push u
    if items.size == Protocol.snapshotPageEntries then
      emit (page .utxos ordinal (array fun entry => do for item in items do entry (legacyEntry item)))
      r.set (ordinal + 1, #[])
    else r.set (ordinal, items)
  let (ordinal, items) ← r.get
  unless items.isEmpty do
    emit (page .utxos ordinal (array fun entry => do for item in items do entry (legacyEntry item)))

/-- The legacy snapshot keeps its original components, page ordinals and
entry order. Only the UTXO cursor uses a different representation: consume
the already ordered authoritative entries, not a reconstructed UTXO tree. -/
private def snapshot (s : State) (coinCount : Nat)
    (coins : ((OutPoint × Utxo) → IO Unit) → IO Unit) : Document := array fun emit => do
  emit (object [("schemaVersion",value Protocol.workerSchemaVersion),("outcome",value "snapshot_begin"),
    ("state",json (Protocol.snapshotMeta s)),("storedNsmValueBalance",value s.nsmValueBalance)])
  let components : List Protocol.SnapshotComponent := [.headers,.utxos,.sproutAnchors,.sproutNullifiers,
    .saplingAnchors,.saplingNullifiers,.historyPeaks,.prefix,.orchardAnchors,.orchardNullifiers,
    .ironwoodAnchors,.ironwoodNullifiers]
  for component in components do
    if component == .utxos then
      legacyPages coins emit
    else
      for ordinal in [:pageCount (Protocol.componentCount s component)] do
        let rows := Protocol.componentEntries s component (ordinal * Protocol.snapshotPageEntries)
        emit (page component ordinal (json (.arr rows)))
  let ending := Protocol.snapshotEnd s
  let counts := (ending.getObjVal? "counts").toOption.getD .null
  emit (json (ending.setObjVal! "counts" (counts.setObjVal! "utxos" (toJson coinCount))))

private def modern (s : State) : Document :=
  let pool (p : NotePoolState) := object [("active",value p.active),("root",value p.current.root.displayHex),
    ("frontier",hex p.current.frontier),("leafCount",value p.current.leafCount),("valueBalance",value p.valueBalance)]
  let maps : List (Protocol.SnapshotComponent × HashSet) := [(.orchardAnchors,s.orchard.anchors),
    (.orchardNullifiers,s.orchard.nullifiers),(.ironwoodAnchors,s.ironwood.anchors),
    (.ironwoodNullifiers,s.ironwood.nullifiers)]
  object [("schemaVersion",value Protocol.workerSchemaVersion),("height",value s.height),
    ("tip",value s.tip.displayHex),("profileSha256",value s.profile.profileSha256),
    ("pools",object [("orchard",pool s.orchard),("ironwood",pool s.ironwood)]),
    ("counts",object (maps.map fun (c,m) => (Protocol.componentName c, value m.size))),
    ("pages",array fun emit => do
      for (c,m) in maps do
        for ordinal in [:pageCount m.size] do
          let rows := Protocol.indexedPage (ordinal * Protocol.snapshotPageEntries) m.size fun index =>
            m.entryAtIdx? index |>.map Protocol.hashEntryJson
          emit (page c ordinal (json (.arr rows))))]

private def historical (r : Replay) (s : State) (coinCount : Nat)
    (coins : ((OutPoint × Utxo) → IO Unit) → IO Unit) : Document := fun write => do
  unless decide (s.profile = r.initial.profile) do throw (IO.userError "deployment changed")
  object [("snapshot",snapshot s coinCount coins),("modern",modern s),
    ("profile",object [("profileId",value s.profile.profileId),("profileSha256",value s.profile.profileSha256),
      ("zebraCompatible",value s.profile.zebraCompatible),("consensus",json r.consensus)]),
    ("headerWork",array fun emit => do for header in s.headers do emit (value header.work)),
    ("nsmRaw",value s.nsmValueBalance),("saplingActive",value s.sapling.active),
    ("maps",object [
      ("utxos",array fun emit => coins fun (k,u) =>
        emit (pair (pair (value k.hash.displayHex) (value k.index.toNat)) (legacyEntry u))),
      ("prefix",array fun emit => do
        for (height,e) in s.prefix do emit (pair (value height) (prefixEntry e))),
      ("sproutAnchors",array fun emit => do
        for (k,tree) in s.sprout.anchors do
          emit (pair (value k.displayHex) (object [("root",value tree.root.displayHex),
            ("frontier",hex tree.frontier),("leafCount",value tree.leafCount)]))),
      ("sproutNullifiers",inventory s.sprout.nullifiers),("saplingAnchors",inventory s.sapling.anchors),
      ("saplingNullifiers",inventory s.sapling.nullifiers),("orchardAnchors",inventory s.orchard.anchors),
      ("orchardNullifiers",inventory s.orchard.nullifiers),("ironwoodAnchors",inventory s.ironwood.anchors),
      ("ironwoodNullifiers",inventory s.ironwood.nullifiers)])] write

private def withEntries (r : Replay) (s : State) (coinCount : Nat)
    (coins : ((OutPoint × Utxo) → IO Unit) → IO Unit)
    (entries : Document) (fdldf : Int) : Document :=
  object [("historical",historical r s coinCount coins),("entries",entries),("fdldf",value fdldf),
    ("decision",value "decision:nu8-conformance-2026-12-21"),
    ("nu8Activation",value s.profile.consensus.activations.nu8),("stop",value s.profile.consensus.nu8Stop)]

/-- Complete observation of one retained phase. No full map conversion and
no encoded copy of a spent script are needed to observe either phase. -/
def observe (r : Replay) : Acceptance.RetainedCore.Phase → Document
  | .historical s =>
    withEntries r s s.utxos.size (fun emit => do for entry in s.utxos do emit entry)
      (array fun emit => do for (k,u) in s.utxos do emit (typedEntry (k,Coins.embedLegacy u))) 0
  | .modern s =>
    let historicalView : State := {
      profile := s.profile, height := s.height, tip := s.tip, chainWork := s.chainWork,
      headers := s.headers, utxos := {}, sprout := s.sprout,
      sapling := s.sapling, orchard := s.orchard, ironwood := s.ironwood, history := s.history,
      transparentValueBalance := s.transparentValueBalance, deferredValueBalance := s.deferredValueBalance,
      nsmValueBalance := s.nsmValueBalance, «prefix» := s.prefix }
    let count := s.entries.foldl (fun n (_,c) => match c.payload with
      | .legacy _ => n + 1 | .pq _ => n) 0
    withEntries r historicalView count (fun emit => do
      for (k,c) in s.entries do
        if let .legacy o := c.payload then
          emit (k,⟨c.point,⟨o.value,o.scriptPubKey⟩,c.created,c.coinbase,c.version⟩))
      (array fun emit => do for entry in s.entries do emit (typedEntry entry)) s.fdldf

end Zcash.Runtime.NU8Prefix
