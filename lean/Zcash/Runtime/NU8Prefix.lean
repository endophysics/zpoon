module

public import Zcash.Runtime.NU8ProtocolSinsemilla
import Zcash.Runtime.NU8ProtocolPedersen
public import Zcash.Experimental.NU8.Acceptance.Domain
public import Zcash.Experimental.NU8.Acceptance.Digest
public import Zcash.Experimental.NU8.Acceptance.RetainedCore
public import Zcash.Runtime.NU8Report
import all Zcash.Runtime.Historical.Protocol
import Zcash.Runtime.Historical.BranchReport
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
    (sprout : JoinSplitPlan.Groth16Route)
    (signatures : Option JoinSplitPlan.LocalSignatureMode := none) : IO ReplaySetup := do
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
    true, ← IO.mkRef 0, script, none, {}, signatures, localSapling, sprout⟩
  return ⟨initial, consensus, deployment, last, p⟩

abbrev HistoricalUse := Backend BranchProbe.Transport → Backend BranchProbe.Transport

def historicalUse (localSinsemilla localPedersen : Bool) : IO HistoricalUse := do
  let action ← if localSinsemilla then pure (NU8ProtocolSinsemilla.historical (← IO.mkRef .empty)) else pure id
  return if localPedersen then NU8ProtocolPedersen.historical none ∘ action else action

/-- Decode one original line using the current controller's generation. -/
def decodeAdvance (h generation : Nat) (row : String)
    (signatures : Option JoinSplitPlan.LocalSignatureMode := none) : Except String Candidate := do
  let frame ← Json.parse row
  unless (frame.getObj?).toOption.any (·.size == 4) &&
      (frame.getObjValAs? String "op").toOption == some "advance" &&
      (frame.getObjValAs? Bool "observe").isOk &&
      (frame.getObjValAs? Nat "generation").toOption == some generation do
    throw s!"invalid command at height {h}"
  let rows ← frame.getObjValAs? (List Json) "blocks"
  let [row] := rows | throw s!"invalid block count at height {h}"
  BranchProbe.candidateWith signatures row

private def replayStep (file : IO.FS.Handle) (p : BranchProbe.Providers) (use : HistoricalUse)
    (actions : Option BranchProbe.ActionPolicy) (h : Nat) (c : Controller) : IO Controller := do
  let row ← file.getLine
  let block ← IO.ofExcept (decodeAdvance h c.generation row p.joinSplitSignatures)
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
    (sprout : JoinSplitPlan.Groth16Route := .native)
    (signatures : Option JoinSplitPlan.LocalSignatureMode := none) : IO Replay := do
  let setup ← prepareReplay input legacyH600 cut supervision localPedersen script localSapling sprout signatures
  try
    let file ← IO.FS.Handle.mk input.advance .read
    let use ← historicalUse localSinsemilla localPedersen
    replayFile setup file use actions
  finally stopReplay setup.providers supervision

/-- The modern-only worker cannot opt into a partial prefix. -/
def replay (input : Inputs) (legacyH600 := false) (localSinsemilla := false) (localPedersen := false)
    (script : ScriptLocal.Profile := {}) (localSapling : Option SaplingGroth16.Keys := none)
    (actions : Option BranchProbe.ActionPolicy := none)
    (sprout : JoinSplitPlan.Groth16Route := .native)
    (signatures : Option JoinSplitPlan.LocalSignatureMode := none) : IO Replay :=
  replayTo input legacyH600 none (localSinsemilla := localSinsemilla) (localPedersen := localPedersen)
    (script := script) (localSapling := localSapling) (actions := actions) (sprout := sprout) (signatures := signatures)

open Report (Document array object value json hex)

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

private def withEntries (r : Replay) (s : State) (coinCount : Nat)
    (coins : ((OutPoint × Utxo) → IO Unit) → IO Unit)
    (entries : Document) (fdldf : Int) : Document :=
  object [("historical",BranchProbe.historicalDocument r.initial r.consensus s coinCount coins),("entries",entries),("fdldf",value fdldf),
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
