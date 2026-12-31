module

public import Zcash.Runtime.NU8ProtocolSinsemilla
import Zcash.Runtime.NU8ProtocolPedersen
public import Zcash.Experimental.NU8.Acceptance.Domain
public import Zcash.Experimental.NU8.Acceptance.Digest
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

/-- Only the explicitly selected, byte-pinned original regression has an
external schedule. Never overlay a generic or already scheduled profile. -/
def replayTo (input : Inputs) (legacyH600 : Bool) (cut : Option Nat)
    (supervision : Option NoteTree.Supervision := none) (localSinsemilla := false)
    (localPedersen := false) (script : ScriptLocal.Profile := {})
    (localSapling : Option SaplingGroth16.Keys := none)
    (actions : Option BranchProbe.ActionPolicy := none) : IO Replay := do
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
    true, ← IO.mkRef 0, script, none, {}, none, localSapling⟩
  try
    let file ← IO.FS.Handle.mk input.advance .read
    let mut c : Controller := ⟨⟨initial, []⟩, 0⟩
    let action ← if localSinsemilla then pure (NU8ProtocolSinsemilla.historical (← IO.mkRef .empty)) else pure id
    let use := if localPedersen then NU8ProtocolPedersen.historical none ∘ action else action
    for h in [1:last + 1] do
      let row ← file.getLine
      let frame ← IO.ofExcept (Json.parse row)
      unless (frame.getObj?).toOption.any (·.size == 4) &&
          (frame.getObjValAs? String "op").toOption == some "advance" &&
          (frame.getObjValAs? Bool "observe").isOk &&
          (frame.getObjValAs? Nat "generation").toOption == some c.generation do
        throw (IO.userError s!"invalid command at height {h}")
      let rows ← IO.ofExcept (frame.getObjValAs? (List Json) "blocks")
      let [row] := rows | throw (IO.userError s!"invalid block count at height {h}")
      let block ← IO.ofExcept (BranchProbe.candidate row)
      let result ← switchM (BranchProbe.attemptWith p (c.generation + 1) use (actions := actions)) c [] [block]
      if let some failure := result.failure then
        throw (IO.userError s!"historical replay refused height {h}: {BranchProbe.code failure}")
      c := result.published
      unless c.active.state.height == h do throw (IO.userError s!"wrong replay height {h}")
    unless (← file.getLine).isEmpty do throw (IO.userError "extra replay commands")
    unless c.active.state.height == last && decide (c.active.state.profile = deployment) do
      throw (IO.userError "wrong historical cut")
    return ⟨initial, consensus, c⟩
  finally
    try p.note.stop finally
      try p.sapling.stop finally p.history.stop
    if let some s := supervision then s.confirm

/-- The modern-only worker cannot opt into a partial prefix. -/
def replay (input : Inputs) (legacyH600 := false) (localSinsemilla := false) (localPedersen := false)
    (script : ScriptLocal.Profile := {}) (localSapling : Option SaplingGroth16.Keys := none)
    (actions : Option BranchProbe.ActionPolicy := none) : IO Replay :=
  replayTo input legacyH600 none (localSinsemilla := localSinsemilla) (localPedersen := localPedersen)
    (script := script) (localSapling := localSapling) (actions := actions)

private def typedEntry (entry : OutPoint × Coins.Coin) : Json :=
  let (point, coin) := entry
  let payload := match coin.payload with
    | .legacy o => Json.mkObj [("kind", .str "legacy"), ("value", toJson o.value),
        ("scriptPubKey", .str (Protocol.hexOfBytes o.scriptPubKey))]
    | .pq o => Json.mkObj [("kind", .str "pq"), ("value", toJson o.value),
        ("format", toJson o.format.toNat), ("scheme", toJson o.scheme.toNat),
        ("commitment", .str o.commitment.displayHex)]
  Json.mkObj [("hash", .str point.hash.displayHex), ("index", toJson point.index.toNat),
    ("payload", payload), ("created", toJson coin.created), ("coinbase", toJson coin.coinbase),
    ("version", toJson coin.version), ("creator", toJson coin.creator)]

/-- Complete observation of either the embedded predecessor or an experimental
child; the historical table is derived from the typed authoritative inventory. -/
def observe (r : Replay) (state : Acceptance.State) : IO Json := do
  let historical ← BranchProbe.observe r.initial r.consensus state.asState
  return Json.mkObj [("historical", historical), ("entries", .arr (state.entries.toArray.map typedEntry)),
    ("fdldf", toJson state.fdldf), ("decision", .str "decision:nu8-conformance-2026-12-21"),
    ("nu8Activation", toJson state.profile.consensus.activations.nu8), ("stop", toJson state.profile.consensus.nu8Stop)]

end Zcash.Runtime.NU8Prefix
