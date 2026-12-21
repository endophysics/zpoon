module

public import Zcash.Runtime.Historical.BranchRuntime
public import Zcash.Experimental.NU8.Acceptance.Contract
import Zcash.Runtime.FeesProfile

public section
namespace Zcash.Runtime.NU8Prefix

open Lean Zcash.Types Zcash.Runtime.Historical
open Zcash.Chain.Historical.Branch
open Zcash.Experimental.NU8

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

/-- Replay only checked historical commands. The native receipt's profile identity
remains the pinned base identity; the explicit NU8 activation is a research
deployment override, installed before genesis validation. -/
def replay (input : Inputs) : IO Replay := do
  let base ← FeesProfile.loadAt input.profile
  let baseJson ← IO.ofExcept (Json.parse base)
  let baseConsensus ← IO.ofExcept (baseJson.getObjVal? "consensus" >>= Protocol.decodeConsensus)
  let line ← IO.FS.readFile input.initPath
  let init ← IO.ofExcept (Json.parse line)
  let original ← IO.ofExcept (init.getObjVal? "consensus")
  let supplied ← IO.ofExcept (Protocol.decodeConsensus original)
  unless decide (supplied = baseConsensus) &&
      (init.getObjValAs? String "profileId").toOption == some "configured-regtest-nu7" &&
      (init.getObjValAs? String "profileSha256").toOption == some FeesProfile.baseSha256 do
    throw (IO.userError "foreign genesis deployment")
  let activations ← IO.ofExcept (original.getObjVal? "activations")
  let consensus := original.setObjVal! "activations" (activations.setObjVal! "nu8" (toJson (600 : Nat)))
  let changed := init.setObjVal! "consensus" consensus
  let (.ready initial none, .single output) := Protocol.processLine .cold changed.compress
    | throw (IO.userError "invalid checked genesis")
  unless (output.getObjValAs? String "outcome").toOption == some "initialized" &&
      initial.profile.consensus.activations.nu8 == some 600 do
    throw (IO.userError "genesis refused")
  let p : BranchProbe.Providers := ⟨input.sha, input.blake, ← History.Backend.create input.blake,
    ← NoteTree.Backend.create input.native, ← NoteTree.Backend.createSapling input.native,
    true, ← IO.mkRef 0⟩
  try
    let file ← IO.FS.Handle.mk input.advance .read
    let mut c : Controller := ⟨⟨initial, []⟩, 0⟩
    for h in [1:600] do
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
      let result ← switchM (BranchProbe.attempt p (c.generation + 1)) c [] [block]
      if let some failure := result.failure then
        throw (IO.userError s!"historical replay refused height {h}: {BranchProbe.code failure}")
      c := result.published
      unless c.active.state.height == h do throw (IO.userError s!"wrong replay height {h}")
    unless (← file.getLine).isEmpty do throw (IO.userError "extra replay commands")
    return ⟨initial, consensus, c⟩
  finally
    p.note.stop
    p.sapling.stop
    p.history.stop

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
    ("nu8Activation", toJson state.profile.consensus.activations.nu8), ("stop", toJson (640 : Nat))]

end Zcash.Runtime.NU8Prefix
