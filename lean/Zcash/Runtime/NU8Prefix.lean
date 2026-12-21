module

meta import Lean.Elab.Command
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

private def historyProfile : String :=
  include_str "../../../fixtures/nu8-acceptance/configured-regtest-nu8-history.json"

private def historySha := "f141fbf0cd34475fb7a7a960f18d3964a564ea55f36f885d06a8d8f800e93bc7"

run_cmd do
  let digest ← IO.Process.output { cmd := "python3", args := #["-I", "-S", "-c",
    "import hashlib,sys; print(hashlib.sha256(sys.stdin.buffer.read()).hexdigest())"] } (some historyProfile)
  unless digest.exitCode == 0 && digest.stdout == historySha ++ "\n" do
    throwError "unreviewed NU8 funded history"

/-- The extended funding group is selected before genesis. A caller cannot
carry the expired-stream receipts across the profile boundary. -/
def replay (input : Inputs) : IO Replay := do
  let (base,profileId,fingerprint) ←
    if (← IO.FS.readBinFile input.profile) == historyProfile.toUTF8 then
      pure (historyProfile, "configured-regtest-nu8-history", historySha)
    else do
      let original ← FeesProfile.loadAt input.profile
      pure (original, "configured-regtest-nu7", FeesProfile.baseSha256)
  let baseJson ← IO.ofExcept (Json.parse base)
  let baseConsensus ← IO.ofExcept (baseJson.getObjVal? "consensus" >>= Protocol.decodeConsensus)
  let line ← IO.FS.readFile input.initPath
  let init ← IO.ofExcept (Json.parse line)
  let original ← IO.ofExcept (init.getObjVal? "consensus")
  let supplied ← IO.ofExcept (Protocol.decodeConsensus original)
  unless decide (supplied = baseConsensus) &&
      (init.getObjValAs? String "profileId").toOption == some profileId &&
      (init.getObjValAs? String "profileSha256").toOption == some fingerprint do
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
