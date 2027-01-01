import Zcash.Validation.Historical.JoinSplitPlan.ProofSchedule
import Zcash.Runtime.Historical.Protocol

open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Runtime.Historical.Protocol
open Zcash.Validation.Historical Zcash.Validation.Historical.JoinSplitPlan
open Zcash.Network.Historical (Profile)

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

-- Component execution over exact retained block bytes. The parent state is
-- only a job-association context here; no installation claim is made.
private def plannedCall (profile : Profile) (raw : ByteArray) : IO (Prepared × ProofCall) := do
  let .ok projection := MixedBlockProjection.decodeExact Sha256.hash Blake2b256.hash ⟨raw, 0, raw.size⟩
    | throw (IO.userError "could not project the original Sprout block")
  let block := projection.block
  let before := { genesisState profile block 0 with height := 100 }
  let prepared : Prepared := {
    block, before, era := .sprout, candidateUtxos := before.utxos,
    candidateSproutNullifiers := before.sprout.nullifiers, candidateSaplingNullifiers := before.sapling.nullifiers,
    scriptContexts := [], feeTotal := 0, deferredNetChange := 0, sproutDelta := 0, saplingDelta := 0,
    transparentDelta := 0, sproutCommitments := 0, saplingCommitments := 0, jobs := [] }
  let .ok inventory := plan Sha256.hash Blake2b256.hash prepared projection
    | throw (IO.userError "could not plan the original Sprout block")
  let [call] := inventory.phgrCalls | throw (IO.userError "expected one original PHGR site")
  require (call.job.txIndex == 1 && call.job.joinSplitIndex == 0 && call.format == 2) "unexpected original slot"
  return (prepared, call)

private def check (label : String) (expected actual : Except Error (List Receipt)) : IO Unit := do
  match expected, actual with
  | .error want, .error got => require (decide (want = got)) s!"{label}: expected {repr want}, got {repr got}"
  | .ok want, .ok got => require (decide (want = got)) s!"{label}: incorrect ordered rows"
  | .ok _, .error got => throw (IO.userError s!"{label}: refused {repr got}")
  | .error want, .ok _ => throw (IO.userError s!"{label}: expected refusal {repr want}")
  IO.println s!"{label}: passed"

def main : List String → IO Unit
  | [root] => do
    let root : System.FilePath := root
    let profilePath := root / "profiles/zcash-historical-fixed-sprout-regtest-v1.json"
    let profileBytes ← IO.FS.readBinFile profilePath
    let doc ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile profilePath))
    let consensus ← IO.ofExcept (doc.getObjVal? "consensus" >>= decodeConsensus)
    let id ← IO.ofExcept (doc.getObjValAs? String "profileId")
    let profile : Profile := ⟨id, hexOfBytes (Sha256.hash profileBytes).val, consensus, true⟩
    let dir := root / "fixtures/historical/sprout"
    let (prepared, call) ← plannedCall profile (← IO.FS.readBinFile (dir / "blocks/0000000101.raw"))
    let (alteredPrepared, altered) ← plannedCall profile (← IO.FS.readBinFile (dir / "controls/malformed-phgr.raw"))
    let .ok key := PHGR.selectedKey | throw (IO.userError "selected PHGR key could not initialize")
    let standalone : ProofRoute := ⟨.native, .standalone key⟩
    let comparison : ProofRoute := ⟨.native, .compare key⟩
    let scripts := { call.job with kind := .scripts }
    let scriptsOk := { call.localReceipt with job := scripts, proofs := 0, sproutProof := none }
    let scriptsNo := { scriptsOk with ok := false, code := .script }
    require (decide (standalone.wireJobs [scripts, call.job] = [scripts] ∧
      comparison.wireJobs [scripts, call.job] = [scripts, call.job])) "proof owner changed the wrong slot"
    check "original H101 standalone, ordered internal list" (.ok [scriptsOk, call.localReceipt])
      (standalone.normalizeCalls prepared [scripts, call.job] [call] [scriptsOk])
    let invalid := Error.localPhgrInvalid 1 0 (reprStr (LocalPhgrError.verifier .commitmentA))
    check "archived PHGR refusal" (.error invalid)
      (standalone.normalizeCalls alteredPrepared [altered.job] [altered] [])
    match ({call with input.keySha256 := "wrong"} : ProofCall).checkPhgr key with
    | .error .keyIdentity => IO.println "wrong key label: refused"
    | _ => throw (IO.userError "wrong proof key label did not reach identity refusal")
    let missing := { call.localReceipt with sproutProof := none }
    check "comparison refuses missing result" (.error .receipt)
      (comparison.normalizeCalls prepared [call.job] [call] [])
    check "comparison refuses missing original observation" (.error (.proof 1 0))
      (comparison.normalizeCalls prepared [call.job] [call] [missing])
    let wrongCall := { altered with job.txIndex := 2 }
    check "occurrence mismatch precedes local verification" (.error .receipt)
      (standalone.normalizeCalls alteredPrepared [altered.job] [wrongCall] [])
    let scriptsAtAltered := { altered.job with kind := .scripts }
    let negative := { scriptsNo with job := scriptsAtAltered }
    for route in [standalone, comparison] do
      check "earlier terminal external refusal hides later proof" (.ok [negative])
        (route.normalizeCalls alteredPrepared [scriptsAtAltered, altered.job] [altered] [negative])
      check "extra row after terminal external refusal" (.error .receipt)
        (route.normalizeCalls alteredPrepared [scriptsAtAltered, altered.job] [altered] [negative, missing])
  | _ => throw (IO.userError "usage: HistoricalPhgrSchedule WORKTREE")
