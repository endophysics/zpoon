module

import Zcash.Validation.Historical.JoinSplitPlan.Groth16Schedule
import Zcash.Runtime.Historical.Protocol
import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Validation.Historical.JoinSplitPlan.Groth16Schedule
meta import Zcash.Runtime.Historical.Protocol
meta import Zcash.Runtime.LegacyIdentity.Sha256

namespace Tests.Groth16SproutSchedule

open Zcash.Primitives Zcash.Primitives.Groth16 Zcash.Primitives.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.JoinSplitPlan
open Zcash.Network.Historical (Profile)
open Zcash.Runtime.LegacyIdentity (decodeHex)

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def project (raw : ByteArray) : IO MixedBlockProjection.Projection :=
  match MixedBlockProjection.decodeExact Sha256.hash Blake2b256.hash ⟨raw, 0, raw.size⟩ with
  | .ok projection => pure projection
  | .error _ => throw (IO.userError "could not project the original fixture wire grammar")

-- Only the proof-schedule component runs, not contextual chain acceptance.
-- The parsed block and the actual profile supply its association context.
private def fixtureCall (profile : Profile) (projection : MixedBlockProjection.Projection) :
    IO (Prepared × ProofCall) := do
  let block := projection.block
  let before := { genesisState profile block 0 with height := 419200 }
  let prepared : Prepared := {
    block, before, era := .sapling, candidateUtxos := before.utxos,
    candidateSproutNullifiers := before.sprout.nullifiers, candidateSaplingNullifiers := before.sapling.nullifiers,
    scriptContexts := [], feeTotal := 0, deferredNetChange := 0, sproutDelta := 0, saplingDelta := 0,
    transparentDelta := 0, sproutCommitments := 0, saplingCommitments := 0, jobs := [] }
  let inventory ← match plan Sha256.hash Blake2b256.hash prepared projection with
    | .ok calls => pure calls
    | .error e => throw (IO.userError s!"could not plan the original fixture: {repr e}")
  let some proof := inventory.groth16Calls.find? (fun row => row.site.txIndex == 8 && row.site.joinSplitIndex == 0) |
    throw (IO.userError "fixture JoinSplit 8:0 missing")
  pure (prepared, proof)

private def reject (label : String) (expected : Error) : Except Error (List Receipt) → IO Unit
  | .error actual => require (decide (actual = expected)) s!"{label}: expected {repr expected}, got {repr actual}"
  | .ok _ => throw (IO.userError s!"{label}: accidentally returned a normalized result")

private def accept (label : String) (expected : List Receipt) : Except Error (List Receipt) → IO Unit
  | .ok actual => require (decide (actual = expected)) s!"{label}: returned a different prefix"
  | .error e => throw (IO.userError s!"{label}: {repr e}")

private def nativeNo (proof : ProofCall) : Receipt :=
  { proof.localReceipt with ok := false, code := .sproutGroth16, sproutProof := none }

def run (args : List String) : IO Unit := do
  let [blockPath, profilePath] := args |
    throw (IO.userError "supply Zebra's block-main-0-419-201.txt and the pinned mainnet profile JSON")
  let raw ← IO.ofExcept (decodeHex (.str (← IO.FS.readFile blockPath).trimAscii.toString))
  let doc ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile profilePath))
  let consensus ← IO.ofExcept (doc.getObjVal? "consensus" >>= Zcash.Runtime.Historical.Protocol.decodeConsensus)
  let id ← IO.ofExcept (doc.getObjVal? "profileId" >>= Lean.Json.getStr?)
  let profile : Profile := ⟨id, encodeProfileHash (← IO.FS.readBinFile profilePath), consensus, true⟩
  let projection ← project raw
  let some (Zcash.Transaction.Supported.View.v4 tx) := projection.view.transactions[8]? |
    throw (IO.userError "missing fixture V4 transaction")
  let some auth := tx.authorization | throw (IO.userError "missing fixture authorization")
  let offset := auth.publicKey.start
  let changed ← project (raw.set! offset (raw[offset]! ^^^ 1))
  let (prepared, original) ← fixtureCall profile projection
  let (changedPrepared, altered) ← fixtureCall profile changed
  require (original.input.proof == altered.input.proof && original.hSig.val != altered.hSig.val)
    "the nearby control must change the statement, not the proof encoding"
  let .ok key := selectedSproutKey | throw (IO.userError "could not initialize the selected Sprout key")
  let compare := fun scope (call : ProofCall) rows => normalizeGroth16Calls scope true key [call.job] [call] rows
  let disagreement := Error.localGroth16Disagreement 8 0
  let invalid := Error.localGroth16Invalid 8 0 (reprStr (LocalGroth16Error.verifier .equation))
  accept "both positive" [original.localReceipt] (compare prepared original [original.localReceipt])
  reject "local positive / native negative" disagreement (compare prepared original [nativeNo original])
  reject "local negative / native positive" disagreement (compare changedPrepared altered [altered.localReceipt])
  reject "both negative" invalid (compare changedPrepared altered [nativeNo altered])
  reject "missing native evidence" .receipt (compare changedPrepared altered [])
  reject "malformed negative evidence" (.proof 8 0)
    (compare changedPrepared altered [{ nativeNo altered with proofs := 0 }])
  reject "malformed positive evidence" (.proof 8 0)
    (compare changedPrepared altered [{ altered.localReceipt with sproutProof := none }])
  reject "nonterminal native negative" (.proof 8 0)
    (compare changedPrepared altered [nativeNo altered, altered.localReceipt])

  let scripts := { altered.job with kind := .scripts }
  let refused := { nativeNo altered with job := scripts, code := .script, proofs := 0 }
  for comparison in [false, true] do
    let normalize := normalizeGroth16Calls changedPrepared comparison key [scripts, altered.job] [altered]
    accept "earlier terminal refusal" [refused] (normalize [refused])
    reject "earlier refusal with extra row" .receipt (normalize [refused, altered.localReceipt])
  IO.println "block 419201, transaction 8, JoinSplit 0: exact comparison, both disagreements, matching negatives, evidence and prefix controls passed"
where
  encodeProfileHash (bytes : ByteArray) := Zcash.Runtime.LegacyIdentity.encodeHex (Sha256.hash bytes).val

end Tests.Groth16SproutSchedule

public def main (args : List String) : IO Unit := Tests.Groth16SproutSchedule.run args
