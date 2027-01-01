module
import Tests.ScriptSigopsControls
import Zcash.Validation.Historical.LocalHeader
import Zcash.Validation.Historical.LocalCommitment
meta import Tests.ScriptSigopsControls
meta import Zcash.Validation.Historical.LocalHeader
meta import Zcash.Validation.Historical.LocalCommitment

namespace Tests.LocalHeaderCommitmentControls

open Tests.HistoricalGenesisFixtures
open Zcash.Types Zcash.Validation.Historical Zcash.Primitives.Historical Zcash.Upgrades.Historical

private def targetBoundary : Bool := Id.run do
  let .ok 256 := LocalHeader.checkTarget 256 0x03000100 256 | return false
  let .error .proofOfWork := LocalHeader.checkTarget 256 0x03000100 257 | return false
  let .error .proofOfWork := LocalHeader.checkTarget 255 0x03000100 0 | return false
  let .error .proofOfWork := LocalHeader.checkTarget 256 0x03800100 0 | return false
  return true

#guard targetBoundary

private def rawBlock (txs : List ByteArray) : ByteArray :=
  ⟨Array.replicate 141 0⟩ ++ ⟨#[txs.length.toUInt8]⟩ ++ txs.foldl (· ++ ·) .empty

private def legacyTx (lock : UInt8) : ByteArray := ⟨#[1,0,0,0,0,0,lock,0,0,0]⟩

private def sha := Zcash.Primitives.Sha256.hash
private def blake := Zcash.Primitives.Blake2b256.hash

private def decode (raw : ByteArray) := MixedBlockProjection.decodeExact sha blake ⟨raw, 0, raw.size⟩

private def tree (txs : List ByteArray) : Option Zcash.Commitments.TransactionMerkle.Result :=
  (decode (rawBlock txs)).toOption.map fun p => Zcash.Commitments.TransactionMerkle.reduce sha p.transactionLeaves

-- The root is fixed independently using SHA-256d over the three serialized
-- transaction IDs. Repeating the final transaction keeps that root but now
-- introduces a real equal tail pair instead of synthetic odd padding.
private def merkleBoundary : Bool := Id.run do
  let a := legacyTx 1
  let b := legacyTx 2
  let c := legacyTx 3
  let claim : Hash32 := 0xa5127c203c2151e2e6259b5335cb6782f09df1ebdd4ba70f666b79c10d41efb5
  let some ordered := tree [a,b,c] | return false
  let some reordered := tree [b,a,c] | return false
  let some repeated := tree [a,b,c,c] | return false
  let .ok () := LocalHeader.checkMerkle claim ordered | return false
  let .error .merkle := LocalHeader.checkMerkle claim reordered | return false
  let .error .mutated := LocalHeader.checkMerkle claim repeated | return false
  return true

private def commitmentScope (projection : MixedBlockProjection.Projection) (root claim : Hash32)
    (parent : Option Zcash.Commitments.Historical.History) : MixedBlockValidation.Prepared :=
  let profile := { controlProfile with consensus := { controlConsensus with activations :=
    { controlConsensus.activations with nu5 := some 6 } } }
  let before := { controlState with profile, height := 5, history := parent }
  let block := { projection.block with commitment := claim }
  let selected := policy profile.consensus 6 .nu5
  let projection := { projection with block }
  { commitments := ⟨projection, ⟨0, false⟩, root⟩
    selected
    prepared := {
      block, before, era := .nu5, candidateUtxos := ∅, candidateSproutNullifiers := ∅,
      candidateSaplingNullifiers := ∅, scriptContexts := [], feeTotal := 0, deferredNetChange := 0,
      sproutDelta := 0, saplingDelta := 0, transparentDelta := 0, sproutCommitments := 0,
      saplingCommitments := 0, jobs := buildJobs before block selected [] } }

-- Fixed ZIP-244 vector: three authorization leaves in order, literal zero
-- padding, parent root 7 and a zero terminator. NU5 resets the append, not
-- the commitment's choice of retained parent.
private def commitmentBoundary : Bool := Id.run do
  let auth := Zcash.Commitments.AuthorizationMerkle.reduce blake
  let .ok root := auth [1,2,3] 4 | return false
  let .ok different := auth [2,1,3] 4 | return false
  let .ok projection := decode (rawBlock [legacyTx 1]) | return false
  let claim : Hash32 := 0xabe99c02e14f602eb9c8742f5b89ffe7c0df8e10cb39241af124195deaf7d446
  let parent : Zcash.Commitments.Historical.History := ⟨branchId .canopy, 1, 1, 7, #[]⟩
  let scope := commitmentScope projection root claim (some parent)
  let job := LocalCommitment.expected scope
  let .ok localResult := LocalCommitment.produce scope job | return false
  let .error .association := LocalCommitment.produce scope { job with history := none } | return false
  let wrong := commitmentScope projection different claim (some parent)
  let .error .mismatch := LocalCommitment.produce wrong (LocalCommitment.expected wrong) | return false
  let empty := commitmentScope projection root claim none
  let .error .missingParent := LocalCommitment.produce empty (LocalCommitment.expected empty) | return false
  let some append := scope.prepared.jobs.find? (fun row => row.kind == .historyAppend) | return false
  return localResult.receipt.blockCommitment == some claim && append.history.isNone && scope.selected.history.reset

-- 1000 serialized CHECKMULTISIG opcodes count 20 each. One additional
-- CHECKSIG is the closest possible failing block count.
private def sigopTx (extra : Bool) : ByteArray :=
  ⟨#[1,0,0,0,0,1,0,0,0,0,0,0,0,0,253,if extra then 233 else 232,3]⟩ ++
    ⟨Array.replicate 1000 174⟩ ++ (if extra then ⟨#[172]⟩ else .empty) ++ ⟨#[0,0,0,0]⟩

private def countBoundary : Bool := Id.run do
  let b := rawBlock [sigopTx false]
  let b' := rawBlock [sigopTx true]
  let .ok view := Zcash.Block.Supported.decodeExact ⟨b, 0, b.size⟩ | return false
  let .ok view' := Zcash.Block.Supported.decodeExact ⟨b', 0, b'.size⟩ | return false
  let n := LocalHeader.legacyCount view
  let n' := LocalHeader.legacyCount view'
  return n == 20000 && n' == 20001 && Tests.ScriptSigopsControls.limit n == "past-limit" &&
    Tests.ScriptSigopsControls.limit n' == "sigops"

private def run : IO Unit := do
  unless merkleBoundary do throw (IO.userError "local transaction Merkle ordering/mutation boundary")
  unless commitmentBoundary do throw (IO.userError "local pre-reset history and authorization ordering boundary")
  unless countBoundary do throw (IO.userError "local original-field legacy sigop limit boundary")

#eval run

end Tests.LocalHeaderCommitmentControls
