module

public import Tests.HistoricalGenesisFixtures
public import Zcash.Validation.Historical.SigopsExec
public import Zcash.Validation.Historical.Exec
public import Zcash.Block.Supported.Exec

public section

namespace Tests.ScriptSigopsControls

open Tests.HistoricalGenesisFixtures Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Pools.Transparent.Script Zcash.Types

private def fill (n : Nat) (b : UInt8 := 0) : ByteArray := ⟨Array.replicate n b⟩
private def lock : ByteArray := ByteArray.mk #[169,20] ++ fill 20 ++ ByteArray.mk #[135]
private def previous : List Output := [⟨1, ⟨#[172]⟩⟩, ⟨2, lock⟩]

-- These are structural, not authorized blocks. Every layout contains real
-- fields; the unflagged word 6 uses the effective-V2 tail, not the V6 header.
private def serializedInput (tag : UInt8) (script : ByteArray) : ByteArray :=
  fill 36 tag ++ ByteArray.mk #[script.size.toUInt8] ++ script ++ fill 4

private def output : ByteArray := fill 8 ++ ByteArray.mk #[2,106,173]
private def body : ByteArray := ByteArray.mk #[2] ++ serializedInput 1 ⟨#[1,172]⟩ ++
  serializedInput 2 ⟨#[2,83,174]⟩ ++ ByteArray.mk #[2] ++ output ++ output
private def raw : ByteArray :=
  fill 141 ++ ByteArray.mk #[7,1,0,0,0,1] ++ serializedInput 0 ⟨#[172,174]⟩ ++
  ByteArray.mk #[1] ++ output ++ fill 4 ++
  ByteArray.mk #[2,0,0,0] ++ body ++ fill 5 ++
  ByteArray.mk #[6,0,0,0] ++ body ++ fill 5 ++
  ByteArray.mk #[3,0,0,128,112,130,196,3] ++ body ++ fill 9 ++
  ByteArray.mk #[4,0,0,128,133,32,47,137] ++ body ++ fill 19 ++
  ByteArray.mk #[5,0,0,128,10,39,167,38,180,208,214,194] ++ fill 8 ++ body ++ fill 3 ++
  ByteArray.mk #[6,0,0,128,152,182,132,216,91,22,165,55] ++ fill 8 ++ body ++ fill 4

private def receipt (kind : JobKind) (ordinal n : Nat) (spent : List Output := []) : Receipt :=
  { job := baseJob controlState controlBlock kind ordinal 0 spent .empty .empty [] none
    ok := true, code := .ok, sigops := n, merkleRoot := none, mutated := false,
    sproutRoot := none, sproutFrontier := none, saplingRoot := none, saplingFrontier := none,
    anchorTrace := [], history := none, recoveredOutputs := [], proofs := 0,
    spendSignatures := 0, bindingSignatures := 0 }

private def reports (second third : Nat) : List Receipt :=
  [receipt .header 0 34, receipt .scripts 0 0, receipt .scripts 1 second previous,
    receipt .scripts 2 third previous] ++ (List.range 4).map (fun i => receipt .scripts (i+3) 3 previous)

/-- Swapping previous outputs changes the charge from three to one despite
identical input bytes. Duplicate unspendable outputs must both be charged. -/
def multi : List Nat := Id.run do
  let .ok view := Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩ | return []
  let some plan := Sigops.build raw view.transactions ([] :: List.replicate 6 previous) | return []
  let some swapped := Sigops.build raw view.transactions ([] :: List.replicate 6 previous.reverse) | return []
  let rows := plan.transactions
  let good := reports 3 3
  return [plan.legacy, plan.total, swapped.total, rows.length,
    (Sigops.checkReplies plan good).toNat, (Sigops.checkReplies plan (reports 2 4)).toNat,
    (Sigops.checkReplies plan (good ++ [receipt .historyAppend 0 1])).toNat,
    (Sigops.build raw view.transactions ([] :: List.replicate 5 previous)).isSome.toNat,
    (Sigops.build raw view.transactions ([] :: [previous.take 1] ++ List.replicate 5 previous)).isSome.toNat] ++
    rows.flatMap (fun row => [row.index, row.inputs.length, row.outputs.length, row.legacy, row.additional])

-- A deliberately bad Sprout root distinguishes passing this exact guard
-- from installing a state. No transaction, funding or size rule is inferred.
def limit (n : Nat) : String :=
  let prepared : Prepared := {
    block := controlBlock, before := controlState, era := .sprout,
    candidateUtxos := ∅, candidateSproutNullifiers := ∅, candidateSaplingNullifiers := ∅,
    scriptContexts := [], feeTotal := 0, deferredNetChange := 0, sproutDelta := 0,
    saplingDelta := 0, transparentDelta := 0, sproutCommitments := 0, saplingCommitments := 0, jobs := [] }
  let completion : Completion := {
    sigops := n, sprout := { controlSprout with root := 1 },
    sapling := controlSapling, trace := [], history := none, recovered := [] }
  match acceptPrepared prepared completion with
  | .error .sigops => "sigops"
  | .error .receipt => "past-limit"
  | _ => "unexpected"

def framing : Bool := Id.run do
  for (field, n) in [(ByteArray.mk #[77,255,255], 65535), (ByteArray.mk #[78,0,0,1,0], 65536)] do
    let valid := field ++ fill n 172
    unless (scan valid).complete && count .legacy valid == 0 &&
      (scan valid).instructions.length == 1 && (scanExact (field ++ fill (n-1))).isNone do return false
  for field in [ByteArray.mk #[2], ⟨#[76,2]⟩, ⟨#[77,2,0]⟩, ⟨#[78,2,0,0,0]⟩] do
    for n in [0,1] do
      let truncated := ByteArray.mk #[172] ++ field ++ fill n 174
      unless (scan truncated).cursor == 1 && (scanExact truncated).isNone &&
        count .legacy truncated == 1 && (p2sh truncated lock).isNone do return false
  let s := ByteArray.mk #[172,173]
  let .error .bytes := scanBounded s 1 2 | return false
  let .error .items := scanBounded s 2 1 | return false
  let .ok partialScan := scanBounded ⟨#[172,78]⟩ 2 1 | return false
  return !partialScan.complete && partialScan.cursor == 1

/-- A supplied future point is absent at the actual lookup cut. Inserting a
same-block creation makes it spendable and preserves the unrelated record. -/
def chronology : Bool := Id.run do
  let tx : Transaction := {
    hash := 9, version := 4, overwintered := true, versionGroupId := 0,
    expiryHeight := 0, rawSize := 0, lockTime := 0, inputs := [], outputs := [⟨1, lock⟩],
    outputsBounded := by decide, joinSplits := [], saplingBalance := 0,
    saplingSpends := [], saplingCommitments := [] }
  let input : TxInput := ⟨⟨9,0⟩, 0, ⟨#[2,83,174]⟩⟩
  let spending := { tx with hash := 10, inputs := [input] }
  let unrelated : Utxo := ⟨⟨3,7⟩, ⟨1, lock⟩, 42, true, 3⟩
  let parent := (∅ : UtxoTable).insert unrelated.point unrelated
  let .error .missingUtxo := spendInputs controlConsensus 150 spending parent spending.inputs | return false
  let result := addOutputs tx 150 false 0 parent 0 tx.outputs (by simpa using tx.outputsBounded)
  let .ok (after, spent, total, cb) := spendInputs controlConsensus 150 spending result.1 spending.inputs | return false
  return after[input.point]?.isNone && after[unrelated.point]? == some unrelated &&
    spent == tx.outputs && total == 1 && !cb

end Tests.ScriptSigopsControls
