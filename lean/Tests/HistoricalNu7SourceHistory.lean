module
import all Init.Data.Array.Basic
import all Zcash.Network.Historical
import all Zcash.Transaction.Historical
import all Zcash.Validation.Historical.CompletionProofs
import all Zcash.Validation.Historical.Spec

public import Zcash.Chain.Historical.LedgerProofs

namespace Tests.HistoricalNu7SourceHistory

open Zcash.Types Zcash.Network.Historical Zcash.Upgrades.Historical
open Zcash.Commitments.Historical Zcash.Primitives.Historical
open Zcash.Validation.Historical Zcash.Chain.Historical

/-! A finite supplied-primitive witness, not a genuine-native claim.  Its
`syntheticPrimitives` interpret the one-byte projected blocks and the exact
receipt vector below.  The `SourceAcceptedHistory` theorem therefore exercises
source admission, receipt shape, maturity, and NU7 reserve accounting, while
making no assertion about serialized Zcash cryptography. -/

private def script : ByteArray := ⟨#[0x51]⟩
private def unspendable : ByteArray := ⟨#[0x6a]⟩

/-- A deliberately tiny configured deployment: fixed difficulty, 100-block
maturity, NU7 at height 102, and reissuance at that activation. -/
public def tinyConsensus : Consensus :=
  ⟨⟨0, 0, "", 0, ByteArray.empty, 0, ByteArray.empty⟩,
   ⟨some 2, some 3, some 4, some 93, some 94, some 95, some 96, some 97,
    some 98, some 99, some 102, none⟩,
   ⟨200, 9, 1, 17, 0, 0, 150, 75, true, none⟩,
   ⟨1_000, 4, 0, 48, 96, 100, false, #[⟨"witness-founder", script⟩], 2, #[], #[]⟩,
   ⟨0, none, 0, false, none⟩, none, some ⟨1, 102⟩, none⟩

private def tinyProfile : Profile :=
  ⟨"nu7-source-history-witness", String.ofList (List.replicate 64 'a'), tinyConsensus, false⟩

private def claimAt (height : Nat) : Int :=
  if height = 1 then 2 else if 96 ≤ height && height < 102 then 1 else if height = 102 then 2 else 0

private def coinbaseScript (height : Nat) : ByteArray :=
  (bip34Prefix height).push 0

private def txVersion (height : Nat) : Int :=
  if height = 1 then 2 else if height = 2 then 3 else if height = 102 then 5 else 4

private def txGroup (height : Nat) : Nat :=
  if height = 1 then 0 else if height = 2 then 0x03c48270 else if height = 102 then 0x26a7270a else 0x892f2085

private def coinbase (height : Nat) : Transaction :=
  { hash := height
    version := txVersion height
    overwintered := height ≠ 1
    versionGroupId := txGroup height
    expiryHeight := if height ≥ 95 then height else 0
    rawSize := 1
    lockTime := 0
    inputs := [⟨⟨Hash32.zero, 0xffffffff⟩, 0xffffffff, coinbaseScript height⟩]
    outputs := ⟨claimAt height, if height = 1 then script else unspendable⟩ ::
      if height ≤ 91 then [⟨0, script⟩] else []
    outputsBounded := by
      by_cases heightOne : height = 1
      · simp [heightOne]
        change 2 ≤ UInt32.size
        decide
      · simp [heightOne]
        split
        · change 2 ≤ UInt32.size
          decide
        · change 1 ≤ UInt32.size
          decide
    joinSplits := []
    saplingBalance := 0
    saplingSpends := []
    saplingCommitments := []
    consensusBranchId := if height = 102 then some (branchId .nu7) else none
    authDigest := if height = 102 then some 0 else none
    orchard := none
    ironwood := none }

/-- At height 102 this spends the height-one coinbase output.  The 100-block
maturity is checked by the actual source/executable spend relation, not by a
separate arithmetic assertion. -/
private def matureFeeSpend : Transaction :=
  { hash := 1_000
    version := 5
    overwintered := true
    versionGroupId := 0x26a7270a
    expiryHeight := 102
    rawSize := 1
    lockTime := 0
    inputs := [⟨⟨1, 0⟩, 0xffffffff, ByteArray.empty⟩]
    outputs := [⟨0, unspendable⟩]
    outputsBounded := by decide
    joinSplits := []
    saplingBalance := 0
    saplingSpends := []
    saplingCommitments := []
    consensusBranchId := some (branchId .nu7)
    authDigest := some 0
    orchard := none
    ironwood := none }


public def heightOnePoint : OutPoint := ⟨1, 0⟩

public def heightOneUtxo : Utxo :=
  ⟨heightOnePoint, ⟨2, script⟩, 1, true, 2⟩
private def blockAt (height : Nat) : Block :=
  { rawSha256 := height
    hash := 0
    parentHash := 0
    version := 4
    time := height
    nBits := 0x01010000
    merkleRoot := 0
    commitment := 0
    rawSize := 1
    transactions := coinbase height :: if height = 102 then [matureFeeSpend] else [] }

private def rawAt (height : Nat) : ByteArray := ⟨#[UInt8.ofNat height]⟩

private def rawHeight (raw : ByteArray) : Nat :=
  (raw[0]?.map UInt8.toNat).getD 0

private def historyLeafCount (height : Nat) : Nat :=
  if height = 100 then 2 else if height = 101 then 3 else 1

private def historyAt (height : Nat) : History :=
  let branch := branchId ((eraAt tinyConsensus height).getD .sprout)
  let leaves := historyLeafCount height
  { branchId := branch
    leafCount := leaves
    nodeCount := expectedNodes leaves
    root := 0
    peaks := ((List.range (popCount leaves)).map fun index =>
      { index, entry := ⟨(List.replicate (entryBytes branch) 0).toArray⟩ }).toArray }

private def emptyReceipt (job : Job) : Receipt :=
  { job, ok := true, code := .ok, sigops := 0, merkleRoot := none, mutated := false,
    sproutRoot := none, sproutFrontier := none, saplingRoot := none, saplingFrontier := none,
    anchorTrace := [], history := none, recoveredOutputs := [], proofs := 0,
    spendSignatures := 0, bindingSignatures := 0, orchardRoot := none, orchardFrontier := none,
    blockCommitment := none, ironwoodRoot := none, ironwoodFrontier := none }

private def receiptFor (prepared : Prepared) (job : Job) : Receipt :=
  match job.kind with
  | .header => { emptyReceipt job with merkleRoot := some prepared.block.merkleRoot }
  | .sproutAppend => { emptyReceipt job with sproutRoot := some 0, sproutFrontier := some ByteArray.empty }
  | .saplingAppend => { emptyReceipt job with saplingRoot := some 0, saplingFrontier := some ByteArray.empty }
  | .orchardAppend => { emptyReceipt job with
      orchardRoot := some emptyOrchardState.current.root,
      orchardFrontier := some emptyOrchardState.current.frontier }
  | .ironwoodAppend => { emptyReceipt job with
      ironwoodRoot := some emptyOrchardState.current.root,
      ironwoodFrontier := some emptyOrchardState.current.frontier }
  | .historyAuthCommitment => { emptyReceipt job with blockCommitment := some 0 }
  | .historyAppend => { emptyReceipt job with history := some (historyAt (prepared.before.height + 1)) }
  | _ => emptyReceipt job

private def receiptsFor (prepared : Prepared) : List Receipt :=
  prepared.jobs.map (receiptFor prepared)

private def genesisBlock : Block := blockAt 0

private def genesisReceipt : Receipt :=
  { emptyReceipt (genesisJob tinyProfile genesisBlock) with merkleRoot := some 0 }

private def initialState : State :=
  genesisState tinyProfile genesisBlock (2 ^ 255)

/-- This is deliberately a finite abstract primitive domain.  It binds each
receipt to the projected byte and parent context, but its `True` proof and
authorization predicates are supplied assumptions of this witness, not calls
to or a proof about genuine native cryptography. -/
public def syntheticPrimitives : HistoricalPrimitives :=
  { parseBlock := fun raw => if raw.size = 1 then some (blockAt (rawHeight raw)) else none
    sha256 := fun raw => rawHeight raw
    headerHash := fun _ => 0
    equihash := fun _ => True
    merkle := fun _ => (0, false)
    legacySigops := fun _ => 0
    scripts := fun _ _ _ => some 0
    joinSplitAuthorization := fun _ => False
    phgrProof := fun _ => False
    groth16Proof := fun _ => False
    saplingProofsAndAuthorization := fun _ _ _ => True
    sproutAnchorTrace := fun _ _ _ => some []
    sproutAppend := fun _ _ => some (0, ByteArray.empty)
    saplingAppend := fun _ _ => some (0, ByteArray.empty)
    historyAppend := fun context _ _ _ _ => some (historyAt context.height)
    coinbaseRecovery := fun _ _ => some []
    orchardProofAndAuthorization := fun _ _ _ _ _ _ => True
    orchardSignatures := fun _ _ _ _ _ => False
    ironwoodSignatures := fun _ _ _ _ _ => False
    orchardAppend := fun _ _ => some (emptyOrchardState.current.root, emptyOrchardState.current.frontier)
    historyAuthCommitment := fun _ _ => some 0
    orchardCoinbaseRecovery := fun _ _ => some []
    ironwoodProofAndAuthorization := fun _ _ _ _ _ _ => True
    ironwoodAppend := fun _ _ => some (emptyOrchardState.current.root, emptyOrchardState.current.frontier)
    ironwoodCoinbaseRecovery := fun _ _ => some [] }

private def nativeBindingOK (context : NativeBlockContext) (job : Job) : Bool :=
  context.height == job.height &&
    context.parent == job.parentHash &&
      context.block.hash == job.blockHash &&
        context.block.rawSha256 == job.rawSha256 &&
          context.profile.profileSha256 == job.profileSha256

private def nativeJobOK (context : NativeBlockContext) (job : Job) (receipt : Receipt) : Bool :=
  nativeBindingOK context job &&
    match job.kind with
    | .header =>
        context.block.nBits == 0x01010000 &&
          context.profile.consensus.pow.powLimit == 1 &&
            context.block.hash == Hash32.zero &&
              context.block.merkleRoot == Hash32.zero &&
                receipt.merkleRoot == some context.block.merkleRoot &&
                  !receipt.mutated && receipt.sigops == 0
    | .scripts => receipt.sigops == 0
    | .sproutAppend =>
        receipt.sigops == 0 && receipt.sproutRoot == some Hash32.zero &&
          receipt.sproutFrontier == some ByteArray.empty
    | .saplingAppend =>
        receipt.sigops == 0 && receipt.saplingRoot == some Hash32.zero &&
          receipt.saplingFrontier == some ByteArray.empty
    | .historyAppend =>
        receipt.sigops == 0 && decide (receipt.history = some (historyAt context.height))
    | .orchardAppend =>
        receipt.sigops == 0 && receipt.orchardRoot == some emptyOrchardState.current.root &&
          receipt.orchardFrontier == some emptyOrchardState.current.frontier
    | .ironwoodAppend =>
        receipt.sigops == 0 && receipt.ironwoodRoot == some emptyOrchardState.current.root &&
          receipt.ironwoodFrontier == some emptyOrchardState.current.frontier
    | .historyAuthCommitment =>
        receipt.sigops == 0 && job.history.isSome && receipt.blockCommitment == some Hash32.zero
    | _ => false

private def nativeJobsOK (context : NativeBlockContext) : List Job → List Receipt → Bool
  | [], [] => true
  | job :: jobs, receipt :: receipts =>
      nativeJobOK context job receipt && nativeJobsOK context jobs receipts
  | _, _ => false

private theorem compact_one :
    Zcash.Header.Compact.decodeCompact 0x01010000 = some 1 := by
  decide +kernel

private theorem zero_hash_below_one : Hash32.zero.value ≤ 1 := by
  decide +kernel

private theorem zero_hash_is_zero : (0 : Hash32) = Hash32.zero := by
  decide +kernel


private theorem nativeJobOK_sound (context : NativeBlockContext) (job : Job) (receipt : Receipt)
    (checked : nativeJobOK context job receipt = true) :
    SourceNativeJob syntheticPrimitives context job receipt := by
  unfold nativeJobOK at checked
  simp only [Bool.and_eq_true] at checked
  obtain ⟨bindingOK, kindOK⟩ := checked
  have binding : SourceNativeJobBinding context job := by
    simp only [nativeBindingOK, Bool.and_eq_true] at bindingOK
    obtain ⟨⟨⟨⟨height, parent⟩, blockHash⟩, rawSha256⟩, profileSha256⟩ := bindingOK
    exact ⟨beq_iff_eq.mp height, beq_iff_eq.mp parent, beq_iff_eq.mp blockHash,
      beq_iff_eq.mp rawSha256, beq_iff_eq.mp profileSha256⟩
  refine ⟨binding, ?_⟩
  cases kind : job.kind with
  | header =>
      simp [kind] at kindOK
      rcases kindOK with ⟨⟨⟨⟨⟨⟨bits, limit⟩, hash⟩, root⟩, merkle⟩, mutated⟩, sigops⟩
      refine ⟨True.intro, ⟨1, ?_, by decide, ?_, ?_⟩, ?_, merkle, mutated, ?_⟩
      · simpa [bits] using compact_one
      · simp [limit]
      · simpa [hash] using zero_hash_below_one
      · simpa [syntheticPrimitives, root] using zero_hash_is_zero
      · exact sigops
  | scripts =>
      simp [kind] at kindOK
      simp only
      simpa [syntheticPrimitives] using congrArg some kindOK.symm
  | sproutAppend =>
      rcases (by simpa [nativeJobOK, kind] using kindOK) with ⟨⟨sigops, root⟩, frontier⟩
      exact ⟨sigops, Hash32.zero, ByteArray.empty, rfl, root, frontier⟩
  | saplingAppend =>
      rcases (by simpa [nativeJobOK, kind] using kindOK) with ⟨⟨sigops, root⟩, frontier⟩
      exact ⟨sigops, Hash32.zero, ByteArray.empty, rfl, root, frontier⟩
  | historyAppend =>
      obtain ⟨sigops, history⟩ := by simpa [nativeJobOK, kind] using kindOK
      exact ⟨sigops, historyAt context.height, rfl, history⟩
  | orchardAppend =>
      rcases (by simpa [nativeJobOK, kind] using kindOK) with ⟨⟨sigops, root⟩, frontier⟩
      exact ⟨sigops, emptyOrchardState.current.root, emptyOrchardState.current.frontier, rfl, root, frontier⟩
  | historyAuthCommitment =>
      rcases (by simpa [nativeJobOK, kind] using kindOK) with ⟨⟨sigops, present⟩, commitment⟩
      cases history : job.history with
      | none => simp [history] at present
      | some parent =>
          exact ⟨sigops, parent, Hash32.zero, rfl, rfl, commitment⟩
  | ironwoodAppend =>
      rcases (by simpa [nativeJobOK, kind] using kindOK) with ⟨⟨sigops, root⟩, frontier⟩
      exact ⟨sigops, emptyOrchardState.current.root, emptyOrchardState.current.frontier, rfl, root, frontier⟩
  | joinSplitSignature | phgr | sproutGroth16 | sapling | sproutAnchorTrace | coinbaseRecovery |
    orchardVerify | orchardCoinbaseRecovery | ironwoodVerify | ironwoodCoinbaseRecovery |
    orchardSignatures | ironwoodSignatures =>
      simp [kind] at kindOK

private theorem nativeJobsOK_sound (context : NativeBlockContext) (prepared : Prepared) :
    ∀ (jobs : List Job) (receipts : List Receipt),
      nativeJobsOK context jobs receipts = true →
      ExactNativeReceiptShapes prepared jobs receipts →
      ExactNativeMeanings syntheticPrimitives context prepared jobs receipts := by
  intro jobs
  induction jobs with
  | nil =>
      intro receipts checked shapes
      cases receipts with
      | nil => exact True.intro
      | cons receipt receipts => simp [nativeJobsOK] at checked
  | cons job jobs tail =>
      intro receipts checked shapes
      cases receipts with
      | nil => simp [nativeJobsOK] at checked
      | cons receipt receipts =>
          simp only [nativeJobsOK, Bool.and_eq_true] at checked
          refine ⟨shapes.1, nativeJobOK_sound context job receipt checked.1,
            tail receipts checked.2 shapes.2⟩

private theorem tiny_profile_valid : validDeployment tinyProfile = true := by
  decide +kernel

private theorem tiny_genesis_identity :
    genesisBlock.hash = tinyProfile.consensus.genesis.blockHash &&
      genesisBlock.rawSha256 = tinyProfile.consensus.genesis.rawSha256 &&
        genesisBlock.parentHash = Hash32.zero := by
  decide +kernel

private theorem tiny_genesis_receipt_valid :
    validGenesisReceipt tinyProfile genesisBlock genesisReceipt = true := by
  decide +kernel

private theorem tiny_genesis_work :
    workFor genesisBlock.nBits = some (2 ^ 255) := by
  decide +kernel

private theorem raw_zero_size : (rawAt 0).size = 1 := by
  decide +kernel

private theorem raw_zero_height : rawHeight (rawAt 0) = 0 := by
  decide +kernel

private theorem genesis_initialized :
    initializeGenesis tinyProfile genesisBlock genesisReceipt = .ok initialState := by
  simp [initializeGenesis, require, tiny_profile_valid, tiny_genesis_identity,
    tiny_genesis_receipt_valid, tiny_genesis_work, initialState]
  rfl


private theorem genesis_accepted : AcceptedHistory initialState :=
  .genesis tinyProfile genesisBlock genesisReceipt initialState genesis_initialized

private theorem genesis_source : SourceAcceptedHistory syntheticPrimitives initialState := by
  refine .genesis (rawAt 0) tinyProfile genesisBlock genesisReceipt initialState
    (initializeGenesis_success_origin tinyProfile genesisBlock genesisReceipt initialState genesis_initialized)
    ?_ ?_
  · simp [FaithfulBlockProjection, syntheticPrimitives, raw_zero_size, raw_zero_height,
      genesisBlock, blockAt]
  · refine ⟨True.intro, ⟨1, by decide +kernel, by decide, by decide, by decide +kernel⟩,
      rfl, rfl, rfl, rfl⟩

public structure TraceStep where
  state : State
  era : Era
  fees : Int

private def checkStep (before : State) (height : Nat) : Option TraceStep :=
  let raw := rawAt height
  let block := blockAt height
  match prepareBlock before block height with
  | .error _ => none
  | .ok prepared =>
      let receipts := receiptsFor prepared
      match finalizePrepared prepared receipts with
      | .error _ => none
      | .ok after =>
          if (raw.size == 1 && rawHeight raw == height) &&
              nativeJobsOK (nextNativeContext raw before block prepared.era) prepared.jobs receipts then
            some ⟨after, prepared.era, prepared.feeTotal⟩
          else none

public def trace : Nat → Option TraceStep
  | 0 => some ⟨initialState, .sprout, 0⟩
  | parent + 1 => (trace parent).bind fun prior => checkStep prior.state (parent + 1)

public def stateAt (height : Nat) : State :=
  ((trace height).map TraceStep.state).getD initialState

private theorem advance (before : State) (height : Nat) (step : TraceStep)
    (prior : AcceptedHistory before ∧ SourceAcceptedHistory syntheticPrimitives before)
    (checked : checkStep before height = some step) :
    AcceptedHistory step.state ∧ SourceAcceptedHistory syntheticPrimitives step.state := by
  cases preparedResult : prepareBlock before (blockAt height) height with
  | error _ => simp [checkStep, preparedResult] at checked
  | ok prepared =>
      cases finalizedResult : finalizePrepared prepared (receiptsFor prepared) with
      | error _ => simp [checkStep, preparedResult, finalizedResult] at checked
      | ok after =>
          simp only [checkStep, preparedResult, finalizedResult] at checked
          split at checked
          next valid =>
            cases checked
            simp only [Bool.and_eq_true, beq_iff_eq] at valid
            obtain ⟨⟨size, boundHeight⟩, native⟩ := valid
            have sourceStep := (acceptedStep_prepared_sound before (blockAt height) height
              prepared (receiptsFor prepared) after prior.1 preparedResult finalizedResult).1
            refine ⟨.step before (blockAt height) height prepared (receiptsFor prepared)
              after prior.1 preparedResult finalizedResult,
              .step (rawAt height) before (blockAt height) height
                (receiptsFor prepared) after prior.2 ⟨?_, prepared, sourceStep, ?_⟩⟩
            · simp [FaithfulBlockProjection, syntheticPrimitives, size, boundHeight, blockAt]
            · exact nativeJobsOK_sound _ _ _ _ native sourceStep.exactReceiptShapes
          next => contradiction

private theorem checked_history (height : Nat) (step : TraceStep) (completed : trace height = some step) :
    AcceptedHistory step.state ∧ SourceAcceptedHistory syntheticPrimitives step.state := by
  induction height generalizing step with
  | zero =>
      simp only [trace, Option.some.injEq] at completed
      cases completed
      exact ⟨genesis_accepted, genesis_source⟩
  | succ parent prior =>
      cases predecessor : trace parent with
      | none => simp [trace, predecessor, Option.bind] at completed
      | some previous =>
          exact advance previous.state (parent + 1) step (prior previous predecessor)
            (by simpa [trace, predecessor] using completed)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem trace_checked : (trace 102).isSome = true := by
  decide +kernel

private theorem nu7_history_pair :
    AcceptedHistory (stateAt 102) ∧ SourceAcceptedHistory syntheticPrimitives (stateAt 102) := by
  cases completed : trace 102 with
  | none => have := trace_checked; simp [completed] at this
  | some step => simpa [stateAt, completed] using checked_history 102 step completed

/-- The same finite trace has actual preparation/finalization successes; its
native receipt meanings remain explicitly supplied by `syntheticPrimitives`. -/
public theorem nu7_executable_history_witness : AcceptedHistory (stateAt 102) :=
  nu7_history_pair.1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- Concrete nonvacuity witness: a genesis-derived NU7 source history reaches
height 102, spends the retained height-one output only after 100 blocks, has a
positive aggregate fee, and stores a positive reserve.  The primitive domain
above is supplied and finite; it is not labelled a genuine-native execution. -/
public theorem nu7_source_history_witness :
    SourceAcceptedHistory syntheticPrimitives (stateAt 102) ∧
    (trace 102).map (fun step => (step.era, step.fees)) = some (.nu7, 2) ∧
    0 < (stateAt 102).nsmValueBalance := by
  refine ⟨nu7_history_pair.2, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 10000 in
/-- The input consumed at NU7 is the retained height-one coinbase output, and
its configured 100-block maturity is discharged by the real spend relation. -/
public theorem height_one_predecessor_mature_at_nu7 :
    (stateAt 101).utxos[heightOnePoint]? = some heightOneUtxo ∧
      SourceMature tinyConsensus 102 heightOneUtxo := by
  unfold SourceMature
  decide +kernel

/-- The principal monetary result is source-history induction, with no
prepared-success or executable-initialization premise.  The reserve remains
separate from the issued ledger, and the seed credit is explicit. -/
public theorem nu7_source_history_monetary :
    ∃ losses : List Int, losses.length = (stateAt 102).height ∧
      (∀ loss ∈ losses, 0 ≤ loss) ∧
      trackedLedgerValue (stateAt 102) + (stateAt 102).nsmValueBalance =
        scheduledTotal (sourceBlockSubsidy (stateAt 102).profile.consensus) (stateAt 102).height +
          storedNsmSeedCredit (stateAt 102).profile.consensus (stateAt 102).height - losses.sum :=
  SourceAcceptedHistory.monetary_sound syntheticPrimitives (stateAt 102) nu7_source_history_witness.1

set_option maxRecDepth 10000 in
/-- This concrete source-admitted NU7 step has no Sprout JoinSplits and retains
the Sprout coordinate.  It is not a claim about genuine-native cryptography. -/
public theorem sprout_frozen_through_nu7 :
    SourceAcceptedHistory syntheticPrimitives (stateAt 102) ∧
      (stateAt 102).sprout.valueBalance = (stateAt 101).sprout.valueBalance :=
  ⟨nu7_source_history_witness.1, by decide +kernel⟩

end Tests.HistoricalNu7SourceHistory
