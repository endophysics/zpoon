module

public import Zcash.Validation.Historical.Types
public import Zcash.Header.Historical.Exec
public import Zcash.Accounting.Historical.Exec
public import Zcash.Pools.Sapling.HistoricalExec
public import Zcash.Pools.Transparent.Historical.Exec
public import Zcash.Upgrades.HistoricalShieldedLimits

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Commitments.Historical
open Zcash.Header.Historical (expectedBitsAt medianTimePast retainHeaders)
open Zcash.Transaction.Historical (expiryHeightInRange expired)
open Zcash.Primitives.Historical

open Zcash.Pools.Orchard.Historical (actionCount balance validBundle canonicalProofLengthValid hasInputs Bundle)

def require {ε : Type} (condition : Bool) (reason : ε) : Except ε Unit :=
  if condition then .ok () else .error reason

def spendInputs (consensus : Consensus) (height : Nat) (transaction : Transaction) :
    UtxoTable → List TxInput → Except RejectReason (UtxoTable × List Output × Int × Bool)
  | table, [] => .ok (table, [], 0, false)
  | table, input :: inputs => do
      let point := input.point
      let utxo ← match table[point]? with
        | none => .error .missingUtxo
        | some entry => .ok entry
      if utxo.coinbase && utxo.originHeight + consensus.subsidy.coinbaseMaturity > height then
        .error .immatureCoinbase
      let (later, previous, total, spentCoinbase) ← spendInputs consensus height transaction (table.erase point) inputs
      let total ← match checkedAdd consensus utxo.output.value total with
        | none => .error .amount
        | some amount => .ok amount
      pure (later, utxo.output :: previous, total, spentCoinbase || utxo.coinbase)

def hasSaplingBundle (transaction : Transaction) : Bool :=
  Zcash.Pools.Sapling.hasBundle transaction.saplingSpends transaction.saplingCommitments

/-- The historical Orchard-only cross-address check; Ironwood does not supply
this predicate even when both bundles are present. -/
@[inline] def orchardCrossAddressCheck (transaction : Transaction) : Except RejectReason Unit :=
  require (transaction.orchard.all fun bundle => !bundle.enableCrossAddress) .transactionShape

def transactionChecks (consensus : Consensus) (selected : Policy) (height time : Nat)
    (transaction : Transaction) : Except RejectReason Unit := do
  require (transactionShape transaction) .transactionShape
  require (!transaction.inputs.isEmpty || shieldedInputs transaction) .transactionShape
  require (!transaction.outputs.isEmpty || shieldedOutputs transaction) .transactionShape
  require (validTransactionFormat selected.format selected.sapling.active transaction) .transactionVersion
  require (validBranch (branchId selected.era) transaction) .transactionVersion
  require (transaction.rawSize ≤ selected.format.maxBytes) .transactionShape
  require (transaction.outputs.all fun output => moneyRange consensus output.value) .amount
  require (transaction.joinSplits.all (Zcash.Pools.Sprout.validJoinSplit consensus.subsidy.maxMoney)) .amount
  require (Zcash.Pools.Sapling.validBalance consensus.subsidy.maxMoney transaction.saplingBalance
    transaction.saplingSpends transaction.saplingCommitments) .amount
  require (validBundle consensus.subsidy.maxMoney transaction.orchard &&
    validBundle consensus.subsidy.maxMoney transaction.ironwood) .amount
  orchardCrossAddressCheck transaction
  require (!selected.orchardCanonicalProofs || canonicalProofLengthValid transaction.orchard) .orchardProofLength
  require (canonicalProofLengthValid transaction.ironwood) .ironwoodProofLength
  require (!selected.orchard || (transaction.saplingSpends.length < 65536 &&
    transaction.saplingCommitments.length < 65536)) .transactionShape
  require (noDuplicates (transaction.inputs.map TxInput.point)) .duplicateInput
  require (uniqueNullifiers selected.orchard transaction) .duplicateNullifier
  require ((transactionValueOut consensus transaction).isSome && (transactionShieldedIn consensus transaction).isSome) .amount
  require (if isCoinbase transaction && selected.orchard then transaction.expiryHeight = height
    else expiryHeightInRange transaction.overwintered transaction.expiryHeight &&
      (!selected.format.enforcesExpiry || isCoinbase transaction || !expired height transaction.expiryHeight)) .timing
  require (lockTimeFinal height time transaction) .timing
  require (selected.sprout.deposits.accepts transaction.joinSplits) .amount
  require (!selected.orchardForbidden || actionCount transaction.orchard = 0) .orchardRestricted
  require (!activeAt consensus.activations.nu6_3 height || 0 ≤ balance transaction.orchard) .orchardRestricted

def addOrchardNullifiers (set : HashSet) (bundle : Option Bundle) : Except RejectReason HashSet :=
  match bundle with
  | none => .ok set
  | some b => b.actions.foldlM (fun set action =>
      if set.contains action.nullifier then .error .duplicateNullifier
      else .ok (set.insert action.nullifier action.nullifier)) set

/-- The running deltas have chain signs (opposite to Zebra's transaction
balances). Check completed transaction contributions, not intermediate
output/input arithmetic. Deferred funding does not participate in this fold. -/
@[inline] def blockPoolPrefixInRange (profile : Profile) (height : Nat)
    (transparent sprout sapling orchard ironwood : Int) : Bool :=
  !checkedChainPoolsAt profile height ||
    signedPoolAmounts profile.consensus transparent sprout sapling orchard ironwood

def applyOrdinary (state : State) (selected : Policy) (height time : Nat) (fold : Fold)
    (transaction : Transaction) : Except RejectReason Fold := do
  transactionChecks state.profile.consensus selected height time transaction
  require (!isCoinbase transaction) .coinbase
  require (knownSaplingAnchors state.sapling.anchors transaction.saplingSpends) .unknownAnchor
  require (transaction.orchard.all (fun b => state.orchard.anchors.contains b.anchor)) .unknownAnchor
  require (transaction.ironwood.all (fun b => state.ironwood.anchors.contains b.anchor)) .unknownAnchor
  let (spent, previous, transparentInputs, spentCoinbase) ← spendInputs state.profile.consensus height transaction fold.utxos transaction.inputs
  require (!(state.profile.consensus.subsidy.coinbaseMustBeShielded && spentCoinbase && !transaction.outputs.isEmpty)) .coinbase
  let shieldedIn ← match transactionShieldedIn state.profile.consensus transaction with
    | none => .error .amount
    | some amount => .ok amount
  let valueIn ← match checkedAdd state.profile.consensus transparentInputs shieldedIn with
    | none => .error .amount
    | some amount => .ok amount
  let valueOut ← match transactionValueOut state.profile.consensus transaction with
    | none => .error .amount
    | some amount => .ok amount
  require (valueOut ≤ valueIn) .conservation
  let fees := fold.fees + (valueIn - valueOut)
  require (moneyRange state.profile.consensus fees) .amount
  let sproutNullifiers ← addSproutNullifiers RejectReason.duplicateNullifier fold.sproutNullifiers transaction.joinSplits
  let saplingNullifiers ← addSaplingNullifiers RejectReason.duplicateNullifier fold.saplingNullifiers transaction.saplingSpends
  let orchardNullifiers ← addOrchardNullifiers fold.orchardNullifiers transaction.orchard
  let ironwoodNullifiers ← addOrchardNullifiers fold.ironwoodNullifiers transaction.ironwood
  let (utxos, added) := addOutputs transaction height false 0 spent 0 transaction.outputs
    (by simpa using transaction.outputsBounded)
  let transparentDelta := fold.transparentValueDelta + (added - transparentInputs)
  let sproutDelta := fold.sproutValueDelta + sproutDelta transaction.joinSplits
  let saplingDelta := fold.saplingValueDelta - transaction.saplingBalance
  let orchardDelta := fold.orchardValueDelta - balance transaction.orchard
  let ironwoodDelta := fold.ironwoodValueDelta - balance transaction.ironwood
  require (blockPoolPrefixInRange state.profile height transparentDelta sproutDelta saplingDelta
    orchardDelta ironwoodDelta) .amount
  pure {
    utxos
    sproutNullifiers
    saplingNullifiers
    contextsRev := previous :: fold.contextsRev
    fees
    sproutValueDelta := sproutDelta
    saplingValueDelta := saplingDelta
    transparentValueDelta := transparentDelta
    orchardNullifiers
    orchardValueDelta := orchardDelta
    ironwoodNullifiers
    ironwoodValueDelta := ironwoodDelta
  }

def applyOrdinaries (state : State) (selected : Policy) (height time : Nat) : Fold → List Transaction → Except RejectReason Fold
  | fold, [] => .ok fold
  | fold, transaction :: transactions => do
      let fold ← applyOrdinary state selected height time fold transaction
      applyOrdinaries state selected height time fold transactions

def headerChecks (state : State) (block : Block) (receivedAt : Nat) : Except RuleError Unit := do
  let consensus := state.profile.consensus
  let height := state.height + 1
  let median := medianTimePast state.headers
  require (block.parentHash = state.tip) (.rejected .prepare .parent)
  require (block.version ≥ 4) (.rejected .prepare .headerVersion)
  require (block.time < 2 ^ 32 && median < block.time) (.rejected .prepare .headerTime)
  let mtpFuture := match consensus.exceptions.mtpFutureFirstHeight with
    | none => true
    | some first => height < first || block.time ≤ median + consensus.exceptions.mtpFutureSeconds
  require mtpFuture (.rejected .prepare .headerTime)
  require (block.time ≤ receivedAt + consensus.exceptions.localFutureSeconds) .localFuture
  require (Zcash.Header.Compact.canonicalBits block.nBits) (.rejected .prepare .difficulty)
  require (expectedBitsAt consensus state.height state.headers block.time = some block.nBits)
    (.rejected .prepare .difficulty)

def anchorTreesFor (state : State) (joinsplits : List Zcash.Pools.Sprout.JoinSplit) : List SproutAnchorTree :=
  joinsplits.foldl (init := []) fun trees joinSplit =>
    match state.sprout.anchors[joinSplit.anchor]? with
    | none => trees
    | some tree =>
      let entry : SproutAnchorTree := { root := tree.root, frontier := tree.frontier }
      if trees.contains entry then trees else trees ++ [entry]

def baseJob (state : State) (block : Block) (kind : JobKind) (txIndex joinSplitIndex : Nat)
    (previous : List Output) (sproutFrontier saplingFrontier : ByteArray)
    (trees : List SproutAnchorTree) (history : Option History) : Job :=
  { kind
    height := state.height + 1
    parentHash := state.tip
    blockHash := block.hash
    rawSha256 := block.rawSha256
    profileSha256 := state.profile.profileSha256
    txIndex
    joinSplitIndex
    previousOutputs := previous
    sproutFrontier
    saplingFrontier
    sproutAnchorTrees := trees
    history
  }

def joinSplitProofJobs (state : State) (block : Block) (proof : Zcash.Pools.Sprout.ProofRevision) (txIndex : Nat) :
    Nat → List Zcash.Pools.Sprout.JoinSplit → List Job
  | _, [] => []
  | index, _ :: joinsplits =>
      let kind := match proof with | .phgr => .phgr | .groth16 => .sproutGroth16
      baseJob state block kind txIndex index [] ByteArray.empty ByteArray.empty [] none ::
        joinSplitProofJobs state block proof txIndex (index + 1) joinsplits

def joinSplitJobs (state : State) (block : Block) (proof : Zcash.Pools.Sprout.ProofRevision) (txIndex : Nat)
    (transaction : Transaction) : List Job :=
  match transaction.joinSplits with
  | [] => []
  | joinsplits =>
      baseJob state block .joinSplitSignature txIndex 0 [] ByteArray.empty ByteArray.empty [] none ::
        joinSplitProofJobs state block proof txIndex 0 joinsplits

def transactionJobs (state : State) (block : Block) (selected : Policy) :
    List (List Output) → Nat → List Transaction → List Job
  | _, _, [] => []
  | contexts, index, transaction :: transactions =>
      let previous := contexts.headD []
      let scripts := baseJob state block .scripts index 0 previous ByteArray.empty ByteArray.empty [] none
      let joinsplits := joinSplitJobs state block selected.sprout.proof index transaction
      let sapling := if hasSaplingBundle transaction then
        [baseJob state block .sapling index 0 (if transaction.usesModernAuthorization then previous else [])
          ByteArray.empty ByteArray.empty [] none] else []
      let orchard := if transaction.orchard.isSome then
        [baseJob state block .orchardVerify index 0 previous ByteArray.empty ByteArray.empty [] none] else []
      let ironwood := if transaction.ironwood.isSome then
        [baseJob state block .ironwoodVerify index 0 previous ByteArray.empty ByteArray.empty [] none] else []
      let recovery := if selected.sapling.coinbaseNotes && isCoinbase transaction &&
          hasSaplingBundle transaction then
        [baseJob state block .coinbaseRecovery index 0 [] ByteArray.empty ByteArray.empty [] none] else []
      let orchardRecovery := if isCoinbase transaction && transaction.orchard.isSome then
        [baseJob state block .orchardCoinbaseRecovery index 0 [] ByteArray.empty ByteArray.empty [] none] else []
      let ironwoodRecovery := if isCoinbase transaction && transaction.ironwood.isSome then
        [baseJob state block .ironwoodCoinbaseRecovery index 0 [] ByteArray.empty ByteArray.empty [] none] else []
      scripts :: joinsplits ++ sapling ++ orchard ++ ironwood ++ recovery ++ orchardRecovery ++ ironwoodRecovery ++
        transactionJobs state block selected (contexts.drop 1) (index + 1) transactions

def allJoinSplits (transactions : List Transaction) : List (Nat × Nat × Zcash.Pools.Sprout.JoinSplit) :=
  let rec forTransaction (txIndex : Nat) : Nat → List Zcash.Pools.Sprout.JoinSplit → List (Nat × Nat × Zcash.Pools.Sprout.JoinSplit)
    | _, [] => []
    | jsIndex, joinSplit :: rest => (txIndex, jsIndex, joinSplit) :: forTransaction txIndex (jsIndex + 1) rest
  let rec go : Nat → List Transaction → List (Nat × Nat × Zcash.Pools.Sprout.JoinSplit)
    | _, [] => []
    | txIndex, transaction :: rest => forTransaction txIndex 0 transaction.joinSplits ++ go (txIndex + 1) rest
  go 0 transactions

/-- Every transaction gets a script job; each Zcash.Pools.Sprout.JoinSplit-bearing transaction gets
one authorization job and every actual Zcash.Pools.Sprout.JoinSplit gets its era-specific proof
job. One trace job carries the ordered intra-transaction anchor append trace. -/
def buildJobs (state : State) (block : Block) (selected : Policy)
    (contexts : List (List Output)) : List Job :=
  let header := baseJob state block .header 0 0 [] ByteArray.empty ByteArray.empty [] none
  let trace := if (allJoinSplits block.transactions).isEmpty then [] else
    [baseJob state block .sproutAnchorTrace 0 0 [] state.sprout.current.frontier ByteArray.empty
      (anchorTreesFor state ((allJoinSplits block.transactions).map (fun (_, _, js) => js))) none]
  let sproutAppend := baseJob state block .sproutAppend 0 0 [] state.sprout.current.frontier ByteArray.empty [] none
  let saplingAppend := if selected.sapling.active then
    [baseJob state block .saplingAppend 0 0 [] ByteArray.empty state.sapling.current.frontier [] none] else []
  let orchard := if selected.orchard then
    [{ baseJob state block .orchardAppend 0 0 [] ByteArray.empty ByteArray.empty [] none with
      orchardFrontier := state.orchard.current.frontier }] else []
  let ironwood := if selected.ironwood then
    [{ baseJob state block .ironwoodAppend 0 0 [] ByteArray.empty ByteArray.empty [] none with
      ironwoodFrontier := state.ironwood.current.frontier }] else []
  let commitment := if selected.headerRoot = .historyAndAuthorization then
    [baseJob state block .historyAuthCommitment 0 0 [] ByteArray.empty ByteArray.empty [] state.history] else []
  let history := if selected.history.required then
    let input := if selected.history.reset then none else state.history
    [{ baseJob state block .historyAppend 0 0 [] ByteArray.empty state.sapling.current.frontier [] input with
      orchardFrontier := if selected.orchard then state.orchard.current.frontier else ByteArray.empty
      ironwoodFrontier := if selected.ironwood then state.ironwood.current.frontier else ByteArray.empty }] else []
  header :: transactionJobs state block selected contexts 0 block.transactions ++ trace ++ [sproutAppend] ++
    saplingAppend ++ orchard ++ ironwood ++ commitment ++ history

/-- The starting ordinary fold after coinbase insertion and the pool's
nullifier checks. Callers perform validation before constructing this record. -/
def ordinaryFoldAfterCoinbase (state : State) (coinbase : Transaction)
    (utxos : UtxoTable) (added : Int) (orchardNullifiers ironwoodNullifiers : HashSet) : Fold :=
  { utxos
    sproutNullifiers := state.sprout.nullifiers
    saplingNullifiers := state.sapling.nullifiers
    contextsRev := [[]]
    fees := 0
    sproutValueDelta := 0
    saplingValueDelta := -coinbase.saplingBalance
    transparentValueDelta := added
    orchardNullifiers
    orchardValueDelta := -balance coinbase.orchard
    ironwoodNullifiers
    ironwoodValueDelta := -balance coinbase.ironwood }

/-- Preparation is entirely pure and does not mutate `state`; append roots and
cryptographic validity remain explicit per-job provider premises in finalization. -/
def prepareBlock (state : State) (block : Block) (receivedAt : Nat) : Except RuleError Prepared :=
  let height := state.height + 1
  match selectAt state.profile.consensus ⟨⟨state.height⟩, height⟩ with
  | .invalidDeployment => .error (.unsupported .invalidActivationPlan)
  | .unresolvedCandidate => .error (.unsupported .unresolvedCandidate)
  | .unsupportedNu7 => .error (.unsupported .nu7)
  | .unsupportedNu8 => .error (.unsupported .nu8)
  | .selected selected => do
    require (block.rawSize ≤ Zcash.Types.maxBlockBytes && !block.transactions.isEmpty &&
      block.transactions.length ≤ Zcash.Types.maxBlockBytes && noDuplicates (block.transactions.map Transaction.hash))
      (.rejected .prepare .blockShape)
    require (selected.era != .nu7 || checkNu7ShieldedBudget block.transactions)
      (.rejected .prepare .shieldedBudget)
    let _ ← headerChecks state block receivedAt
    require (noBip30Overwrite state.utxos block.transactions) (.rejected .prepare .bip30)
    match block.transactions with
    | [] => .error (.rejected .prepare .blockShape)
    | coinbase :: ordinary =>
        let _ ← (transactionChecks state.profile.consensus selected height block.time coinbase).mapError (RuleError.rejected .prepare)
        require (coinbaseShape coinbase) (.rejected .prepare .coinbase)
        require (bip34 height coinbase) (.rejected .prepare .bip34)
        require (coinbase.joinSplits.isEmpty && coinbase.saplingSpends.isEmpty) (.rejected .prepare .coinbase)
        require (!hasInputs coinbase.orchard && (!selected.ironwood || coinbase.orchard.isNone) &&
          coinbase.ironwood.all (fun bundle => !bundle.enableSpends)) (.rejected .prepare .coinbase)
        require (selected.sapling.coinbaseNotes || !hasSaplingBundle coinbase) (.rejected .prepare .coinbase)
        require (founderSatisfied selected.rewards state.profile.consensus.subsidy height coinbase) (.rejected .prepare .founders)
        let orchardNullifiers ← (addOrchardNullifiers state.orchard.nullifiers coinbase.orchard).mapError (RuleError.rejected .prepare)
        require (coinbase.orchard.all (fun b => state.orchard.anchors.contains b.anchor))
          (.rejected .prepare .unknownAnchor)
        let ironwoodNullifiers ← (addOrchardNullifiers state.ironwood.nullifiers coinbase.ironwood).mapError (RuleError.rejected .prepare)
        require (coinbase.ironwood.all (fun b => state.ironwood.anchors.contains b.anchor))
          (.rejected .prepare .unknownAnchor)
        let (coinbaseUtxos, coinbaseAdded) := addOutputs coinbase height true 0 state.utxos 0 coinbase.outputs
          (by simpa using coinbase.outputsBounded)
        let start := ordinaryFoldAfterCoinbase state coinbase coinbaseUtxos coinbaseAdded
          orchardNullifiers ironwoodNullifiers
        require (blockPoolPrefixInRange state.profile height start.transparentValueDelta
          start.sproutValueDelta start.saplingValueDelta start.orchardValueDelta start.ironwoodValueDelta)
          (.rejected .prepare .amount)
        let folded ← (applyOrdinaries state selected height block.time start ordinary).mapError (RuleError.rejected .prepare)
        let coinbaseValue ← match coinbaseOutputValue state.profile.consensus coinbase with
          | none => .error (.rejected .prepare .amount)
          | some value => .ok value
        let checked ← match checkedCoinbaseClaimAndDelta selected.rewards state.profile.consensus height
            coinbaseValue folded.fees state.nsmValueBalance with
          | none => .error (.rejected .prepare .amount)
          | some result => .ok result
        require checked.claim (.rejected .prepare .subsidy)
        let orchardCommitments := block.transactions.foldl (init := 0) fun count tx => count + actionCount tx.orchard
        require (!selected.orchard || state.orchard.current.leafCount + orchardCommitments ≤ 2^32)
          (.rejected .prepare .amount)
        let ironwoodCommitments := block.transactions.foldl (init := 0) fun count tx => count + actionCount tx.ironwood
        require (!selected.ironwood || state.ironwood.current.leafCount + ironwoodCommitments ≤ 2^32)
          (.rejected .prepare .amount)
        let contexts := folded.contextsRev.reverse
        pure {
          block
          before := state
          era := selected.era
          candidateUtxos := folded.utxos
          candidateSproutNullifiers := folded.sproutNullifiers
          candidateSaplingNullifiers := folded.saplingNullifiers
          scriptContexts := contexts
          feeTotal := folded.fees
          deferredNetChange := checked.deferredNetChange
          totalSubsidy := checked.totalSubsidy
          nextNsmValueBalance := checked.nextNsmValueBalance
          sproutDelta := folded.sproutValueDelta
          saplingDelta := folded.saplingValueDelta
          transparentDelta := folded.transparentValueDelta
          sproutCommitments := (allJoinSplits block.transactions).length * 2
          saplingCommitments := block.transactions.foldl (init := 0) fun total transaction => total + transaction.saplingCommitments.length
          jobs := buildJobs state block selected contexts
          candidateOrchardNullifiers := folded.orchardNullifiers
          orchardDelta := folded.orchardValueDelta
          orchardCommitments
          candidateIronwoodNullifiers := folded.ironwoodNullifiers
          ironwoodDelta := folded.ironwoodValueDelta
          ironwoodCommitments
        }

def noModernTrees (receipt : Receipt) : Bool :=
  receipt.orchardRoot.isNone && receipt.orchardFrontier.isNone && receipt.blockCommitment.isNone &&
    receipt.ironwoodRoot.isNone && receipt.ironwoodFrontier.isNone

def emptyReceiptData (receipt : Receipt) : Bool :=
  receipt.merkleRoot.isNone && !receipt.mutated && receipt.sproutRoot.isNone && receipt.sproutFrontier.isNone &&
    receipt.saplingRoot.isNone && receipt.saplingFrontier.isNone && receipt.anchorTrace.isEmpty && receipt.history.isNone &&
      receipt.recoveredOutputs.isEmpty && receipt.proofs = 0 && receipt.spendSignatures = 0 && receipt.bindingSignatures = 0

def noTreeResult (receipt : Receipt) : Bool :=
  receipt.merkleRoot.isNone && !receipt.mutated && receipt.sproutRoot.isNone && receipt.sproutFrontier.isNone &&
    receipt.saplingRoot.isNone && receipt.saplingFrontier.isNone && receipt.anchorTrace.isEmpty && receipt.history.isNone &&
      receipt.recoveredOutputs.isEmpty

def zeroCryptoCounts (receipt : Receipt) : Bool :=
  receipt.proofs = 0 && receipt.spendSignatures = 0 && receipt.bindingSignatures = 0

def consecutiveRecoveredIndices : Nat → List RecoveredOutput → Bool
  | _, [] => true
  | index, output :: outputs => output.outputIndex = index && consecutiveRecoveredIndices (index + 1) outputs

def actionSignatureData (receipt : Receipt) : Bool :=
  receipt.sigops = 0 && receipt.proofs = 0 && receipt.bindingSignatures = 1 &&
    receipt.saplingAuthorization.isNone && receipt.saplingV4Authorization.isNone &&
    receipt.sproutProof.isNone && receipt.sproutSignature.isNone &&
    receipt.ironwoodRecovery.isEmpty && receipt.saplingRecovery.isEmpty &&
    receipt.scriptExecution.isNone

def successfulReceiptFor (prepared : Prepared) (job : Job) (receipt : Receipt) : Bool :=
  receipt.job = job && receipt.ok && receipt.code = .ok &&
    (match job.kind with
      | .orchardAppend | .ironwoodAppend | .historyAuthCommitment => true
      | _ => noModernTrees receipt) &&
    match job.kind with
    | .header => receipt.merkleRoot = some prepared.block.merkleRoot && !receipt.mutated &&
        receipt.sproutRoot.isNone && receipt.sproutFrontier.isNone && receipt.saplingRoot.isNone && receipt.saplingFrontier.isNone &&
          receipt.anchorTrace.isEmpty && receipt.history.isNone && receipt.recoveredOutputs.isEmpty && zeroCryptoCounts receipt
    | .scripts => emptyReceiptData receipt
    | .joinSplitSignature => noTreeResult receipt && zeroCryptoCounts receipt
    | .phgr | .sproutGroth16 => noTreeResult receipt && receipt.proofs = 1 &&
        receipt.spendSignatures = 0 && receipt.bindingSignatures = 0
    | .sapling =>
        noTreeResult receipt &&
          match prepared.block.transactions[job.txIndex]? with
          | none => false
          | some transaction => receipt.proofs = transaction.saplingSpends.length + transaction.saplingCommitments.length &&
              receipt.spendSignatures = transaction.saplingSpends.length && receipt.bindingSignatures = 1
    | .sproutAnchorTrace => receipt.merkleRoot.isNone && !receipt.mutated && receipt.sproutRoot.isNone &&
        receipt.sproutFrontier.isNone && receipt.saplingRoot.isNone && receipt.saplingFrontier.isNone &&
          receipt.history.isNone && receipt.recoveredOutputs.isEmpty && zeroCryptoCounts receipt
    | .sproutAppend => receipt.merkleRoot.isNone && !receipt.mutated && receipt.sproutRoot.isSome && receipt.sproutFrontier.isSome &&
        receipt.saplingRoot.isNone && receipt.saplingFrontier.isNone && receipt.anchorTrace.isEmpty && receipt.history.isNone &&
          receipt.recoveredOutputs.isEmpty && zeroCryptoCounts receipt
    | .saplingAppend => receipt.merkleRoot.isNone && !receipt.mutated && receipt.sproutRoot.isNone && receipt.sproutFrontier.isNone &&
        receipt.saplingRoot.isSome && receipt.saplingFrontier.isSome && receipt.anchorTrace.isEmpty && receipt.history.isNone &&
          receipt.recoveredOutputs.isEmpty && zeroCryptoCounts receipt
    | .historyAppend => receipt.merkleRoot.isNone && !receipt.mutated && receipt.sproutRoot.isNone && receipt.sproutFrontier.isNone &&
        receipt.saplingRoot.isNone && receipt.saplingFrontier.isNone && receipt.anchorTrace.isEmpty && receipt.history.isSome &&
          receipt.recoveredOutputs.isEmpty && zeroCryptoCounts receipt
    | .coinbaseRecovery | .orchardCoinbaseRecovery | .ironwoodCoinbaseRecovery =>
        receipt.merkleRoot.isNone && !receipt.mutated && receipt.sproutRoot.isNone && receipt.sproutFrontier.isNone &&
          receipt.saplingRoot.isNone && receipt.saplingFrontier.isNone && receipt.anchorTrace.isEmpty && receipt.history.isNone &&
          zeroCryptoCounts receipt &&
            match prepared.block.transactions[job.txIndex]? with
            | none => false
            | some transaction =>
                let count := match job.kind with
                  | .coinbaseRecovery => transaction.saplingCommitments.length
                  | .ironwoodCoinbaseRecovery => actionCount transaction.ironwood
                  | _ => actionCount transaction.orchard
                receipt.recoveredOutputs.length = count &&
                consecutiveRecoveredIndices 0 receipt.recoveredOutputs &&
                receipt.recoveredOutputs.all (fun output => output.recipient.size = 43 &&
                  0 ≤ output.value && output.value < 2 ^ 64 && output.plaintextVersion < 256)
    | .orchardVerify | .ironwoodVerify =>
        noTreeResult receipt &&
          match prepared.block.transactions[job.txIndex]?.bind
              (if job.kind = .ironwoodVerify then Transaction.ironwood else Transaction.orchard) with
          | none => false
          | some bundle => receipt.proofs = 1 && receipt.spendSignatures = bundle.actions.length &&
              receipt.bindingSignatures = 1
    | .orchardSignatures | .ironwoodSignatures =>
        noTreeResult receipt && actionSignatureData receipt &&
          match prepared.block.transactions[job.txIndex]?.bind
              (if job.kind = .ironwoodSignatures then Transaction.ironwood else Transaction.orchard) with
          | none => false
          | some bundle => receipt.spendSignatures = bundle.actions.length
    | .orchardAppend =>
        noTreeResult receipt && receipt.orchardRoot.isSome && receipt.orchardFrontier.isSome &&
          receipt.blockCommitment.isNone && receipt.ironwoodRoot.isNone && receipt.ironwoodFrontier.isNone &&
          zeroCryptoCounts receipt
    | .ironwoodAppend =>
        noTreeResult receipt && receipt.ironwoodRoot.isSome && receipt.ironwoodFrontier.isSome &&
          receipt.blockCommitment.isNone && receipt.orchardRoot.isNone && receipt.orchardFrontier.isNone &&
          zeroCryptoCounts receipt
    | .historyAuthCommitment =>
        noTreeResult receipt && receipt.orchardRoot.isNone && receipt.orchardFrontier.isNone &&
          receipt.ironwoodRoot.isNone && receipt.ironwoodFrontier.isNone &&
          receipt.blockCommitment.isSome && zeroCryptoCounts receipt

def failedReceiptFor (job : Job) (receipt : Receipt) : Bool :=
  receipt.job = job && !receipt.ok &&
    match job.kind with
    | .header => receipt.code = .equihash || receipt.code = .proofOfWork || receipt.code = .merkle || receipt.code = .mutated
    | .scripts => receipt.code = .script
    | .joinSplitSignature => receipt.code = .joinSplitSignature
    | .phgr => receipt.code = .phgr
    | .sproutGroth16 => receipt.code = .sproutGroth16
    | .sapling => receipt.code = .sapling
    | .coinbaseRecovery | .orchardCoinbaseRecovery | .ironwoodCoinbaseRecovery => receipt.code = .coinbaseRecovery
    | .sproutAnchorTrace => receipt.code = .sproutAnchor
    | .historyAppend => receipt.code = .historyRoot
    | .orchardVerify => receipt.code = .orchard || receipt.code = .orchardProofLength
    | .ironwoodVerify => receipt.code = .ironwood || receipt.code = .ironwoodProofLength
    | .orchardSignatures => receipt.code = .orchard
    | .ironwoodSignatures => receipt.code = .ironwood
    | .sproutAppend | .saplingAppend | .orchardAppend | .ironwoodAppend | .historyAuthCommitment => false

def exactFailedPrefix (prepared : Prepared) : List Job → List Receipt → Bool
  | [], _ => false
  | _, [] => false
  | job :: _, [receipt] => failedReceiptFor job receipt
  | job :: jobs, receipt :: receipts =>
      successfulReceiptFor prepared job receipt && exactFailedPrefix prepared jobs receipts


def expectedHistory (prepared : Prepared) (history : History) : Bool :=
  prepared.effective.history.accepts prepared.before.history history

def expectedCommitment (prepared : Prepared) (saplingRoot : Hash32) (combined : Option Hash32 := none) : Bool :=
  prepared.effective.headerRoot.accepts prepared.block.commitment saplingRoot prepared.before.history combined

def checkTrace (state : State) : List (Nat × Nat × Zcash.Pools.Sprout.JoinSplit) → List AnchorTrace → Except RejectReason Unit
  | triples, traces =>
    let rec go (currentTx : Option Nat) (intermediates : Std.TreeMap Hash32 TreeState compare) :
        List (Nat × Nat × Zcash.Pools.Sprout.JoinSplit) → List AnchorTrace → Except RejectReason Unit
      | [], [] => .ok ()
      | [], _ :: _ => .error .receipt
      | (txIndex, _, joinSplit) :: _, [] =>
          let intermediates : Std.TreeMap Hash32 TreeState compare := if currentTx = some txIndex then intermediates else ∅
          match intermediates[joinSplit.anchor]? with
          | some _ => .error .receipt
          | none => match state.sprout.anchors[joinSplit.anchor]? with
            | some _ => .error .receipt
            | none => .error .unknownAnchor
      | (txIndex, jsIndex, joinSplit) :: rest, trace :: traceRest =>
          if trace.txIndex != txIndex || trace.joinSplitIndex != jsIndex || trace.inputRoot != joinSplit.anchor then .error .receipt
          else
            let intermediates : Std.TreeMap Hash32 TreeState compare := if currentTx = some txIndex then intermediates else ∅
            let input := match intermediates[trace.inputRoot]? with
              | some tree => some tree
              | none => state.sprout.anchors[trace.inputRoot]?
            match input with
            | none => .error .unknownAnchor
            | some tree =>
              if tree.frontier != trace.inputFrontier then .error .receipt
              else go (some txIndex) (intermediates.insert trace.outputRoot {
                root := trace.outputRoot
                frontier := trace.outputFrontier
                leafCount := tree.leafCount + 2
              }) rest traceRest
    go none ∅ triples traces


def recoveredOutputsWellFormed (consensus : Consensus) (plaintextVersion : Nat) (outputs : List RecoveredOutput) : Bool :=
  outputs.all (fun output => moneyRange consensus output.value &&
    output.plaintextVersion = plaintextVersion)

def completeReceipts (prepared : Prepared) : List Job → List Receipt → Nat →
    Except RejectReason Completion
  | [], [], sigops =>
      .ok {
        sigops
        sprout := prepared.before.sprout.current
        sapling := prepared.before.sapling.current
        trace := []
        history := none
        recovered := []
        orchard := prepared.before.orchard.current
        ironwood := prepared.before.ironwood.current
      }
  | [], _ :: _, _ => .error .receipt
  | _ :: _, [], _ => .error .receipt
  | job :: jobs, receipt :: receipts, sigops => do
      if !successfulReceiptFor prepared job receipt then .error .receipt
      let sigops := sigops + receipt.sigops
      match job.kind with
      | .sproutAppend =>
          match receipt.sproutRoot, receipt.sproutFrontier with
          | some root, some frontier =>
              completeReceipts prepared jobs receipts sigops |>.map fun completion =>
                { completion with sprout := {
                  root
                  frontier
                  leafCount := prepared.before.sprout.current.leafCount + prepared.sproutCommitments
                } }
          | _, _ => .error .receipt
      | .saplingAppend =>
          match receipt.saplingRoot, receipt.saplingFrontier with
          | some root, some frontier =>
              completeReceipts prepared jobs receipts sigops |>.map fun completion =>
                { completion with sapling := {
                  root
                  frontier
                  leafCount := prepared.before.sapling.current.leafCount + prepared.saplingCommitments
                } }
          | _, _ => .error .receipt
      | .orchardAppend =>
          match receipt.orchardRoot, receipt.orchardFrontier with
          | some root, some frontier =>
              completeReceipts prepared jobs receipts sigops |>.map fun completion =>
                { completion with orchard := {
                  root
                  frontier
                  leafCount := prepared.before.orchard.current.leafCount + prepared.orchardCommitments
                } }
          | _, _ => .error .receipt
      | .ironwoodAppend =>
          match receipt.ironwoodRoot, receipt.ironwoodFrontier with
          | some root, some frontier =>
              completeReceipts prepared jobs receipts sigops |>.map fun completion =>
                { completion with ironwood := {
                  root
                  frontier
                  leafCount := prepared.before.ironwood.current.leafCount + prepared.ironwoodCommitments
                } }
          | _, _ => .error .receipt
      | .historyAuthCommitment =>
          completeReceipts prepared jobs receipts sigops |>.map fun completion =>
            { completion with blockCommitment := receipt.blockCommitment }
      | .orchardCoinbaseRecovery =>
          completeReceipts prepared jobs receipts sigops |>.map fun completion =>
            { completion with orchardRecovered := receipt.recoveredOutputs }
      | .ironwoodCoinbaseRecovery =>
          completeReceipts prepared jobs receipts sigops |>.map fun completion =>
            { completion with ironwoodRecovered := receipt.recoveredOutputs }
      | .sproutAnchorTrace =>
          completeReceipts prepared jobs receipts sigops |>.map fun completion => { completion with trace := receipt.anchorTrace }
      | .historyAppend =>
          match receipt.history with
          | some history => completeReceipts prepared jobs receipts sigops |>.map fun completion => { completion with history := some history }
          | none => .error .receipt
      | .coinbaseRecovery =>
          completeReceipts prepared jobs receipts sigops |>.map fun completion => { completion with recovered := receipt.recoveredOutputs }
      | _ => completeReceipts prepared jobs receipts sigops

def sproutCompletionChecks (prepared : Prepared) (completion : Completion) : Except RejectReason Unit :=
  if prepared.sproutCommitments = 0 then
    require (completion.sprout.root = prepared.before.sprout.current.root &&
      completion.sprout.frontier = prepared.before.sprout.current.frontier) .receipt
  else checkTrace prepared.before (allJoinSplits prepared.block.transactions) completion.trace

def completedHistory (prepared : Prepared) (completion : Completion) : Except RejectReason (Option History) :=
  if prepared.effective.history.required then
    match completion.history with
    | none => .error .history
    | some result => if expectedHistory prepared result then .ok (some result) else .error .history
  else do
    require completion.history.isNone .receipt
    pure none

def completionCoinbase (prepared : Prepared) : Except RejectReason Transaction :=
  match prepared.block.transactions.head? with
  | none => .error .coinbase
  | some transaction => .ok transaction

def turnstileChecks (prepared : Prepared) (nextSproutBalance nextSaplingBalance : Int) : Except RejectReason Unit :=
  if prepared.before.profile.consensus.exceptions.zip209Enabled then do
    require (nextSaplingBalance ≥ 0) .amount
    match prepared.before.profile.consensus.exceptions.sproutBalanceCheckpoint with
    | some checkpoint =>
        if checkpoint.height = prepared.before.height + 1 then
          require (checkpoint.blockHash = prepared.block.hash && checkpoint.value = nextSproutBalance) .amount
        else if checkpoint.height < prepared.before.height + 1 then require (nextSproutBalance ≥ 0) .amount
        else pure ()
    | none => require (nextSproutBalance ≥ 0) .amount
  else .ok ()

def acceptPrepared (prepared : Prepared) (completion : Completion) : Except RejectReason State := do
  let before := prepared.before
  let height := before.height + 1
  require (completion.sigops ≤ Zcash.Types.maxBlockSigops) .sigops
  sproutCompletionChecks prepared completion
  require (if prepared.saplingCommitments = 0 then
    completion.sapling.root = before.sapling.current.root && completion.sapling.frontier = before.sapling.current.frontier else true) .receipt
  require (if prepared.orchardCommitments = 0 then completion.orchard = before.orchard.current else true) .receipt
  require (completion.orchard.leafCount = before.orchard.current.leafCount + prepared.orchardCommitments) .receipt
  require (if prepared.ironwoodCommitments = 0 then completion.ironwood = before.ironwood.current else true) .receipt
  require (completion.ironwood.leafCount = before.ironwood.current.leafCount + prepared.ironwoodCommitments) .receipt
  require (expectedCommitment prepared completion.sapling.root completion.blockCommitment) .commitment
  let history ← completedHistory prepared completion
  let coinbase ← completionCoinbase prepared
  require (recoveredOutputsWellFormed before.profile.consensus prepared.effective.sapling.plaintextVersion completion.recovered) .coinbase
  require (recoveredOutputsWellFormed before.profile.consensus 2 completion.orchardRecovered) .coinbase
  require (recoveredOutputsWellFormed before.profile.consensus 3 completion.ironwoodRecovered) .coinbase
  require (fundingSatisfied prepared.effective.rewards before.profile.consensus height prepared.totalSubsidy
    coinbase completion.recovered) .funding
  let nextSproutBalance := before.sprout.valueBalance + prepared.sproutDelta
  let nextSaplingBalance := before.sapling.valueBalance + prepared.saplingDelta
  turnstileChecks prepared nextSproutBalance nextSaplingBalance
  let nextOrchardBalance := before.orchard.valueBalance + prepared.orchardDelta
  require (moneyRange before.profile.consensus nextOrchardBalance) .amount
  let nextIronwoodBalance := before.ironwood.valueBalance + prepared.ironwoodDelta
  require (moneyRange before.profile.consensus nextIronwoodBalance) .amount
  let nextDeferredBalance := before.deferredValueBalance + prepared.deferredNetChange
  require (moneyRange before.profile.consensus nextDeferredBalance) .amount
  require (moneyRange before.profile.consensus prepared.nextNsmValueBalance) .amount
  let nextTransparentBalance := before.transparentValueBalance + prepared.transparentDelta
  -- Zebra checks nonnegative installed coordinates before summing. Deferred
  -- funding is installed once and does not participate in the transaction fold.
  require (!checkedChainPoolsAt before.profile height ||
    (moneyRange before.profile.consensus nextTransparentBalance &&
      moneyRange before.profile.consensus nextSproutBalance &&
      moneyRange before.profile.consensus nextSaplingBalance &&
      nextTransparentBalance + nextSproutBalance + nextSaplingBalance + nextOrchardBalance +
        nextIronwoodBalance + nextDeferredBalance ≤ before.profile.consensus.subsidy.maxMoney)) .amount
  pure {
    profile := before.profile
    height
    tip := prepared.block.hash
    chainWork := before.chainWork + (workFor prepared.block.nBits).getD 0
    headers := retainHeaders before.headers {
      hash := prepared.block.hash
      time := prepared.block.time
      nBits := prepared.block.nBits
      work := (workFor prepared.block.nBits).getD 0
    }
    utxos := prepared.candidateUtxos
    sprout := {
      current := completion.sprout
      anchors := before.sprout.anchors.insert completion.sprout.root completion.sprout
      nullifiers := prepared.candidateSproutNullifiers
      valueBalance := nextSproutBalance
    }
    sapling := {
      active := prepared.effective.sapling.active
      current := completion.sapling
      anchors := before.sapling.anchors.insert completion.sapling.root completion.sapling.root
      nullifiers := prepared.candidateSaplingNullifiers
      valueBalance := nextSaplingBalance
    }
    orchard := if prepared.effective.orchard then {
      active := true
      current := completion.orchard
      anchors := before.orchard.anchors.insert completion.orchard.root completion.orchard.root
      nullifiers := prepared.candidateOrchardNullifiers
      valueBalance := nextOrchardBalance
    } else before.orchard
    ironwood := if prepared.effective.ironwood then {
      active := true
      current := completion.ironwood
      anchors := before.ironwood.anchors.insert completion.ironwood.root completion.ironwood.root
      nullifiers := prepared.candidateIronwoodNullifiers
      valueBalance := nextIronwoodBalance
    } else before.ironwood
    history
    transparentValueBalance := nextTransparentBalance
    deferredValueBalance := nextDeferredBalance
    nsmValueBalance := prepared.nextNsmValueBalance
    «prefix» := before.prefix.insert height { height, blockHash := prepared.block.hash, rawSha256 := prepared.block.rawSha256 }
  }

def genesisJob (profile : Profile) (block : Block) : Job :=
  { kind := .header, height := 0, parentHash := Hash32.zero, blockHash := block.hash, rawSha256 := block.rawSha256,
    profileSha256 := profile.profileSha256, txIndex := 0, joinSplitIndex := 0, previousOutputs := [],
    sproutFrontier := ByteArray.empty, saplingFrontier := ByteArray.empty, sproutAnchorTrees := [], history := none }

def validGenesisReceipt (profile : Profile) (block : Block) (receipt : Receipt) : Bool :=
  receipt.job = genesisJob profile block && receipt.ok && receipt.code = .ok && receipt.merkleRoot = some block.merkleRoot &&
    !receipt.mutated && receipt.sproutRoot.isNone && receipt.sproutFrontier.isNone && receipt.saplingRoot.isNone && receipt.saplingFrontier.isNone &&
      receipt.anchorTrace.isEmpty && receipt.history.isNone && receipt.recoveredOutputs.isEmpty &&
        zeroCryptoCounts receipt && noModernTrees receipt && receipt.sigops ≤ Zcash.Types.maxBlockSigops

/-- Locally derived genesis state. This constructor has no snapshot argument. -/
def genesisState (profile : Profile) (block : Block) (work : Nat) : State :=
  let sproutTree : TreeState := {
    root := profile.consensus.genesis.emptySproutRoot
    frontier := profile.consensus.genesis.emptySproutFrontier
    leafCount := 0
  }
  let saplingTree : TreeState := {
    root := profile.consensus.genesis.emptySaplingRoot
    frontier := profile.consensus.genesis.emptySaplingFrontier
    leafCount := 0
  }
  { profile
    height := 0
    tip := block.hash
    chainWork := work
    headers := #[{ hash := block.hash, time := block.time, nBits := block.nBits, work }]
    utxos := ∅
    sprout := {
      current := sproutTree
      anchors := (∅ : Std.TreeMap Hash32 TreeState).insert sproutTree.root sproutTree
      nullifiers := ∅
      valueBalance := 0
    }
    sapling := {
      active := false
      current := saplingTree
      anchors := (∅ : HashSet).insert saplingTree.root saplingTree.root
      nullifiers := ∅
      valueBalance := 0
    }
    history := none
    transparentValueBalance := 0
    deferredValueBalance := 0
    nsmValueBalance := 0
    «prefix» := (∅ : Std.TreeMap Nat PrefixEntry).insert 0 { height := 0, blockHash := block.hash, rawSha256 := block.rawSha256 } }

/-- Genesis construction accepts only the profile-bound raw identity and begins
with locally constructed empty indexes; it never imports a snapshot. -/
def initializeGenesis (profile : Profile) (block : Block) (receipt : Receipt) : Except RejectReason State := do
  require (validDeployment profile) .profile
  require (block.hash = profile.consensus.genesis.blockHash && block.rawSha256 = profile.consensus.genesis.rawSha256 &&
    block.parentHash = Hash32.zero) .profile
  require (validGenesisReceipt profile block receipt) .receipt
  let work ← match workFor block.nBits with | some work => .ok work | none => .error .difficulty
  pure (genesisState profile block work)

def finalizePrepared (prepared : Prepared) (receipts : List Receipt) : Except RejectReason State :=
  if exactFailedPrefix prepared prepared.jobs receipts then .error .nativeInvalid
  else do
    let completion ← completeReceipts prepared prepared.jobs receipts 0
    acceptPrepared prepared completion

def workerInitialize (worker : Worker) (profile : Profile) (block : Block) (receipt : Receipt) : Worker × WorkerResponse :=
  match worker with
  | .cold => match initializeGenesis profile block receipt with
    | .ok state => (.ready state none, .initialized state.height state.tip)
    | .error reason => (.cold, .rejected .initialize reason)
  | .ready _ _ => (worker, .operational "already initialized")
  | .closed => (worker, .operational "worker is closed")

def workerPrepare (worker : Worker) (block : Block) (receivedAt : Nat) : Worker × WorkerResponse :=
  match worker with
  | .cold => (worker, .operational "initialize required")
  | .closed => (worker, .operational "worker is closed")
  | .ready state none => match prepareBlock state block receivedAt with
    | .ok prepared => (.ready state (some prepared), .prepared prepared.jobs)
    | .error (.unsupported reason) => (worker, .unsupported reason)
    | .error (.rejected stage reason) => (worker, .rejected stage reason)
    | .error .localFuture => (worker, .operational "local-future")
  | .ready _ (some _) => (worker, .operational "finalize required")

def workerFinalize (worker : Worker) (receipts : List Receipt) : Worker × WorkerResponse :=
  match worker with
  | .cold => (worker, .operational "initialize required")
  | .closed => (worker, .operational "worker is closed")
  | .ready _ none => (worker, .operational "prepare required")
  | .ready state (some prepared) => match finalizePrepared prepared receipts with
    | .ok accepted => (.ready accepted none, .accepted accepted.height accepted.tip)
    | .error .receipt => (worker, .operational "receipt coverage failed")
    | .error reason => (.ready state none, .rejected .finalize reason)

def workerSnapshot (worker : Worker) : Worker × WorkerResponse :=
  match worker with
  | .ready state _ => (worker, .snapshotBegin state)
  | .cold => (worker, .operational "initialize required")
  | .closed => (worker, .operational "worker is closed")

def workerClose (worker : Worker) : Worker × WorkerResponse :=
  match worker with
  | .closed => (worker, .closed)
  | _ => (.closed, .closed)

end Zcash.Validation.Historical
