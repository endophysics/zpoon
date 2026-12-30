module

public import Zcash.Validation.Historical.Types
public import Zcash.Accounting.Historical.Spec

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Commitments.Historical
open Zcash.Primitives.Historical

def SourceTransactionFormat (era : Era) (transaction : Transaction) : Prop :=
  match era with
  | .sprout =>
      transaction.overwintered = false ∧
        (0 < transaction.version ∧ transaction.version < 2147483648) ∧
          transaction.versionGroupId = 0 ∧ transaction.expiryHeight = 0 ∧
            transaction.saplingBalance = 0 ∧ transaction.saplingSpends = [] ∧
              transaction.saplingCommitments = []
  | .overwinter =>
      transaction.overwintered = true ∧ transaction.version = 3 ∧
        transaction.versionGroupId = 0x03c48270 ∧ transaction.saplingBalance = 0 ∧
          transaction.saplingSpends = [] ∧ transaction.saplingCommitments = []
  | .sapling | .blossom | .heartwood | .canopy =>
      transaction.overwintered = true ∧ transaction.version = 4 ∧
        transaction.versionGroupId = 0x892f2085
  | .nu5 | .nu6 | .nu6_1 | .nu6_2 =>
      transaction.overwintered = true ∧
        ((transaction.version = 4 ∧ transaction.versionGroupId = 0x892f2085) ∨
          (transaction.version = 5 ∧ transaction.versionGroupId = 0x26a7270a))
  | .nu6_3 | .unsupportedNu7 =>
      transaction.overwintered = true ∧
        ((transaction.version = 4 ∧ transaction.versionGroupId = 0x892f2085) ∨
          (transaction.version = 5 ∧ transaction.versionGroupId = 0x26a7270a) ∨
          (transaction.version = 6 ∧ transaction.versionGroupId = 0xd884b698))
  | .nu7 =>
      transaction.overwintered = true ∧
        ((transaction.version = 5 ∧ transaction.versionGroupId = 0x26a7270a) ∨
          (transaction.version = 6 ∧ transaction.versionGroupId = 0xd884b698))

/-- Flagged V5 and V6 carry the active branch and authorization digest;
only flagged V6 carries Ironwood. Legacy numeric aliases carry none of
these fields. -/
def SourceBranchAuthorization (era : Era) (transaction : Transaction) : Prop :=
  if SourceModernAuthorization transaction then
    (transaction.version = 6 ∨ transaction.ironwood = none) ∧
      transaction.consensusBranchId = some (branchId era) ∧ transaction.authDigest.isSome = true ∧
        transaction.joinSplits = []
  else
    transaction.consensusBranchId = none ∧ transaction.authDigest = none ∧
      transaction.orchard = none ∧ transaction.ironwood = none

def SourceOrchardBundle (consensus : Consensus) (transaction : Transaction) : Prop :=
  Zcash.Pools.Orchard.Historical.SourceBundle consensus.subsidy.maxMoney transaction.orchard ∧
    ∀ bundle, transaction.orchard = some bundle → bundle.enableCrossAddress = false

def SourceIronwoodBundle (consensus : Consensus) (transaction : Transaction) : Prop :=
  Zcash.Pools.Orchard.Historical.SourceBundle consensus.subsidy.maxMoney transaction.ironwood

/-- Before NU6.2 the Orchard proof-length rule is vacuous. An Ironwood
bundle, which can only appear in V6, always carries its own exact length. -/
def SourceTransactionContext (consensus : Consensus) (height : Nat)
    (transaction : Transaction) : Prop :=
  (activeAt consensus.activations.nu6_2 height = true →
    Zcash.Pools.Orchard.Historical.SourceCanonicalProofLength transaction.orchard) ∧
  Zcash.Pools.Orchard.Historical.SourceCanonicalProofLength transaction.ironwood ∧
  (activeAt consensus.activations.nu6_3 height = true →
    0 ≤ Zcash.Pools.Orchard.Historical.balance transaction.orchard)

def SourceTransactionInputs (transaction : Transaction) : Prop :=
  transaction.inputs ≠ [] ∨ transaction.joinSplits ≠ [] ∨ transaction.saplingSpends ≠ [] ∨
    Zcash.Pools.Orchard.Historical.hasInputs transaction.orchard = true ∨
    Zcash.Pools.Orchard.Historical.hasInputs transaction.ironwood = true

def SourceTransactionOutputs (transaction : Transaction) : Prop :=
  transaction.outputs ≠ [] ∨ transaction.joinSplits ≠ [] ∨ transaction.saplingCommitments ≠ [] ∨
    Zcash.Pools.Orchard.Historical.hasOutputs transaction.orchard = true ∨
    Zcash.Pools.Orchard.Historical.hasOutputs transaction.ironwood = true

/-- Equal nullifier bytes in different pools do not violate a pool's
transaction-local uniqueness. Disabled actions retain their nullifiers. -/
def SourceNullifierDomain (era : Era) (transaction : Transaction) : Prop :=
  (transaction.joinSplits.flatMap (fun joinSplit =>
    [joinSplit.nullifiers.1, joinSplit.nullifiers.2])).Nodup ∧
    (transaction.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier).Nodup ∧
      (era.hasOrchard = false ∨
        ∀ bundle, transaction.orchard = some bundle →
          (bundle.actions.map Zcash.Pools.Orchard.Historical.Action.nullifier).Nodup) ∧
      (∀ bundle, transaction.ironwood = some bundle →
        (bundle.actions.map Zcash.Pools.Orchard.Historical.Action.nullifier).Nodup)

/-- Orchard-capable eras retain the source's 16-bit Sapling component-count
bound even when the block also carries an Orchard bundle. -/
def SourceSaplingComponentBounds (era : Era) (transaction : Transaction) : Prop :=
  !era.hasOrchard ∨
    (transaction.saplingSpends.length < 65536 ∧ transaction.saplingCommitments.length < 65536)

/-- Overwinter expiry is inclusive at the candidate height. Orchard-capable
coinbases instead commit the candidate height as their expiry and do not take
the ordinary expiry-range branch. -/
def SourceExpiry (era : Era) (height : Nat) (transaction : Transaction) : Prop :=
  if era.hasOrchard then
    if isCoinbase transaction then transaction.expiryHeight = height else
      (transaction.overwintered = false ∨ transaction.expiryHeight < 500_000_000) ∧
        (transaction.expiryHeight = 0 ∨ height ≤ transaction.expiryHeight)
  else match era with
  | .sprout =>
      transaction.overwintered = false ∨ transaction.expiryHeight < 500_000_000
  | _ =>
      (transaction.overwintered = false ∨ transaction.expiryHeight < 500_000_000) ∧
        (isCoinbase transaction = true ∨ transaction.expiryHeight = 0 ∨
          height ≤ transaction.expiryHeight)

/-- The signed Sapling balance range and empty-bundle rule from the source
transaction domain. -/
def SourceSaplingBalance (consensus : Consensus) (transaction : Transaction) : Prop :=
  -consensus.subsidy.maxMoney ≤ transaction.saplingBalance ∧
    transaction.saplingBalance ≤ consensus.subsidy.maxMoney ∧
      (transaction.saplingSpends ≠ [] ∨ transaction.saplingCommitments ≠ [] ∨
        transaction.saplingBalance = 0)

def SourceJoinSplitMoney (consensus : Consensus) (joinSplit : Zcash.Pools.Sprout.JoinSplit) : Prop :=
  SourceMoney consensus joinSplit.vpubOld ∧ SourceMoney consensus joinSplit.vpubNew ∧
    (joinSplit.vpubOld = 0 ∨ joinSplit.vpubNew = 0)

/-- Transparent, Sprout, Sapling, and Orchard value flow before fee
extraction. Each intermediate addition is range checked, matching the staged
source accounting rather than only bounding the final total. -/
def sourceCheckedAdd (consensus : Consensus) (left right : Int) : Option Int :=
  let total := left + right
  if 0 ≤ left && left ≤ consensus.subsidy.maxMoney &&
      0 ≤ right && right ≤ consensus.subsidy.maxMoney &&
      0 ≤ total && total ≤ consensus.subsidy.maxMoney then some total else none


/-- Signed monetary staging used only for the coinbase's shielded-value
coordinate. Unlike ordinary output sums, intermediate values may be negative. -/
def sourceCheckedSignedSub (consensus : Consensus) (left right : Int) : Option Int :=
  let total := left - right
  if -consensus.subsidy.maxMoney ≤ left && left ≤ consensus.subsidy.maxMoney &&
      -consensus.subsidy.maxMoney ≤ right && right ≤ consensus.subsidy.maxMoney &&
      -consensus.subsidy.maxMoney ≤ total && total ≤ consensus.subsidy.maxMoney
  then some total else none

def sourceSumMoney (consensus : Consensus) : List Int → Option Int
  | [] => some 0
  | value :: values => do
      let rest ← sourceSumMoney consensus values
      sourceCheckedAdd consensus value rest

/-- The independent coinbase coordinate $Q$: transparent output value less
the complete signed Sapling, Orchard, and Ironwood balances. -/
def sourceCoinbaseOutputValue (consensus : Consensus) (coinbase : Transaction) : Option Int := do
  let transparent ← sourceSumMoney consensus (coinbase.outputs.map Output.value)
  let sapling ← sourceCheckedSignedSub consensus transparent coinbase.saplingBalance
  let orchard ← sourceCheckedSignedSub consensus sapling
    (Zcash.Pools.Orchard.Historical.balance coinbase.orchard)
  sourceCheckedSignedSub consensus orchard
    (Zcash.Pools.Orchard.Historical.balance coinbase.ironwood)

def sourceValueOut (consensus : Consensus) (transaction : Transaction) : Option Int := do
  let transparent ← sourceSumMoney consensus (transaction.outputs.map Output.value)
  let sprout ← sourceSumMoney consensus (transaction.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubOld)
  let sapling := if transaction.saplingBalance < 0 then -transaction.saplingBalance else 0
  let withSprout ← sourceCheckedAdd consensus transparent sprout
  let withSapling ← sourceCheckedAdd consensus withSprout sapling
  let withOrchard ← match transaction.orchard with
    | none => some withSapling
    | some bundle => sourceCheckedAdd consensus withSapling (max (-bundle.valueBalance) 0)
  match transaction.ironwood with
  | none => some withOrchard
  | some bundle => sourceCheckedAdd consensus withOrchard (max (-bundle.valueBalance) 0)

def sourceShieldedIn (consensus : Consensus) (transaction : Transaction) : Option Int := do
  let sprout ← sourceSumMoney consensus (transaction.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubNew)
  let sapling := if transaction.saplingBalance > 0 then transaction.saplingBalance else 0
  let withSapling ← sourceCheckedAdd consensus sprout sapling
  let withOrchard ← match transaction.orchard with
    | none => some withSapling
    | some bundle => sourceCheckedAdd consensus withSapling (max bundle.valueBalance 0)
  match transaction.ironwood with
  | none => some withOrchard
  | some bundle => sourceCheckedAdd consensus withOrchard (max bundle.valueBalance 0)

/-- Fee conservation for one ordinary transaction after resolving the actual
previous-output values. -/
def SourceConservation (consensus : Consensus) (transparentInputs : Int)
    (transaction : Transaction) (fee : Int) : Prop :=
  ∃ shieldedIn valueIn valueOut,
    sourceShieldedIn consensus transaction = some shieldedIn ∧
      sourceCheckedAdd consensus transparentInputs shieldedIn = some valueIn ∧
        sourceValueOut consensus transaction = some valueOut ∧
          valueOut ≤ valueIn ∧ fee = valueIn - valueOut ∧ SourceMoney consensus fee

/-- A retained output can be spent only at or after its source maturity height. -/
def SourceMature (consensus : Consensus) (height : Nat) (utxo : Utxo) : Prop :=
  utxo.coinbase = false ∨ utxo.originHeight + consensus.subsidy.coinbaseMaturity ≤ height

/-- Where the deployment enables `coinbaseMustBeShielded`, a transaction
spending a retained coinbase output must have no transparent outputs. The
policy is independent of upgrade height; Mainnet enables it from genesis. -/
def SourceShieldedCoinbaseSpend (consensus : Consensus) (utxo : Utxo)
    (transaction : Transaction) : Prop :=
  consensus.subsidy.coinbaseMustBeShielded = false ∨ utxo.coinbase = false ∨ transaction.outputs = []

/-- Retained output provenance agrees with the authoritative lookup key. -/
def SourceUtxoIndex (table : UtxoTable) : Prop :=
  ∀ (point : OutPoint) (utxo : Utxo), table[point]? = some utxo → utxo.point = point

/-- Direct indexed lookup used by the UTXO-origin specification. -/
def SourceInputOrigin (table : UtxoTable) (input : TxInput) (utxo : Utxo) : Prop :=
  table[input.point]? = some utxo ∧
    utxo.point = input.point

/-- Recursive source relation for the exact UTXO lookup/removal order. It
retains the origin height and coinbase bit that contextual maturity and
shielding rules require. -/
def SourceSpentInputs (consensus : Consensus) (height : Nat) :
    UtxoTable → List TxInput → UtxoTable → List Output → Int → Prop
  | table, [], after, previous, total => after = table ∧ previous = [] ∧ total = 0
  | table, input :: inputs, after, previous, total =>
      ∃ utxo later previousTail priorTotal,
        SourceInputOrigin table input utxo ∧ SourceMature consensus height utxo ∧
          SourceSpentInputs consensus height
            (table.erase input.point) inputs
            later previousTail priorTotal ∧
            sourceCheckedAdd consensus utxo.output.value priorTotal = some total ∧
              after = later ∧ previous = utxo.output :: previousTail

/-- The resolved-spend form of `coinbaseMustBeShielded`: when enabled, a
transaction spending any retained coinbase output has no transparent outputs. -/
def SourceShieldedSpendPolicy (consensus : Consensus) (spentCoinbase : Bool)
    (transaction : Transaction) : Prop :=
  consensus.subsidy.coinbaseMustBeShielded = false ∨ spentCoinbase = false ∨ transaction.outputs = []

/-- Every source-level nullifier is absent from the appropriate retained pool
before it can be installed. -/
def SourceFreshSproutNullifier (state : State) (nullifier : Hash32) : Prop :=
  state.sprout.nullifiers[nullifier]? = none

def SourceFreshSaplingNullifier (state : State) (nullifier : Hash32) : Prop :=
  state.sapling.nullifiers[nullifier]? = none

def SourceKnownSaplingAnchor (state : State) (anchor : Hash32) : Prop :=
  (state.sapling.anchors[anchor]?).isSome = true

def SourceFreshOrchardNullifier (state : State) (nullifier : Hash32) : Prop :=
  state.orchard.nullifiers[nullifier]? = none

def SourceKnownOrchardBundleAnchor (state : State)
    (bundle : Zcash.Pools.Orchard.Historical.Bundle) : Prop :=
  state.orchard.anchors.contains bundle.anchor = true

def SourceKnownIronwoodBundleAnchor (state : State)
    (bundle : Zcash.Pools.Orchard.Historical.Bundle) : Prop :=
  state.ironwood.anchors.contains bundle.anchor = true

/-- A direct source statement for a projected transaction. It names every
format, branch, amount, expiry, Orchard, and nullifier field retained by the
worker. -/
def SourceTransaction (consensus : Consensus) (era : Era) (height time : Nat)
    (transaction : Transaction) : Prop :=
  SourceTransactionContext consensus height transaction ∧
    SourceTransactionFormat era transaction ∧ SourceBranchAuthorization era transaction ∧
      SourceExpiry era height transaction ∧ SourceSaplingBalance consensus transaction ∧
        SourceOrchardBundle consensus transaction ∧ SourceIronwoodBundle consensus transaction ∧
          SourceTransactionInputs transaction ∧
          SourceTransactionOutputs transaction ∧
            SourceSaplingComponentBounds era transaction ∧
            (∀ output ∈ transaction.outputs, SourceMoney consensus output.value) ∧
              (∀ joinSplit ∈ transaction.joinSplits, SourceJoinSplitMoney consensus joinSplit) ∧
                (sourceValueOut consensus transaction).isSome = true ∧
                  (sourceShieldedIn consensus transaction).isSome = true ∧
                    transaction.rawSize ≤ (if era = .sprout || era = .overwinter then
                      Zcash.Types.maxTransactionBytes else Zcash.Types.maxBlockBytes) ∧
                      noDuplicates (transaction.inputs.map TxInput.point) = true ∧
                        SourceNullifierDomain era transaction ∧
                          ((era = .canopy ∨ era.hasOrchard) →
                            ∀ joinSplit ∈ transaction.joinSplits, joinSplit.vpubOld = 0) ∧
                            lockTimeFinal height time transaction = true ∧
                              (SourceOrchardRestriction consensus height →
                                Zcash.Pools.Orchard.Historical.actionCount transaction.orchard = 0)

/-- Exact common binding carried by every request sent to a native primitive. -/
def BoundNativeJob (prepared : Prepared) (job : Job) : Prop :=
  job.height = prepared.before.height + 1 ∧ job.parentHash = prepared.before.tip ∧
    job.blockHash = prepared.block.hash ∧ job.rawSha256 = prepared.block.rawSha256 ∧
      job.profileSha256 = prepared.before.profile.profileSha256

/-- A successful native response is bound to one requested job. Crypto meaning
is intentionally absent here and introduced only by `CryptoProvider`. -/
def SuccessfulNativeReceipt (job : Job) (receipt : Receipt) : Prop :=
  receipt.job = job ∧ receipt.ok = true ∧ receipt.code = .ok


def SourceZeroCryptoCounts (receipt : Receipt) : Prop :=
  receipt.proofs = 0 ∧ receipt.spendSignatures = 0 ∧ receipt.bindingSignatures = 0

def SourceNoTreeResult (receipt : Receipt) : Prop :=
  receipt.merkleRoot = none ∧ receipt.mutated = false ∧ receipt.sproutRoot = none ∧
    receipt.sproutFrontier = none ∧ receipt.saplingRoot = none ∧ receipt.saplingFrontier = none ∧
      receipt.anchorTrace = [] ∧ receipt.history = none ∧ receipt.recoveredOutputs = []

/-- Only the corresponding append job may populate a modern tree field. -/
def SourceNoModernResult (receipt : Receipt) : Prop :=
  receipt.orchardRoot = none ∧ receipt.orchardFrontier = none ∧ receipt.blockCommitment = none ∧
    receipt.ironwoodRoot = none ∧ receipt.ironwoodFrontier = none

def SourceEmptyReceiptData (receipt : Receipt) : Prop :=
  SourceNoTreeResult receipt ∧ SourceZeroCryptoCounts receipt

/-- A signature-only response carries neither proof evidence nor any payload
belonging to a different primitive. -/
def SourceActionSignatureData (receipt : Receipt) : Prop :=
  receipt.sigops = 0 ∧ receipt.proofs = 0 ∧ receipt.bindingSignatures = 1 ∧
    receipt.saplingAuthorization = none ∧ receipt.saplingV4Authorization = none ∧
    receipt.sproutProof = none ∧ receipt.sproutSignature = none ∧
    receipt.ironwoodRecovery = [] ∧ receipt.saplingRecovery = [] ∧
    receipt.scriptExecution = none

/-- Recovery output indices are the original coinbase output order. -/
def SourceRecoveredIndices : Nat → List RecoveredOutput → Prop
  | _, [] => True
  | index, output :: outputs =>
      output.outputIndex = index ∧ SourceRecoveredIndices (index + 1) outputs

/-- Exact per-kind receipt contract. In particular, Sapling and Orchard
counts are bound to the candidate transaction rather than accepted as a
provider aggregate. -/
def SourceReceiptShape (prepared : Prepared) (job : Job) (receipt : Receipt) : Prop :=
  SuccessfulNativeReceipt job receipt ∧
    (match job.kind with
    | .orchardAppend | .ironwoodAppend | .historyAuthCommitment => True
    | _ => SourceNoModernResult receipt) ∧
      match job.kind with
      | .header =>
          receipt.merkleRoot = some prepared.block.merkleRoot ∧ receipt.mutated = false ∧
            receipt.sproutRoot = none ∧ receipt.sproutFrontier = none ∧
              receipt.saplingRoot = none ∧ receipt.saplingFrontier = none ∧
                receipt.anchorTrace = [] ∧ receipt.history = none ∧ receipt.recoveredOutputs = [] ∧
                  SourceZeroCryptoCounts receipt
      | .scripts => SourceEmptyReceiptData receipt
      | .joinSplitSignature => SourceNoTreeResult receipt ∧ SourceZeroCryptoCounts receipt
      | .phgr | .sproutGroth16 =>
          SourceNoTreeResult receipt ∧ receipt.proofs = 1 ∧
            receipt.spendSignatures = 0 ∧ receipt.bindingSignatures = 0
      | .sapling =>
          SourceNoTreeResult receipt ∧
            match prepared.block.transactions[job.txIndex]? with
            | none => False
            | some transaction =>
                receipt.proofs = transaction.saplingSpends.length + transaction.saplingCommitments.length ∧
                  receipt.spendSignatures = transaction.saplingSpends.length ∧ receipt.bindingSignatures = 1
      | .sproutAnchorTrace =>
          receipt.merkleRoot = none ∧ receipt.mutated = false ∧ receipt.sproutRoot = none ∧
            receipt.sproutFrontier = none ∧ receipt.saplingRoot = none ∧ receipt.saplingFrontier = none ∧
              receipt.history = none ∧ receipt.recoveredOutputs = [] ∧ SourceZeroCryptoCounts receipt
      | .sproutAppend =>
          receipt.merkleRoot = none ∧ receipt.mutated = false ∧ receipt.sproutRoot.isSome = true ∧
            receipt.sproutFrontier.isSome = true ∧ receipt.saplingRoot = none ∧
              receipt.saplingFrontier = none ∧ receipt.anchorTrace = [] ∧ receipt.history = none ∧
                receipt.recoveredOutputs = [] ∧ SourceZeroCryptoCounts receipt
      | .saplingAppend =>
          receipt.merkleRoot = none ∧ receipt.mutated = false ∧ receipt.sproutRoot = none ∧
            receipt.sproutFrontier = none ∧ receipt.saplingRoot.isSome = true ∧
              receipt.saplingFrontier.isSome = true ∧ receipt.anchorTrace = [] ∧ receipt.history = none ∧
                receipt.recoveredOutputs = [] ∧ SourceZeroCryptoCounts receipt
      | .historyAppend =>
          receipt.merkleRoot = none ∧ receipt.mutated = false ∧ receipt.sproutRoot = none ∧
            receipt.sproutFrontier = none ∧ receipt.saplingRoot = none ∧ receipt.saplingFrontier = none ∧
              receipt.anchorTrace = [] ∧ receipt.history.isSome = true ∧ receipt.recoveredOutputs = [] ∧
                SourceZeroCryptoCounts receipt
      | .coinbaseRecovery =>
          receipt.merkleRoot = none ∧ receipt.mutated = false ∧ receipt.sproutRoot = none ∧
            receipt.sproutFrontier = none ∧ receipt.saplingRoot = none ∧ receipt.saplingFrontier = none ∧
              receipt.anchorTrace = [] ∧ receipt.history = none ∧ SourceZeroCryptoCounts receipt ∧
                ∃ transaction, prepared.block.transactions[job.txIndex]? = some transaction ∧
                  receipt.recoveredOutputs.length = transaction.saplingCommitments.length ∧
                  SourceRecoveredIndices 0 receipt.recoveredOutputs ∧
                  (∀ output ∈ receipt.recoveredOutputs, output.recipient.size = 43 ∧
                    0 ≤ output.value ∧ output.value < 2 ^ 64 ∧ output.plaintextVersion < 256)
      | .orchardVerify =>
          SourceNoTreeResult receipt ∧
            match prepared.block.transactions[job.txIndex]?.bind Transaction.orchard with
            | none => False
            | some bundle =>
                receipt.proofs = 1 ∧ receipt.spendSignatures = bundle.actions.length ∧
                  receipt.bindingSignatures = 1
      | .ironwoodVerify =>
          SourceNoTreeResult receipt ∧
            match prepared.block.transactions[job.txIndex]?.bind Transaction.ironwood with
            | none => False
            | some bundle =>
                receipt.proofs = 1 ∧ receipt.spendSignatures = bundle.actions.length ∧
                  receipt.bindingSignatures = 1
      | .orchardSignatures =>
          SourceNoTreeResult receipt ∧ SourceActionSignatureData receipt ∧
            ∃ bundle, prepared.block.transactions[job.txIndex]?.bind Transaction.orchard = some bundle ∧
              receipt.spendSignatures = bundle.actions.length
      | .ironwoodSignatures =>
          SourceNoTreeResult receipt ∧ SourceActionSignatureData receipt ∧
            ∃ bundle, prepared.block.transactions[job.txIndex]?.bind Transaction.ironwood = some bundle ∧
              receipt.spendSignatures = bundle.actions.length
      | .orchardAppend =>
          receipt.merkleRoot = none ∧ receipt.mutated = false ∧ receipt.sproutRoot = none ∧
            receipt.sproutFrontier = none ∧ receipt.saplingRoot = none ∧ receipt.saplingFrontier = none ∧
              receipt.anchorTrace = [] ∧ receipt.history = none ∧ receipt.recoveredOutputs = [] ∧
                receipt.orchardRoot.isSome = true ∧ receipt.orchardFrontier.isSome = true ∧
                  receipt.blockCommitment = none ∧ receipt.ironwoodRoot = none ∧
                    receipt.ironwoodFrontier = none ∧ SourceZeroCryptoCounts receipt
      | .ironwoodAppend =>
          SourceNoTreeResult receipt ∧ receipt.ironwoodRoot.isSome = true ∧
            receipt.ironwoodFrontier.isSome = true ∧ receipt.blockCommitment = none ∧
              receipt.orchardRoot = none ∧ receipt.orchardFrontier = none ∧ SourceZeroCryptoCounts receipt
      | .historyAuthCommitment =>
          receipt.merkleRoot = none ∧ receipt.mutated = false ∧ receipt.sproutRoot = none ∧
            receipt.sproutFrontier = none ∧ receipt.saplingRoot = none ∧ receipt.saplingFrontier = none ∧
              receipt.anchorTrace = [] ∧ receipt.history = none ∧ receipt.recoveredOutputs = [] ∧
                receipt.orchardRoot = none ∧ receipt.orchardFrontier = none ∧
                  receipt.ironwoodRoot = none ∧ receipt.ironwoodFrontier = none ∧
                    receipt.blockCommitment.isSome = true ∧ SourceZeroCryptoCounts receipt
      | .orchardCoinbaseRecovery =>
          receipt.merkleRoot = none ∧ receipt.mutated = false ∧ receipt.sproutRoot = none ∧
            receipt.sproutFrontier = none ∧ receipt.saplingRoot = none ∧ receipt.saplingFrontier = none ∧
              receipt.anchorTrace = [] ∧ receipt.history = none ∧ SourceZeroCryptoCounts receipt ∧
                ∃ transaction, prepared.block.transactions[job.txIndex]? = some transaction ∧
                  receipt.recoveredOutputs.length =
                    Zcash.Pools.Orchard.Historical.actionCount transaction.orchard ∧
                  SourceRecoveredIndices 0 receipt.recoveredOutputs ∧
                  (∀ output ∈ receipt.recoveredOutputs, output.recipient.size = 43 ∧
                    0 ≤ output.value ∧ output.value < 2 ^ 64 ∧ output.plaintextVersion < 256)
      | .ironwoodCoinbaseRecovery =>
          receipt.merkleRoot = none ∧ receipt.mutated = false ∧ receipt.sproutRoot = none ∧
            receipt.sproutFrontier = none ∧ receipt.saplingRoot = none ∧ receipt.saplingFrontier = none ∧
              receipt.anchorTrace = [] ∧ receipt.history = none ∧ SourceZeroCryptoCounts receipt ∧
                ∃ transaction, prepared.block.transactions[job.txIndex]? = some transaction ∧
                  receipt.recoveredOutputs.length =
                    Zcash.Pools.Orchard.Historical.actionCount transaction.ironwood ∧
                  SourceRecoveredIndices 0 receipt.recoveredOutputs ∧
                  (∀ output ∈ receipt.recoveredOutputs, output.recipient.size = 43 ∧
                    0 ≤ output.value ∧ output.value < 2 ^ 64 ∧ output.plaintextVersion < 256)

def ExactNativeReceiptShapes (prepared : Prepared) : List Job → List Receipt → Prop
  | [], [] => True
  | job :: jobs, receipt :: receipts =>
      SourceReceiptShape prepared job receipt ∧ ExactNativeReceiptShapes prepared jobs receipts
  | _, _ => False
def ExactSuccessfulReceipts : List Job → List Receipt → Prop
  | [], [] => True
  | job :: jobs, receipt :: receipts =>
      SuccessfulNativeReceipt job receipt ∧ ExactSuccessfulReceipts jobs receipts
  | _, _ => False

/-- A provider premise is per bound job and per bound response. It cannot be
satisfied by a self-reported aggregate proof/signature count. -/
def CryptoProvider (meaning : Job → Receipt → Prop) (prepared : Prepared)
    (receipts : List Receipt) : Prop :=
  ∀ job receipt, job ∈ prepared.jobs → receipt ∈ receipts →
    SuccessfulNativeReceipt job receipt → meaning job receipt

def semanticAnchorTreesFor (state : State) (joinSplits : List Zcash.Pools.Sprout.JoinSplit) :
    List SproutAnchorTree :=
  joinSplits.foldl (init := []) fun trees joinSplit =>
    match state.sprout.anchors[joinSplit.anchor]? with
    | none => trees
    | some tree =>
      let entry : SproutAnchorTree := { root := tree.root, frontier := tree.frontier }
      if trees.contains entry then trees else trees ++ [entry]

def semanticBaseJob (state : State) (block : Block) (kind : JobKind)
    (txIndex joinSplitIndex : Nat) (previous : List Output)
    (sproutFrontier saplingFrontier : ByteArray) (trees : List SproutAnchorTree)
    (history : Option History) : Job :=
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
    history }

def semanticJoinSplitProofJobs (state : State) (block : Block) (era : Era)
    (txIndex : Nat) : Nat → List Zcash.Pools.Sprout.JoinSplit → List Job
  | _, [] => []
  | index, _ :: joinSplits =>
      let kind := match era with | .sprout | .overwinter => .phgr | _ => .sproutGroth16
      semanticBaseJob state block kind txIndex index [] ByteArray.empty ByteArray.empty [] none ::
        semanticJoinSplitProofJobs state block era txIndex (index + 1) joinSplits

def semanticJoinSplitJobs (state : State) (block : Block) (era : Era)
    (txIndex : Nat) (transaction : Transaction) : List Job :=
  match transaction.joinSplits with
  | [] => []
  | joinSplits =>
      semanticBaseJob state block .joinSplitSignature txIndex 0 [] ByteArray.empty ByteArray.empty [] none ::
        semanticJoinSplitProofJobs state block era txIndex 0 joinSplits

def semanticHasSaplingBundle (transaction : Transaction) : Bool :=
  !transaction.saplingSpends.isEmpty || !transaction.saplingCommitments.isEmpty

def semanticTransactionJobs (state : State) (block : Block) (era : Era) :
    List (List Output) → Nat → List Transaction → List Job
  | _, _, [] => []
  | contexts, index, transaction :: transactions =>
      let previous := contexts.headD []
      let scripts := semanticBaseJob state block .scripts index 0 previous
        ByteArray.empty ByteArray.empty [] none
      let joinSplits := semanticJoinSplitJobs state block era index transaction
      let sapling := if semanticHasSaplingBundle transaction then
        [semanticBaseJob state block .sapling index 0
          (if SourceModernAuthorization transaction then previous else [])
          ByteArray.empty ByteArray.empty [] none] else []
      let orchard := if transaction.orchard.isSome then
        [semanticBaseJob state block .orchardVerify index 0 previous ByteArray.empty ByteArray.empty [] none] else []
      let ironwood := if transaction.ironwood.isSome then
        [semanticBaseJob state block .ironwoodVerify index 0 previous ByteArray.empty ByteArray.empty [] none] else []
      let recovery := if (era = .heartwood || era = .canopy || era.hasOrchard) && isCoinbase transaction &&
          semanticHasSaplingBundle transaction then
        [semanticBaseJob state block .coinbaseRecovery index 0 [] ByteArray.empty ByteArray.empty [] none] else []
      let orchardRecovery := if isCoinbase transaction && transaction.orchard.isSome then
        [semanticBaseJob state block .orchardCoinbaseRecovery index 0 [] ByteArray.empty ByteArray.empty [] none] else []
      let ironwoodRecovery := if isCoinbase transaction && transaction.ironwood.isSome then
        [semanticBaseJob state block .ironwoodCoinbaseRecovery index 0 [] ByteArray.empty ByteArray.empty [] none] else []
      scripts :: joinSplits ++ sapling ++ orchard ++ ironwood ++ recovery ++ orchardRecovery ++ ironwoodRecovery ++
        semanticTransactionJobs state block era (contexts.drop 1) (index + 1) transactions

def semanticAllJoinSplits (transactions : List Transaction) : List (Nat × Nat × Zcash.Pools.Sprout.JoinSplit) :=
  let rec forTransaction (txIndex : Nat) : Nat → List Zcash.Pools.Sprout.JoinSplit → List (Nat × Nat × Zcash.Pools.Sprout.JoinSplit)
    | _, [] => []
    | joinSplitIndex, joinSplit :: rest =>
        (txIndex, joinSplitIndex, joinSplit) :: forTransaction txIndex (joinSplitIndex + 1) rest
  let rec go : Nat → List Transaction → List (Nat × Nat × Zcash.Pools.Sprout.JoinSplit)
    | _, [] => []
    | txIndex, transaction :: rest =>
        forTransaction txIndex 0 transaction.joinSplits ++ go (txIndex + 1) rest
  go 0 transactions

/-- Independently spelled canonical primitive plan. It follows the source job
contract rather than trusting a count reported by a backend. -/
def CanonicalNativePlan (state : State) (block : Block) (era : Era)
    (contexts : List (List Output)) : List Job :=
  let header := semanticBaseJob state block .header 0 0 [] ByteArray.empty ByteArray.empty [] none
  let joinsplits := semanticAllJoinSplits block.transactions
  let trace := if joinsplits.isEmpty then [] else
    [semanticBaseJob state block .sproutAnchorTrace 0 0 [] state.sprout.current.frontier
      ByteArray.empty (semanticAnchorTreesFor state (joinsplits.map (fun (_, _, joinSplit) => joinSplit))) none]
  let sproutAppend := semanticBaseJob state block .sproutAppend 0 0 [] state.sprout.current.frontier
    ByteArray.empty [] none
  let saplingAppend := if era = .sprout || era = .overwinter then [] else
    [semanticBaseJob state block .saplingAppend 0 0 [] ByteArray.empty state.sapling.current.frontier [] none]
  let orchard := if era.hasOrchard then
    [{ semanticBaseJob state block .orchardAppend 0 0 [] ByteArray.empty ByteArray.empty [] none with
      orchardFrontier := state.orchard.current.frontier }] else []
  let ironwood := if era.hasIronwood then
    [{ semanticBaseJob state block .ironwoodAppend 0 0 [] ByteArray.empty ByteArray.empty [] none with
      ironwoodFrontier := state.ironwood.current.frontier }] else []
  let commitment := if (policy state.profile.consensus (state.height + 1) era).headerRoot =
      .historyAndAuthorization then
    [semanticBaseJob state block .historyAuthCommitment 0 0 [] ByteArray.empty ByteArray.empty [] state.history] else []
  let history := if historyRequired state.profile.consensus (state.height + 1) then
    let input := if historyResets state.profile.consensus (state.height + 1) then none else state.history
    [{ semanticBaseJob state block .historyAppend 0 0 [] ByteArray.empty state.sapling.current.frontier [] input with
      orchardFrontier := if era.hasOrchard then state.orchard.current.frontier else ByteArray.empty
      ironwoodFrontier := if era.hasIronwood then state.ironwood.current.frontier else ByteArray.empty }]
    else []
  header :: semanticTransactionJobs state block era contexts 0 block.transactions ++ trace ++
    [sproutAppend] ++ saplingAppend ++ orchard ++ ironwood ++ commitment ++ history

def CanonicalPlan (prepared : Prepared) : Prop :=
  prepared.jobs = CanonicalNativePlan prepared.before prepared.block prepared.era prepared.scriptContexts

/-- The complete local state determined by a profile-bound genesis block.
This is intentionally declarative: it does not call `genesisState` or
`initializeGenesis`, so executable initialization remains a refinement of an
independent source relation. -/
def SourceGenesisState (profile : Profile) (block : Block) (state : State) : Prop :=
  let sprout : TreeState := {
    root := profile.consensus.genesis.emptySproutRoot
    frontier := profile.consensus.genesis.emptySproutFrontier
    leafCount := 0
  }
  let sapling : TreeState := {
    root := profile.consensus.genesis.emptySaplingRoot
    frontier := profile.consensus.genesis.emptySaplingFrontier
    leafCount := 0
  }
  ∃ work, workFor block.nBits = some work ∧
    state.chainWork = work ∧
      state.headers = #[{ hash := block.hash, time := block.time, nBits := block.nBits, work }] ∧
        state.utxos = ∅ ∧
          state.sprout.current = sprout ∧
            state.sprout.anchors = (∅ : Std.TreeMap Hash32 TreeState).insert sprout.root sprout ∧
              state.sprout.nullifiers = ∅ ∧ state.sprout.valueBalance = 0 ∧
                state.sapling.active = false ∧ state.sapling.current = sapling ∧
                  state.sapling.anchors = (∅ : HashSet).insert sapling.root sapling.root ∧
                    state.sapling.nullifiers = ∅ ∧ state.sapling.valueBalance = 0 ∧
                      state.orchard = emptyOrchardState ∧ state.ironwood = emptyOrchardState ∧
                        state.history = none ∧ state.transparentValueBalance = 0 ∧
                          state.deferredValueBalance = 0 ∧ state.nsmValueBalance = 0 ∧
                            state.prefix = (∅ : Std.TreeMap Nat PrefixEntry).insert 0
                              { height := 0, blockHash := block.hash, rawSha256 := block.rawSha256 }

/-- A complete independent source genesis. Its state fields, initial indexes,
header/work record, and deployment condition are all fixed by the source
profile and block rather than by an imported snapshot. -/
def GenesisOrigin (profile : Profile) (block : Block) (state : State) : Prop :=
  state.profile = profile ∧ state.height = 0 ∧ state.tip = block.hash ∧
    block.hash = profile.consensus.genesis.blockHash ∧
      block.rawSha256 = profile.consensus.genesis.rawSha256 ∧ block.parentHash = Hash32.zero ∧
        validDeployment profile = true ∧ SourceGenesisState profile block state

/-- An accepted state has exactly one appended raw identity, bound to the
prepared candidate's parent. -/
def ParentExtension (before after : State) (block : Block) : Prop :=
  after.profile = before.profile ∧ after.height = before.height + 1 ∧ after.tip = block.hash ∧
    after.prefix = before.prefix.insert (before.height + 1)
      { height := before.height + 1, blockHash := block.hash, rawSha256 := block.rawSha256 }

/-- Exact atomic installation of candidate indexes. This is a state-transition
claim; it is independent of any root's cryptographic interpretation. -/
def AtomicIndexEffects (prepared : Prepared) (after : State) : Prop :=
  after.utxos = prepared.candidateUtxos ∧
    after.sprout.nullifiers = prepared.candidateSproutNullifiers ∧
      after.sapling.nullifiers = prepared.candidateSaplingNullifiers ∧
        after.sprout.valueBalance = prepared.before.sprout.valueBalance + prepared.sproutDelta ∧
          after.sapling.valueBalance = prepared.before.sapling.valueBalance + prepared.saplingDelta ∧
            after.transparentValueBalance =
              prepared.before.transparentValueBalance + prepared.transparentDelta ∧
              after.deferredValueBalance =
                prepared.before.deferredValueBalance + prepared.deferredNetChange ∧
                after.sprout.anchors[after.sprout.current.root]? = some after.sprout.current ∧
                  after.sapling.anchors[after.sapling.current.root]? = some after.sapling.current.root ∧
                    (if prepared.era.hasOrchard then
                      after.orchard.active = true ∧
                        after.orchard.nullifiers = prepared.candidateOrchardNullifiers ∧
                          after.orchard.valueBalance =
                            prepared.before.orchard.valueBalance + prepared.orchardDelta ∧
                            after.orchard.anchors[after.orchard.current.root]? =
                              some after.orchard.current.root
                    else after.orchard = prepared.before.orchard)

private def sourcePopCountAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, value => value % 2 + sourcePopCountAux fuel (value / 2)

private def sourcePopCount (value : Nat) : Nat := sourcePopCountAux 64 value

/-- The independent source representation checks the padded native V1/V2/V3
cache separately from variable-length ZIP-221 protocol nodes. -/
private def sourceHistoryEntryBytes (branch : Nat) : Nat :=
  if branchId .nu6_3 = branch || branchId .nu7 = branch then 326
  else if branchId .nu5 = branch || branchId .nu6 = branch || branchId .nu6_1 = branch ||
      branchId .nu6_2 = branch then 253 else 180

private def sourceOrderedPeaks : Option Nat → List HistoryPeak → Prop
  | _, [] => True
  | none, peak :: peaks => sourceOrderedPeaks (some peak.index) peaks
  | some previous, peak :: peaks => previous < peak.index ∧ sourceOrderedPeaks (some peak.index) peaks

/-- Representation guards required before a history projection can affect
consensus state. -/
@[no_expose]
def SourceHistoryWellFormed (history : History) : Prop :=
  history.leafCount > 0 ∧ history.nodeCount = 2 * history.leafCount - sourcePopCount history.leafCount ∧
    history.peaks.size = sourcePopCount history.leafCount ∧ history.peaks.size ≤ 64 ∧
      noDuplicateIndices (history.peaks.toList.map HistoryPeak.index) = true ∧
        sourceOrderedPeaks none history.peaks.toList ∧
          ∀ peak ∈ history.peaks.toList, peak.index < history.nodeCount ∧
            peak.entry.size = sourceHistoryEntryBytes history.branchId

private theorem source_popCount (fuel value : Nat) :
    popCountAux fuel value = sourcePopCountAux fuel value := by
  induction fuel generalizing value with
  | zero => rfl
  | succ fuel tail => simp only [popCountAux, sourcePopCountAux, tail]

private theorem source_history_entry_bytes (branch : Nat) :
    entryBytes branch = sourceHistoryEntryBytes branch := by
  unfold entryBytes sourceHistoryEntryBytes
  have nu5Specified : (Zcash.Network.branchId .nu5).map UInt32.toNat = some 0xc2d6d0b4 := rfl
  have nu6Specified : (Zcash.Network.branchId .nu6).map UInt32.toNat = some 0xc8e71055 := rfl
  have nu61Specified : (Zcash.Network.branchId .nu6_1).map UInt32.toNat = some 0x4dec4df0 := rfl
  have nu62Specified : (Zcash.Network.branchId .nu6_2).map UInt32.toNat = some 0x5437f330 := rfl
  have nu63Specified : (Zcash.Network.branchId .nu6_3).map UInt32.toNat = some 0x37a5165b := rfl
  have nu7Specified : (Zcash.Network.branchId .nu7).map UInt32.toNat = some 0x77190ad9 := rfl
  have nu5Branch : branchId .nu5 = 0xc2d6d0b4 := rfl
  have nu6Branch : branchId .nu6 = 0xc8e71055 := rfl
  have nu61Branch : branchId .nu6_1 = 0x4dec4df0 := rfl
  have nu62Branch : branchId .nu6_2 = 0x5437f330 := rfl
  have nu63Branch : branchId .nu6_3 = 0x37a5165b := rfl
  have nu7Branch : branchId .nu7 = 0x77190ad9 := rfl
  simp only [nu5Specified, nu6Specified, nu61Specified, nu62Specified, nu63Specified, nu7Specified,
    nu5Branch, nu6Branch, nu61Branch, nu62Branch, nu63Branch, nu7Branch, Option.some.injEq]

private theorem source_orderedPeaks (previous : Option Nat) (peaks : List HistoryPeak) :
    orderedPeaks previous peaks = true ↔ sourceOrderedPeaks previous peaks := by
  induction peaks generalizing previous with
  | nil => cases previous <;> simp [orderedPeaks, sourceOrderedPeaks]
  | cons peak peaks tail =>
      cases previous <;> simp [orderedPeaks, sourceOrderedPeaks, tail]

theorem historyWellFormed_success_source (history : History)
    (accepted : wellFormed history = true) : SourceHistoryWellFormed history := by
  simp only [wellFormed, expectedNodes, popCount, source_popCount,
    source_history_entry_bytes, Bool.and_eq_true, decide_eq_true_eq, source_orderedPeaks, and_assoc] at accepted
  obtain ⟨nonempty, nodes, count, bound, unique, ordered, entries⟩ := accepted
  refine ⟨nonempty, nodes, count, bound, unique, ordered, ?_⟩
  intro peak member
  have found := List.all_eq_true.mp entries peak member
  rw [Bool.and_eq_true] at found
  exact ⟨of_decide_eq_true found.1, of_decide_eq_true found.2⟩

def SourceHistoryHandoff (prepared : Prepared) (after : State) : Prop :=
  let consensus := prepared.before.profile.consensus
  let height := prepared.before.height + 1
  if historyRequired consensus height then
    ∃ history, after.history = some history ∧ history.branchId = branchId prepared.era ∧
      SourceHistoryWellFormed history ∧
        (if historyResets consensus height then history.leafCount = 1 else
          ∃ prior, prepared.before.history = some prior ∧ history.leafCount = prior.leafCount + 1)
  else after.history = none

/-- Header commitment selection is performed before the state installs a new
history epoch. In particular the Canopy activation commits the old Heartwood
root, not the newly reset tree. NU5 through NU6.1 commit the provider-produced
combined history-and-authorization value while still requiring the retained
parent history. -/
def SourceHeaderCommitment (prepared : Prepared) (saplingRoot : Hash32)
    (combined : Option Hash32 := none) : Prop :=
  let consensus := prepared.before.profile.consensus
  let height := prepared.before.height + 1
  match prepared.era with
  | .sprout | .overwinter => True
  | .sapling | .blossom => prepared.block.commitment = saplingRoot
  | .heartwood =>
      if consensus.activations.heartwood = some height then prepared.block.commitment = Hash32.zero
      else ∃ history, prepared.before.history = some history ∧ prepared.block.commitment = history.root
  | .canopy => ∃ history, prepared.before.history = some history ∧ prepared.block.commitment = history.root
  | .nu5 | .nu6 | .nu6_1 | .nu6_2 | .nu6_3 | .nu7 | .unsupportedNu7 => ∃ parent, prepared.before.history = some parent ∧
    combined = some prepared.block.commitment

def CanopyOldRootBeforeReset (prepared : Prepared) (after : State) : Prop :=
  let consensus := prepared.before.profile.consensus
  consensus.activations.canopy = some (prepared.before.height + 1) →
    prepared.era = .canopy →
      ∀ oldHistory, prepared.before.history = some oldHistory →
        prepared.block.commitment = oldHistory.root ∧
          ∃ newHistory, after.history = some newHistory ∧ newHistory.branchId = branchId .canopy ∧
            newHistory.leafCount = 1

/-- Genesis-derived provenance is an inductive fact, not an imported state
claim: every step is a concrete parent extension from a profile-bound root. -/
inductive GenesisDerived (profile : Profile) : State → Prop where
  | genesis (block : Block) (state : State) :
      GenesisOrigin profile block state → GenesisDerived profile state
  | extend (before after : State) (block : Block) :
      GenesisDerived profile before → ParentExtension before after block → GenesisDerived profile after

/-- Preparation retains the candidate, selected complete policy, and exact
primitive plan. -/
def PreparationBinding (state : State) (block : Block) (prepared : Prepared) : Prop :=
  prepared.before = state ∧ prepared.block = block ∧ prepared.era =
    (eraAt state.profile.consensus (state.height + 1)).getD .sprout ∧
      CanonicalPlan prepared

end Zcash.Validation.Historical
