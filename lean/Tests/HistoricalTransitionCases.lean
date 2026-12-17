module

public import Lean.Data.Json
public import Tests.HistoricalLegacyDifficulty
public import Zcash.Validation.Historical.Exec

public section

namespace Tests.HistoricalTransitionCases

open Lean
open Zcash.Types Zcash.Network.Historical Zcash.Upgrades.Historical
open Zcash.Validation.Historical Zcash.Primitives.Historical Zcash.Commitments.Historical

private def field (value : Json) (name : String) : Except String Json :=
  value.getObjVal? name

private def optionalField (value : Json) (name : String) : Except String (Option Json) :=
  match value.getObjVal? name with
  | .ok found => pure (some found)
  | .error _ => pure none

private def optionalStringField (value : Json) (name : String) : Except String (Option String) := do
  match ← optionalField value name with
  | none => pure none
  | some found => some <$> found.getStr?

private def optionalNaturalField (value : Json) (name : String) : Except String (Option Nat) := do
  match ← optionalField value name with
  | none => pure none
  | some found => some <$> found.getNat?

private def stringField (value : Json) (name : String) : Except String String :=
  value.getObjValAs? String name

private def naturalField (value : Json) (name : String) : Except String Nat :=
  value.getObjValAs? Nat name

private def booleanField (value : Json) (name : String) : Except String Bool :=
  value.getObjValAs? Bool name

private def array (value : Json) : Except String (List Json) := do
  pure (← value.getArr?).toList

private def decimal (value : Int) : Json := .str (toString value)
private def decimalNat (value : Nat) : Json := .str (toString value)

private def intText (value : String) : Except String Int :=
  match value.toInt? with
  | some number => pure number
  | none => throw s!"invalid decimal integer: {value}"

private def hashOfLabel (value : String) : Hash32 :=
  BitVec.ofNat 256 (value.toList.foldl (fun total character => total * 257 + character.toNat) 0)

private def hashJson (value : Hash32) : Json := decimalNat value.toNat

private def outPointJson (point : OutPoint) : Json :=
  Json.mkObj [("hash", hashJson point.hash), ("index", toJson point.index.toNat)]

private def pointOfText (value : String) : Except String OutPoint :=
  match value.splitOn ":" with
  | [label, index] =>
      match index.toNat? with
      | some index => pure { hash := hashOfLabel label, index := UInt32.ofNat index }
      | none => throw s!"invalid outpoint index: {value}"
  | _ => throw s!"outpoint must be label:index: {value}"

private def scriptFor : String → ByteArray
  | "op-return" => ⟨#[0x6a]⟩
  | _ => ⟨#[0x51]⟩

private def reasonName : RejectReason → String
  | .profile => "profile" | .blockShape => "block-shape" | .parent => "parent"
  | .headerVersion => "header-version" | .headerTime => "header-time" | .difficulty => "difficulty"
  | .pow => "pow" | .coinbase => "coinbase" | .bip34 => "bip34" | .founders => "founders"
  | .funding => "funding" | .transactionShape => "transaction-shape"
  | .transactionVersion => "transaction-version" | .timing => "timing" | .amount => "amount"
  | .orchardRestricted => "orchard-restricted" | .orchardProofLength => "orchard-proof-length"
  | .ironwoodProofLength => "ironwood-proof-length"
  | .duplicateInput => "duplicate-input-use" | .missingUtxo => "forward-or-missing-utxo"
  | .immatureCoinbase => "immature-coinbase" | .bip30 => "applicable-output-overwrite"
  | .shieldedBudget => "shielded-budget"
  | .unknownAnchor => "unknown-anchor" | .duplicateNullifier => "duplicate-nullifier"
  | .conservation => "conservation" | .subsidy => "subsidy" | .sigops => "sigops"
  | .commitment => "commitment" | .history => "history" | .receipt => "receipt-invalid"
  | .nativeInvalid => "negative-primitive-result"

private def eraName : Era → String
  | .sprout => "sprout" | .overwinter => "overwinter" | .sapling => "sapling"
  | .blossom => "blossom" | .heartwood => "heartwood" | .canopy => "canopy"
  | .nu5 => "nu5" | .nu6 => "nu6" | .nu6_1 => "nu6-1" | .nu6_2 => "nu6-2"
  | .nu6_3 => "nu6-3" | .nu7 | .unsupportedNu7 => "nu7"

private def branchText : Era → String
  | .nu5 => "c2d6d0b4"
  | .nu6 => "c8e71055"
  | .nu6_1 => "4dec4df0"
  | .nu6_2 => "5437f330"
  | .nu6_3 => "37a5165b"
  | .nu7 => "77190ad9"
  | .canopy => "e9ff75a6"
  | era => toString (branchId era)

private def historyBranchText (branch : Nat) : String :=
  if branch = branchId .nu5 then "c2d6d0b4"
  else if branch = branchId .nu6 then "c8e71055"
  else if branch = branchId .nu6_1 then "4dec4df0"
  else if branch = branchId .nu6_2 then "5437f330"
  else if branch = branchId .nu6_3 then "37a5165b"
  else if branch = branchId .nu7 then "77190ad9"
  else if branch = branchId .canopy then "e9ff75a6"
  else toString branch

private def selected (profile : Profile) (parentHeight candidateHeight : Nat) : Except String Policy := do
  match selectPolicy profile ⟨⟨parentHeight⟩, candidateHeight⟩ with
  | .selected policy => pure policy
  | .unsupportedNu7 => throw "unsupported nu7"
  | .unsupportedNu8 => throw "unsupported nu8"
  | .unresolvedCandidate => throw "unresolved candidate context"
  | .invalidDeployment => throw "invalid deployment"

private def fixedBlock : Block := {
  rawSha256 := 1, hash := 2, parentHash := 0, version := 4, time := 900,
  nBits := 0x0300ffff, merkleRoot := 3, commitment := 4, rawSize := 100, transactions := [] }

private def modelState (profile : Profile) (parentHeight : Nat) : State :=
  { genesisState profile fixedBlock 0 with height := parentHeight, tip := 0, headers := #[] }

private def contextJson (profile : Profile) (parentHeight candidateHeight : Nat) : Json :=
  Json.mkObj [("profile", toJson profile.profileId), ("parentHeight", toJson parentHeight),
    ("candidateHeight", toJson candidateHeight)]

private def outputJson (output : Output) : Json :=
  Json.mkObj [("value", decimal output.value), ("script", toJson (output.scriptPubKey.data.map UInt8.toNat))]

private def transactionJson (transaction : Transaction) : Json :=
  Json.mkObj [("hash", hashJson transaction.hash), ("version", toJson transaction.version),
    ("inputs", toJson (transaction.inputs.map fun input => outPointJson input.point)),
    ("outputs", toJson (transaction.outputs.map outputJson))]

private def utxoJsonAt (point : OutPoint) (utxo : Utxo) : Json :=
  Json.mkObj [("point", outPointJson point), ("output", outputJson utxo.output),
    ("originHeight", toJson utxo.originHeight), ("coinbase", toJson utxo.coinbase),
    ("originVersion", toJson utxo.originVersion)]

private def utxoJson (utxo : Utxo) : Json :=
  utxoJsonAt utxo.point utxo

private def utxoTableJson (table : UtxoTable) : Json :=
  toJson (table.toList.map fun (point, utxo) => utxoJsonAt point utxo)

private def decodeOutput (value : Json) : Except String Output := do
  let text ← stringField value "value"
  let script ← stringField value "scriptClass"
  unless script == "op-true" || script == "op-return" do throw s!"unknown supplied script class: {script}"
  return { value := ← intText text, scriptPubKey := scriptFor script }

private def transactionOf (txid : String) (inputs : List TxInput) (outputs : List Output) :
    Except String Transaction :=
  if bound : outputs.length ≤ UInt32.size then
    return {
      hash := hashOfLabel txid, version := 5, overwintered := true, versionGroupId := 0x26a7270a,
      expiryHeight := 0, rawSize := 100, lockTime := 0, inputs, outputs, outputsBounded := bound,
      joinSplits := [], saplingBalance := 0, saplingSpends := [], saplingCommitments := [],
      orchard := none, consensusBranchId := some (branchId .nu5), authDigest := some 1 }
  else throw "output index exceeds u32"

private def decodeTransaction (value : Json) : Except String Transaction := do
  let txid ← stringField value "txid"
  let inputs ← (← array (← field value "inputs")).mapM fun input => do
    return ⟨← pointOfText (← input.getStr?), 0xffffffff, ByteArray.empty⟩
  let outputs ← (← array (← field value "outputs")).mapM decodeOutput
  transactionOf txid inputs outputs

private def decodeOutputTransaction (value : Json) : Except String Transaction := do
  let txid ← stringField value "txid"
  let outputs ← (← array (← field value "outputs")).mapM decodeOutput
  transactionOf txid [] outputs

private def decodeUtxo (value : Json) : Except String Utxo := do
  let point ← pointOfText (← stringField value "outpoint")
  let output ← decodeOutput value
  let originHeight ← naturalField value "originHeight"
  let coinbase ← booleanField value "coinbase"
  let originVersion ← naturalField value "originVersion"
  return { point, output, originHeight, coinbase, originVersion := Int.ofNat originVersion }

private def decodeUtxos (input : Json) : Except String (UtxoTable × List Utxo) := do
  let footprint ← field input "footprint"
  let values ← array (← field footprint "utxos")
  let rows ← values.mapM decodeUtxo
  let table := rows.foldl (init := (∅ : UtxoTable)) fun table row => table.insert row.point row
  unless table.size == rows.length do throw "duplicate supplied UTXO"
  return (table, rows)

private def inputContext (input : Json) : Except String (Nat × Nat) := do
  let context ← field input "effectiveContext"
  return (← naturalField context "parentHeight", ← naturalField context "candidateHeight")

private def syntheticHistory (branch : Nat) (root : Hash32) (leafCount : Nat := 1) : History :=
  {
    branchId := branch
    leafCount
    nodeCount := 2 * leafCount - popCount leafCount
    root
    peaks := #[{ index := 0, entry := ⟨Array.replicate (entryBytes branch) 0⟩ }]
  }


private def receiptJob (kind : JobKind) (height txIndex : Nat) (parentHash blockHash rawSha256 : Hash32)
    (profileSha256 : String) : Job :=
  { kind, height, parentHash, blockHash, rawSha256, profileSha256, txIndex, joinSplitIndex := 0,
    previousOutputs := [], sproutFrontier := ByteArray.empty, saplingFrontier := ByteArray.empty,
    sproutAnchorTrees := [], history := none }

private def scriptReceipt (job : Job) (ok : Bool := true) : Receipt :=
  { job, ok, code := if ok then .ok else .script, sigops := 0, merkleRoot := none, mutated := false,
    sproutRoot := none, sproutFrontier := none, saplingRoot := none, saplingFrontier := none,
    anchorTrace := [], history := none, recoveredOutputs := [], proofs := 0, spendSignatures := 0,
    bindingSignatures := 0 }

private def historyReceipt (job : Job) (history : History) : Receipt :=
  { job, ok := true, code := .ok, sigops := 0, merkleRoot := none, mutated := false,
    sproutRoot := none, sproutFrontier := none, saplingRoot := none, saplingFrontier := none,
    anchorTrace := [], history := some history, recoveredOutputs := [], proofs := 0,
    spendSignatures := 0, bindingSignatures := 0 }

private def historyAuthReceipt (job : Job) (commitment : Hash32) : Receipt :=
  { job, ok := true, code := .ok, sigops := 0, merkleRoot := none, mutated := false,
    sproutRoot := none, sproutFrontier := none, saplingRoot := none, saplingFrontier := none,
    anchorTrace := [], history := none, recoveredOutputs := [], proofs := 0,
    spendSignatures := 0, bindingSignatures := 0, blockCommitment := some commitment }

private def preparedFor (_profile : Profile) (before : State) (block : Block) (policy : Policy)
    (jobs : List Job) (candidateUtxos : UtxoTable := before.utxos) : Prepared :=
  { block, before, era := policy.era, candidateUtxos,
    candidateSproutNullifiers := before.sprout.nullifiers,
    candidateSaplingNullifiers := before.sapling.nullifiers, scriptContexts := [], feeTotal := 0,
    deferredNetChange := 0, sproutDelta := 0, saplingDelta := 0, transparentDelta := 0,
    totalSubsidy := blockSubsidy policy.rewards.emission before.profile.consensus.subsidy (before.height + 1)
    sproutCommitments := 0, saplingCommitments := 0, jobs,
    candidateOrchardNullifiers := before.orchard.nullifiers, orchardDelta := 0, orchardCommitments := 0 }

private def transitionCoinbase (profile : Profile) (height : Nat) (policy : Policy) :
    Except String Transaction := do
  let subsidy := blockSubsidy policy.rewards.emission profile.consensus.subsidy height
  let funding : List Output := (activeFundingPayments policy.rewards profile.consensus height subsidy).map fun payment =>
    { value := payment.value, scriptPubKey := payment.recipient.scriptPubKey }
  let claim := subsidy - deferredNetChange policy.rewards profile.consensus height subsidy
  let miner := claim - funding.foldl (init := 0) fun total output => total + output.value
  let outputs := { value := miner, scriptPubKey := ⟨#[0x51]⟩ } :: funding
  if bound : outputs.length ≤ UInt32.size then
    pure {
      hash := 101, version := 4, overwintered := true, versionGroupId := 0x892f2085,
      expiryHeight := height, rawSize := 100, lockTime := 0,
      inputs := [⟨⟨0, 0xffffffff⟩, 0xffffffff, bip34Prefix height⟩],
      outputs, outputsBounded := bound, joinSplits := [], saplingBalance := 0, saplingSpends := [],
      saplingCommitments := [], orchard := none, consensusBranchId := none, authDigest := none }
  else throw "funding outputs exceed u32"

private def transitionState (profile : Profile) (parentHeight : Nat) : State :=
  let initial := modelState profile parentHeight
  { initial with
    history := some (syntheticHistory (branchId .canopy) 44)
    transparentValueBalance := 101
    sprout := { initial.sprout with valueBalance := 202 }
    sapling := { initial.sapling with valueBalance := 303 }
    orchard := { initial.orchard with active := true, valueBalance := 404 }
    deferredValueBalance := 505 }

private def transitionBlock (profile : Profile) (before : State) (height : Nat) (policy : Policy) :
    Except String Block := do
  let coinbase ← transitionCoinbase profile height policy
  let nBits := (Tests.HistoricalLegacyDifficulty.expectedLegacyBits profile.consensus.pow policy.spacing
    before.height before.headers fixedBlock.time).getD fixedBlock.nBits
  pure { fixedBlock with
    hash := hashOfLabel "healthy-281"
    parentHash := before.tip
    nBits
    commitment := 66
    transactions := [coinbase]
  }

private def continuationBlock (profile : Profile) (before : State) (height : Nat) (policy : Policy)
    (parentPoint : OutPoint) (label : String) : Except String Block := do
  let base ← transitionBlock profile before height policy
  let candidateHash := hashOfLabel label
  let ordinary : Transaction := {
    hash := candidateHash
    version := 4
    overwintered := true
    versionGroupId := 0x892f2085
    expiryHeight := 0
    rawSize := 100
    lockTime := 0
    inputs := [⟨parentPoint, 0xffffffff, ByteArray.empty⟩]
    outputs := [⟨1, ⟨#[0x51]⟩⟩]
    outputsBounded := by change 1 ≤ UInt32.size; decide
    joinSplits := []
    saplingBalance := 0
    saplingSpends := []
    saplingCommitments := []
    orchard := none
    consensusBranchId := none
    authDigest := none
  }
  pure { base with hash := candidateHash, rawSha256 := candidateHash, transactions := base.transactions ++ [ordinary] }

private def nextHistory (before : State) (policy : Policy) : History :=
  let leafCount := if policy.history.reset then 1 else
    (before.history.map (fun history => history.leafCount + 1)).getD 1
  syntheticHistory policy.history.branch 77 leafCount

private def successfulReceipt (before : State) (block : Block) (policy : Policy) (job : Job) : Receipt :=
  match job.kind with
  | .header => { scriptReceipt job with merkleRoot := some block.merkleRoot }
  | .sproutAppend => { scriptReceipt job with
      sproutRoot := some before.sprout.current.root
      sproutFrontier := some before.sprout.current.frontier }
  | .saplingAppend => { scriptReceipt job with
      saplingRoot := some before.sapling.current.root
      saplingFrontier := some before.sapling.current.frontier }
  | .orchardAppend => { scriptReceipt job with
      orchardRoot := some before.orchard.current.root
      orchardFrontier := some before.orchard.current.frontier }
  | .ironwoodAppend => { scriptReceipt job with
      ironwoodRoot := some before.ironwood.current.root
      ironwoodFrontier := some before.ironwood.current.frontier }
  | .historyAuthCommitment => historyAuthReceipt job block.commitment
  | .historyAppend => historyReceipt job (nextHistory before policy)
  | _ => scriptReceipt job

private def transitionCompletion (before : State) (policy : Policy) (commitment : Hash32) : Completion :=
  { sigops := 0, sprout := before.sprout.current, sapling := before.sapling.current, trace := [],
    history := some (nextHistory before policy), recovered := [],
    orchard := before.orchard.current, ironwood := before.ironwood.current,
    blockCommitment := some commitment }

private def transitionAccept (profile : Profile) (before : State) (height : Nat) (policy : Policy)
    (jobs : List Job := []) (candidateUtxos : UtxoTable := before.utxos) : Except String State := do
  let block ← transitionBlock profile before height policy
  let prepared := preparedFor profile before block policy jobs candidateUtxos
  (acceptPrepared prepared (transitionCompletion before policy block.commitment)).mapError reasonName

private def upgrade (profile : Profile) (input : Json) : Except String (Json × Json) := do
  let (parentHeight, candidateHeight) ← inputContext input
  let candidate ← field input "candidate"
  let transaction ← field candidate "transaction"
  let format ← stringField transaction "format"
  let requestedBranch ← optionalStringField transaction "authorizationBranch"
  let requestedAuthDigest ← optionalNaturalField transaction "authDigest"
  let claimedHeight ← optionalNaturalField candidate "claimedHeight"
  let version ← match format with
    | "v4" => pure 4
    | "v5" => pure 5
    | "v6" => pure 6
    | _ => throw s!"unknown supplied transaction format: {format}"
  let branch ← match requestedBranch with
    | none => pure none
    | some "c8e71055" => pure (some (branchId .nu6))
    | some "c2d6d0b4" => pure (some (branchId .nu5))
    | some "4dec4df0" => pure (some 0x4dec4df0)
    | some "5437f330" => pure (some (branchId .nu6_2))
    | some "37a5165b" => pure (some (branchId .nu6_3))
    | some requested => throw s!"unknown supplied branch: {requested}"
  let authDigest ← match requestedAuthDigest with
    | none => pure none
    | some digest => pure (some (BitVec.ofNat 256 digest))
  let transaction : Transaction := {
    hash := 17, version, overwintered := true,
    versionGroupId := if version = 5 then 0x26a7270a else if version = 6 then 0xd884b698 else 0x892f2085,
    expiryHeight := 0, rawSize := 100, lockTime := 0,
    inputs := [⟨⟨1, 0⟩, 0xffffffff, ByteArray.empty⟩],
    outputs := [⟨1, ⟨#[0x51]⟩⟩], outputsBounded := by decide,
    joinSplits := [], saplingBalance := 0, saplingSpends := [], saplingCommitments := [], orchard := none,
    consensusBranchId := branch, authDigest }
  let activations := profile.consensus.activations
  let decoded := Json.mkObj [("context", contextJson profile parentHeight candidateHeight),
    ("activations", Json.mkObj [("nu5", toJson activations.nu5), ("nu6", toJson activations.nu6),
      ("nu6_1", toJson activations.nu6_1), ("nu6_2", toJson activations.nu6_2),
      ("nu6_3", toJson activations.nu6_3), ("nu7", toJson activations.nu7)]),
    ("claimedHeight", match claimedHeight with | some height => toJson height | none => .null),
    ("version", toJson transaction.version),
    ("branch", match transaction.consensusBranchId with | some value => toJson value | none => .null),
    ("authDigest", match transaction.authDigest with | some value => hashJson value | none => .null)]
  match selectPolicy profile ⟨⟨parentHeight⟩, candidateHeight⟩ with
  | .unsupportedNu7 =>
      let state := modelState profile parentHeight
      let coinbase := { transaction with inputs := [⟨⟨0, 0xffffffff⟩, 0xffffffff,
        bip34Prefix (claimedHeight.getD candidateHeight)⟩] }
      let block := { fixedBlock with parentHash := state.tip, transactions := [coinbase] }
      match (workerPrepare (.ready state none) block 900).2 with
      | .unsupported .nu7 =>
          return (decoded, Json.mkObj [("stage", "prepare"), ("outcome", "unsupported"),
            ("reason", "nu7"), ("nativeJobs", .arr #[]), ("state", "not-installed"),
            ("selectedHeight", toJson candidateHeight),
            ("claimedHeight", toJson (claimedHeight.getD candidateHeight)),
            ("nativeCrypto", "not-executed-supplied-context")])
      | .prepared jobs =>
          return (decoded, Json.mkObj [("stage", "prepare"), ("outcome", "prepared"),
            ("nativeJobCount", toJson jobs.length),
            ("nativeCrypto", "not-executed-supplied-context")])
      | _ => throw "unexpected cutoff worker response"
  | .unsupportedNu8 => throw "unsupported nu8"
  | .unresolvedCandidate =>
      return (decoded, Json.mkObj [("stage", "policy-selection"), ("outcome", "unsupported"),
        ("reason", "unresolved-candidate-context"), ("nativeJobs", .arr #[]),
        ("nativeCrypto", "not-executed-supplied-context")])
  | .invalidDeployment => throw "invalid deployment"
  | .selected policy =>
      match transactionChecks profile.consensus policy candidateHeight 900 transaction with
      | .ok _ =>
          return (decoded, Json.mkObj [("stage", "policy-selection"), ("outcome", "accept"),
            ("policy", Json.mkObj [("era", eraName policy.era), ("branchId", branchText policy.era),
              ("format", toJson s!"v{transaction.version}"), ("historyReset", policy.history.reset)]),
            ("nativeCrypto", "not-executed-supplied-context")])
      | .error reason =>
          return (decoded, Json.mkObj [("stage", "prepare"), ("outcome", "reject"),
            ("reason", reasonName reason), ("selectedBranchId", branchText policy.era),
            ("state", "not-installed"), ("nativeCrypto", "not-executed-supplied-context")])

private def orchardRestriction (profile : Profile) (input : Json) : Except String (Json × Json) := do
  let height ← naturalField input "effectiveHeight"
  let consensus := profile.consensus
  let decoded := Json.mkObj [
    ("height", toJson height),
    ("restrictionStart", toJson consensus.orchardRestrictionStart),
    ("nu6_2Activation", toJson consensus.activations.nu6_2),
    ("nu6_3Activation", toJson consensus.activations.nu6_3)]
  pure (decoded, Json.mkObj [
    ("stage", "orchard-restriction"),
    ("outcome", "accepted"),
    ("disabled", orchardActionsDisabled consensus height),
    ("nativeCrypto", "not-executed-supplied-context")])

/-- Narrow policy probe for actual serialized Orchard proof bytes. It invokes
the same transaction checker as preparation while retaining only the fields
that distinguish bundle absence, action count, flags, proof length, and
coinbase expiry handling. -/
private def orchardProofLength (profile : Profile) (input : Json) : Except String (Json × Json) := do
  let effectiveHeight ← naturalField input "effectiveHeight"
  unless effectiveHeight > 0 do throw "effective height must have a parent"
  let coinbase ← booleanField input "coinbase"
  let policy ← selected profile (effectiveHeight - 1) effectiveHeight
  let orchardInput ← field input "orchard"
  let orchard ← match orchardInput with
    | .null => pure none
    | value => do
        let actions ← naturalField value "actions"
        let proofLength ← naturalField value "proofLength"
        let enableSpends ← booleanField value "enableSpends"
        let enableOutputs ← booleanField value "enableOutputs"
        unless proofLength ≤ 4_294_967_295 do throw "proof length exceeds u32"
        unless actions < 65536 do throw "action count exceeds u16"
        pure (some {
          enableSpends
          enableOutputs
          valueBalance := 0
          anchor := Zcash.Pools.Orchard.Historical.emptyRoot
          actions := (List.range actions).map fun index => {
            nullifier := BitVec.ofNat 256 (index + 1)
            commitment := BitVec.ofNat 256 (index + 100_000) }
          proofLength
        })
  let inputs := if coinbase then
    [⟨⟨Hash32.zero, 0xffffffff⟩, 0xffffffff, bip34Prefix effectiveHeight⟩]
  else [⟨⟨1, 0⟩, 0xffffffff, ByteArray.empty⟩]
  let transaction : Transaction := {
    hash := 17
    version := 5
    overwintered := true
    versionGroupId := 0x26a7270a
    expiryHeight := if coinbase then effectiveHeight else 0
    rawSize := 100
    lockTime := 0
    inputs
    outputs := [⟨1, ⟨#[0x51]⟩⟩]
    outputsBounded := by decide
    joinSplits := []
    saplingBalance := 0
    saplingSpends := []
    saplingCommitments := []
    orchard
    consensusBranchId := some (branchId policy.era)
    authDigest := some 1
  }
  let orchardDecoded : Json := match orchard with
    | none => .null
    | some bundle => Json.mkObj [
      ("actions", toJson bundle.actions.length), ("proofLength", toJson bundle.proofLength),
      ("enableSpends", toJson bundle.enableSpends), ("enableOutputs", toJson bundle.enableOutputs)]
  let decoded := Json.mkObj [
    ("context", contextJson profile (effectiveHeight - 1) effectiveHeight),
    ("effectiveHeight", toJson effectiveHeight),
    ("orchard", orchardDecoded),
    ("coinbase", toJson coinbase),
    ("selectedEra", toJson (eraName policy.era)),
    ("orchardCanonicalProofs", toJson policy.orchardCanonicalProofs)]
  match transactionChecks profile.consensus policy effectiveHeight 900 transaction with
  | .ok _ => pure (decoded, Json.mkObj [
    ("stage", "transaction-checks"), ("outcome", "accept"),
    ("nativeCrypto", "not-executed-supplied-context")])
  | .error reason => pure (decoded, Json.mkObj [
    ("stage", "transaction-checks"), ("outcome", "reject"), ("reason", reasonName reason),
    ("nativeCrypto", "not-executed-supplied-context")])

private def orderedUtxo (profile : Profile) (input : Json) : Except String (Json × Json) := do
  let (parentHeight, candidateHeight) ← inputContext input
  let transactions ← (← array (← field input "transactions")).mapM decodeTransaction
  let (utxos, _) ← decodeUtxos input
  let policy ← selected profile parentHeight candidateHeight
  let before := { modelState profile parentHeight with utxos }
  let fold : Fold := {
    utxos := utxos
    sproutNullifiers := before.sprout.nullifiers
    saplingNullifiers := before.sapling.nullifiers
    contextsRev := [[]]
    fees := 0
    sproutValueDelta := 0
    saplingValueDelta := 0
    transparentValueDelta := 0
    orchardNullifiers := before.orchard.nullifiers
    orchardValueDelta := 0
  }
  let decoded := Json.mkObj [("context", contextJson profile parentHeight candidateHeight),
    ("utxos", utxoTableJson utxos), ("transactions", toJson (transactions.map transactionJson))]
  match applyOrdinaries before policy candidateHeight 900 fold transactions with
  | .ok after =>
      return (decoded, Json.mkObj [("stage", "state-preparation"), ("outcome", "accept"),
        ("feeTotal", decimal after.fees), ("utxosAfter", utxoTableJson after.utxos),
        ("nativeCrypto", "not-executed-supplied-context")])
  | .error reason =>
      return (decoded, Json.mkObj [("stage", "state-preparation"), ("outcome", "reject"),
        ("reason", reasonName reason), ("state", "not-installed"), ("stateUnchanged", true),
        ("utxosAfter", utxoTableJson utxos),
        ("nativeCrypto", "not-executed-supplied-context")])

private def maturity (profile : Profile) (input : Json) : Except String (Json × Json) := do
  let context ← field input "effectiveContext"
  let height ← naturalField context "candidateHeight"
  let policyName ← stringField context "policy"
  let utxoValue ← field input "utxo"
  let utxo ← decodeUtxo utxoValue
  let maturity := if policyName == "private-package-one" && 200 ≤ height then 101 else profile.consensus.subsidy.coinbaseMaturity
  let localProfile := { profile with consensus := { profile.consensus with subsidy := { profile.consensus.subsidy with coinbaseMaturity := maturity } } }
  let point := utxo.point
  let transaction : Transaction := {
    hash := 18, version := 4, overwintered := true, versionGroupId := 0x892f2085, expiryHeight := 0,
    rawSize := 100, lockTime := 0, inputs := [⟨point, 0xffffffff, ByteArray.empty⟩],
    outputs := [⟨utxo.output.value - 1, ⟨#[0x51]⟩⟩], outputsBounded := by change 1 ≤ UInt32.size; decide, joinSplits := [],
    saplingBalance := 0, saplingSpends := [], saplingCommitments := [], orchard := none,
    consensusBranchId := none, authDigest := none }
  let decoded := Json.mkObj [("candidateHeight", toJson height), ("utxo", utxoJson utxo),
    ("requiredMaturity", toJson localProfile.consensus.subsidy.coinbaseMaturity)]
  match spendInputs localProfile.consensus height transaction ((∅ : UtxoTable).insert point utxo) [⟨point, 0xffffffff, ByteArray.empty⟩] with
  | .ok _ => return (decoded, Json.mkObj [("stage", "state-preparation"), ("outcome", "accept"),
      ("age", decimalNat (height - utxo.originHeight)), ("requiredMaturity", decimalNat maturity),
      ("nativeCrypto", "not-executed-supplied-context")])
  | .error reason => return (decoded, Json.mkObj [("stage", "state-preparation"), ("outcome", "reject"),
      ("reason", reasonName reason), ("state", "not-installed"),
      ("age", decimalNat (height - utxo.originHeight)), ("requiredMaturity", decimalNat maturity),
      ("nativeCrypto", "not-executed-supplied-context")])

private def createdIndices (transaction : Transaction) (table : UtxoTable) : List Nat :=
  (List.range transaction.outputs.length).filterMap fun index =>
    let point : OutPoint := ⟨transaction.hash, UInt32.ofNat index⟩
    if table[point]?.isSome then some index else none

private def linkedMaturity (profile : Profile) (input : Json) : Except String (Json × Json) := do
  let context ← field input "effectiveContext"
  let creationHeight ← naturalField context "creationHeight"
  let candidateHeight ← naturalField context "candidateHeight"
  let creation ← decodeOutputTransaction (← field input "creation")
  let selectedIndex ← naturalField input "selectedOutputIndex"
  unless selectedIndex < creation.outputs.length do throw "selected output index is outside creation outputs"
  let point : OutPoint := ⟨creation.hash, UInt32.ofNat selectedIndex⟩
  let spendBase ← decodeOutputTransaction (← field input "spend")
  let spend := { spendBase with inputs := [⟨point, 0xffffffff, ByteArray.empty⟩] }
  let (created, createdValue) := addOutputs creation creationHeight true 0 (∅ : UtxoTable) 0 creation.outputs
    (by simpa using creation.outputsBounded)
  let decoded := Json.mkObj [("creationHeight", toJson creationHeight),
    ("candidateHeight", toJson candidateHeight), ("coinbase", true),
    ("requiredMaturity", toJson profile.consensus.subsidy.coinbaseMaturity),
    ("selectedOutputIndex", toJson selectedIndex),
    ("creation", transactionJson creation), ("spend", transactionJson spend)]
  match spendInputs profile.consensus candidateHeight spend created spend.inputs with
  | .ok (remaining, _, spentValue, spentCoinbase) =>
      let (after, _) := addOutputs spend candidateHeight false 0 remaining 0 spend.outputs
        (by simpa using spend.outputsBounded)
      return (decoded, Json.mkObj [("stage", "state-preparation"), ("outcome", "accept"),
        ("createdOutputValue", decimal createdValue),
        ("createdIndices", toJson (createdIndices creation created)),
        ("utxosCreated", utxoTableJson created),
        ("spentInputValue", decimal spentValue), ("spentCoinbase", toJson spentCoinbase),
        ("utxosAfter", utxoTableJson after),
        ("nativeCrypto", "not-executed-supplied-context")])
  | .error reason =>
      return (decoded, Json.mkObj [("stage", "state-preparation"), ("outcome", "reject"),
        ("reason", reasonName reason), ("state", "not-installed"), ("stateUnchanged", true),
        ("createdOutputValue", decimal createdValue),
        ("createdIndices", toJson (createdIndices creation created)),
        ("utxosCreated", utxoTableJson created),
        ("utxosAfter", utxoTableJson created),
        ("nativeCrypto", "not-executed-supplied-context")])

private def outputIndexing (input : Json) : Except String (Json × Json) := do
  let candidateHeight ← naturalField (← field input "effectiveContext") "candidateHeight"
  let transaction ← decodeOutputTransaction (← field input "transaction")
  let (table, total) := addOutputs transaction candidateHeight false 0 (∅ : UtxoTable) 0 transaction.outputs
    (by simpa using transaction.outputsBounded)
  return (Json.mkObj [("candidateHeight", toJson candidateHeight), ("transaction", transactionJson transaction)],
    Json.mkObj [("stage", "state-preparation"), ("outcome", "accept"),
      ("trackedOutputValue", decimal total), ("createdIndices", toJson (createdIndices transaction table)),
      ("utxosAfter", utxoTableJson table),
      ("nativeCrypto", "not-executed-supplied-context")])

private def overwrite (input : Json) : Except String (Json × Json) := do
  let transactions ← (← array (← field input "transactions")).mapM decodeTransaction
  let (utxos, _) ← decodeUtxos input
  let safe := noBip30Overwrite utxos transactions
  return (Json.mkObj [("utxos", utxoTableJson utxos), ("transactions", toJson (transactions.map transactionJson))],
    if safe then Json.mkObj [("stage", "state-preparation"), ("outcome", "accept"),
      ("nativeCrypto", "not-executed-supplied-context")]
    else Json.mkObj [("stage", "state-preparation"), ("outcome", "reject"),
      ("reason", "applicable-output-overwrite"), ("state", "not-installed"),
      ("nativeCrypto", "not-executed-supplied-context")])

private def decodeReceiptJob (value : Json) : Except String Job := do
  let kindText ← stringField value "kind"
  unless kindText == "scripts" do throw "only supplied script receipt jobs are runnable"
  let height ← naturalField value "height"
  let parentHash ← hashOfLabel <$> stringField value "parentHash"
  let blockHash ← hashOfLabel <$> stringField value "blockHash"
  let rawSha256 ← hashOfLabel <$> stringField value "rawSha256"
  let profileSha256 ← stringField value "profileSha256"
  let txIndex ← naturalField value "txIndex"
  let joinSplitIndex ← naturalField value "joinSplitIndex"
  return { receiptJob .scripts height txIndex parentHash blockHash rawSha256 profileSha256 with joinSplitIndex }

private def decodeReceipt (value : Json) : Except String Receipt := do
  let job ← decodeReceiptJob (← field value "job")
  let ok ← booleanField value "ok"
  let code ← match ← stringField value "code" with
    | "ok" => pure NativeCode.ok
    | "script" => pure NativeCode.script
    | _ => throw "unsupported supplied native result code"
  return { scriptReceipt job ok with code }

private def receiptJobJson (job : Job) : Json :=
  Json.mkObj [("kind", if job.kind == .scripts then "scripts" else "not-scripts"),
    ("height", toJson job.height), ("parentHash", hashJson job.parentHash),
    ("blockHash", hashJson job.blockHash), ("rawSha256", hashJson job.rawSha256),
    ("profileSha256", toJson job.profileSha256), ("txIndex", toJson job.txIndex),
    ("joinSplitIndex", toJson job.joinSplitIndex)]

private def receiptJson (receipt : Receipt) : Json :=
  Json.mkObj [("job", receiptJobJson receipt.job), ("ok", toJson receipt.ok),
    ("code", if receipt.code == .ok then "ok" else if receipt.code == .script then "script" else "other")]

private def receiptPrepared (profile : Profile) (jobs : List Job) : Prepared :=
  let before := modelState profile 279
  let chosen := match selectPolicy profile ⟨⟨279⟩, 280⟩ with
    | .selected value => value
    | _ => policy profile.consensus 280 .nu6
  preparedFor profile before fixedBlock chosen jobs

private def receipts (profile : Profile) (input : Json) : Except String (Json × Json) := do
  let preparedValue ← field input "prepared"
  let planned ← (← array (← field preparedValue "jobs")).mapM decodeReceiptJob
  let results ← (← array (← field input "receipts")).mapM decodeReceipt
  let prepared := receiptPrepared profile planned
  let decoded := Json.mkObj [("planned", toJson (planned.map receiptJobJson)),
    ("receipts", toJson (results.map receiptJson))]
  match completeReceipts prepared planned results 0 with
  | .ok _ => return (decoded, Json.mkObj [("stage", "receipt-validation"), ("outcome", "accept"),
      ("coverage", Json.mkObj [("plannedJobs", decimalNat planned.length), ("receipts", decimalNat results.length), ("ordered", true)]),
      ("nativeCrypto", "not-executed-supplied-context")])
  | .error _ => return (decoded, Json.mkObj [("stage", "receipt-validation"), ("outcome", "reject"),
      ("reason", "receipt-invalid"), ("state", "candidate-not-installed"),
      ("nativeCrypto", "not-executed-supplied-context")])

private def historyInput (job : Option Job) : Json :=
  match job with
  | some value => if value.history.isSome then "parent-history" else .null
  | none => .null

private def historyTransition (profile : Profile) (input : Json) : Except String (Json × Json) := do
  let (parentHeight, candidateHeight) ← inputContext input
  let policy ← selected profile parentHeight candidateHeight
  let state ← field input "stateBefore"
  let pools ← field state "poolBalances"
  let history ← field state "history"
  let leafCount ← naturalField history "leafCount"
  let branch ← naturalField history "branch"
  let initial := modelState profile parentHeight
  let before := { initial with
    history := some (syntheticHistory branch 44 leafCount)
    transparentValueBalance := ← intText (← stringField pools "transparent")
    sprout := { initial.sprout with valueBalance := ← intText (← stringField pools "sprout") }
    sapling := { initial.sapling with valueBalance := ← intText (← stringField pools "sapling") }
    orchard := { initial.orchard with active := true, valueBalance := ← intText (← stringField pools "orchard") }
    deferredValueBalance := ← intText (← stringField pools "deferred") }
  let some parentHistory := before.history | throw "expected supplied parent history"
  let jobs := buildJobs before fixedBlock policy []
  let commitment := jobs.find? (fun job => job.kind == .historyAuthCommitment)
  let append := jobs.find? (fun job => job.kind == .historyAppend)
  let decoded := Json.mkObj [("context", contextJson profile parentHeight candidateHeight),
    ("history", Json.mkObj [("branch", toJson parentHistory.branchId), ("leafCount", toJson parentHistory.leafCount)]),
    ("poolBalances", Json.mkObj [("transparent", decimal before.transparentValueBalance),
      ("sprout", decimal before.sprout.valueBalance), ("sapling", decimal before.sapling.valueBalance),
      ("orchard", decimal before.orchard.valueBalance), ("deferred", decimal before.deferredValueBalance)])]
  if commitment.any (fun job => job.history.isSome) && append.any (fun job => job.history.isNone) then
    match transitionAccept profile before candidateHeight policy with
    | .ok after => match after.history with
      | some history =>
          return (decoded, Json.mkObj [("stage", "state-installation"), ("outcome", "accept"),
            ("commitmentHistoryInput", historyInput commitment), ("appendHistoryInput", historyInput append),
            ("historyAfter", Json.mkObj [("branchId", historyBranchText history.branchId),
              ("leafCount", decimalNat history.leafCount)]),
            ("poolBalancesAfter", Json.mkObj [("transparent", decimal after.transparentValueBalance),
              ("sprout", decimal after.sprout.valueBalance), ("sapling", decimal after.sapling.valueBalance),
              ("orchard", decimal after.orchard.valueBalance), ("deferred", decimal after.deferredValueBalance)]),
            ("nativeCrypto", "not-executed-supplied-context")])
      | none =>
          return (decoded, Json.mkObj [("stage", "state-installation"), ("outcome", "reject"),
            ("reason", "history-not-installed"), ("nativeCrypto", "not-executed-supplied-context")])
    | .error reason =>
        return (decoded, Json.mkObj [("stage", "state-installation"), ("outcome", "reject"),
          ("reason", reason), ("nativeCrypto", "not-executed-supplied-context")])
  else return (decoded, Json.mkObj [("stage", "job-planning"), ("outcome", "reject"),
    ("reason", "history-job-split"), ("commitmentHistoryInput", historyInput commitment),
    ("appendHistoryInput", historyInput append), ("nativeCrypto", "not-executed-supplied-context")])

private def sameSproutState (left right : SproutState) : Bool :=
  left.current == right.current &&
    left.anchors == right.anchors &&
    left.nullifiers == right.nullifiers &&
    left.valueBalance == right.valueBalance

private def sameNotePoolState (left right : NotePoolState) : Bool :=
  left.active == right.active &&
    left.current == right.current &&
    left.anchors == right.anchors &&
    left.nullifiers == right.nullifiers &&
    left.valueBalance == right.valueBalance

private def sameSnapshot (left right : State) : Bool :=
  left.height == right.height &&
    left.tip == right.tip &&
    left.chainWork == right.chainWork &&
    left.headers == right.headers &&
    left.utxos == right.utxos &&
    sameSproutState left.sprout right.sprout &&
    sameNotePoolState left.sapling right.sapling &&
    sameNotePoolState left.orchard right.orchard &&
    left.history == right.history &&
    left.transparentValueBalance == right.transparentValueBalance &&
    left.deferredValueBalance == right.deferredValueBalance &&
    left.prefix == right.prefix

private def workerFailure (before : State) (reason : String) (worker : Worker) : Json :=
  let (pending, same) := match worker with
    | .ready state pending => (if pending.isSome then "retained" else "cleared", sameSnapshot state before)
    | _ => ("unknown", false)
  Json.mkObj [("stage", "worker-sequence"), ("outcome", "reject"), ("reason", toJson reason),
    ("pending", toJson pending), ("stateUnchanged", toJson same),
    ("nativeCrypto", "not-executed-supplied-context")]

private def rejectWorkerCandidate (before : State) (block : Block) (policy : Policy)
    (label : String) (parentPoint : OutPoint) (worker : Worker) : Except Json (Worker × Json) := do
  let (pending, plan) := workerPrepare worker block 900
  let (header, script) ← match plan with
    | .prepared (header :: script :: _) =>
      if header.kind == .header && script.kind == .scripts then pure (header, script)
      else throw (workerFailure before "bad-plan-has-no-header-script-prefix" pending)
    | _ => throw (workerFailure before "bad-prepare-response" pending)
  let (after, outcome) := workerFinalize pending
    [successfulReceipt before block policy header, scriptReceipt script false]
  match after, outcome with
  | .ready unchanged none, .rejected .finalize .nativeInvalid =>
    unless sameSnapshot unchanged before do
      throw (workerFailure before "rejection-installed-state" after)
    let candidatePoint : OutPoint := ⟨block.hash, 0⟩
    return (after, Json.mkObj [("candidate", toJson label), ("outcome", "reject"),
      ("reason", "negative-primitive-result"), ("state", "not-installed"),
      ("pending", "cleared"), ("stateUnchanged", true),
      ("parentUtxoPresent", toJson unchanged.utxos[parentPoint]?.isSome),
      ("candidateUtxoPresent", toJson unchanged.utxos[candidatePoint]?.isSome)])
  | _, _ => throw (workerFailure before "bad-finalize-response" after)

private def workerSequence (before : State) (bad healthy : Block) (policy : Policy)
    (badLabel healthyLabel : String) (parentPoint : OutPoint) (rejections : Nat) : Except Json Json := do
  let mut worker : Worker := .ready before none
  let mut steps := #[]
  for _ in [:rejections] do
    let (after, observation) ← rejectWorkerCandidate before bad policy badLabel parentPoint worker
    worker := after
    steps := steps.push observation
  let (pending, plan) := workerPrepare worker healthy 900
  let jobs ← match plan with
    | .prepared jobs => pure jobs
    | _ => throw (workerFailure before "healthy-prepare-response" pending)
  let (after, result) := workerFinalize pending (jobs.map (successfulReceipt before healthy policy))
  match after, result with
  | .ready state none, .accepted height _ =>
    unless state.height == height && state.tip == healthy.hash do
      throw (workerFailure before "healthy-installation-observation" after)
    let candidatePoint : OutPoint := ⟨healthy.hash, 0⟩
    let installed := Json.mkObj [("height", toJson state.height), ("tip", toJson healthyLabel),
      ("parentUtxoPresent", toJson state.utxos[parentPoint]?.isSome),
      ("candidateUtxoPresent", toJson state.utxos[candidatePoint]?.isSome),
      ("candidateUtxosChanged", toJson (state.utxos != before.utxos))]
    return Json.mkObj [("stage", "worker-sequence"), ("outcome", "accept"),
      ("steps", .arr (steps.push (Json.mkObj [("candidate", toJson healthyLabel),
        ("outcome", "accept"), ("stateAfter", installed)]))),
      ("nativeCrypto", "not-executed-supplied-context")]
  | _, _ => throw (workerFailure before "healthy-finalize-response" after)

private def continuation (profile : Profile) (input : Json) : Except String (Json × Json) := do
  let parent ← field input "stateBefore"
  let parentHeight ← naturalField parent "height"
  let parentUtxo ← decodeUtxo (← field parent "utxo")
  let parentPoint := parentUtxo.point
  let initial := { transitionState profile parentHeight with tip := hashOfLabel (← stringField parent "tip") }
  let before := { initial with utxos := (∅ : UtxoTable).insert parentPoint parentUtxo }
  let candidateHeight := before.height + 1
  let policy ← selected profile before.height candidateHeight
  let badLabel ← stringField input "rejectingCandidate"
  let healthyLabel ← stringField input "healthyCandidate"
  let rejections ← naturalField input "rejectedAttempts"
  unless 0 < rejections && rejections ≤ 4 do throw "repeated rejection count outside the component domain"
  let bad ← continuationBlock profile before candidateHeight policy parentPoint badLabel
  let healthy ← continuationBlock profile before candidateHeight policy parentPoint healthyLabel
  let decoded := Json.mkObj [("context", contextJson profile before.height candidateHeight),
    ("parentTip", hashJson before.tip), ("parentUtxo", utxoJson parentUtxo),
    ("rejectingCandidate", hashJson bad.hash), ("healthyCandidate", hashJson healthy.hash),
    ("rejectedAttempts", toJson rejections)]
  let observation := match workerSequence before bad healthy policy badLabel healthyLabel parentPoint rejections with
    | .ok observed => observed
    | .error observed => observed
  return (decoded, observation)

def run (profile : Profile) (input : Json) : Except String (Json × Json) := do
  match ← stringField input "op" with
  | "upgrade-policy-selection" => upgrade profile input
  | "orchard-restriction-predicate" => orchardRestriction profile input
  | "history-commitment-transition" => historyTransition profile input
  | "transparent-ordered-utxo" => orderedUtxo profile input
  | "transparent-coinbase-maturity" => maturity profile input
  | "transparent-linked-coinbase-maturity" => linkedMaturity profile input
  | "transparent-output-indexing" => outputIndexing input
  | "transparent-output-overwrite" => overwrite input
  | "receipt-completion" => receipts profile input
  | "worker-rejection-continuation" => continuation profile input
  | "orchard-proof-length" => orchardProofLength profile input
  | operation => throw s!"unsupported transition operation: {operation}"

end Tests.HistoricalTransitionCases
