module

public import Lean.Data.Json
public import Tests.HistoricalLegacyDifficulty
public import Zcash.Validation.Historical.Exec

public section

namespace Tests.HistoricalNullifierCases

open Lean
open Zcash.Types Zcash.Network.Historical Zcash.Upgrades.Historical
open Zcash.Validation.Historical Zcash.Primitives.Historical Zcash.Commitments.Historical

private abbrev JObject := Std.TreeMap.Raw String Json compare

private def object (value : Json) : Except String JObject :=
  value.getObj?.mapError (fun _ => "object expected")

private def field (value : Json) (name : String) : Except String Json :=
  value.getObjVal? name

private def onlyFields (value : Json) (allowed : List String) : Except String Unit := do
  let object ← object value
  for (name, _) in object.toList do
    unless allowed.contains name do
      throw s!"unknown nullifier field: {name}"

private def stringField (value : Json) (name : String) : Except String String :=
  value.getObjValAs? String name

private def natural (value : Json) : Except String Nat :=
  value.getNat?.mapError (fun _ => "unsigned integer expected")

private def booleanField (value : Json) (name : String) : Except String Bool := do
  (← field value name).getBool?.mapError (fun _ => s!"boolean expected for {name}")

private def array (value : Json) : Except String (List Json) := do
  pure (← value.getArr?).toList

private def decimalNat (value : Nat) : Json := .str (toString value)

private def hashOfNat (value : Nat) : Hash32 := BitVec.ofNat 256 value

private def hashJson (value : Hash32) : Json := decimalNat value.toNat

private def hashes (value : Json) : Except String (List Hash32) := do
  (← array value).mapM fun entry => hashOfNat <$> natural entry

private def hashSet (values : List Hash32) : HashSet :=
  values.foldl (init := (∅ : HashSet)) fun set value => set.insert value value

private def setJson (set : HashSet) : Json :=
  .arr ((List.range set.size).filterMap fun index =>
    match set.entryAtIdx? index with
    | none => none
    | some (value, _) => some (hashJson value)).toArray

private def poolSetsJson (sprout sapling orchard ironwood : HashSet) : Json := Json.mkObj [
  ("sprout", setJson sprout), ("sapling", setJson sapling), ("orchard", setJson orchard),
  ("ironwood", setJson ironwood)]

private inductive Pool where
  | sprout
  | sapling
  | orchard
  | ironwood

private def Pool.name : Pool → String
  | .sprout => "sprout"
  | .sapling => "sapling"
  | .orchard => "orchard"
  | .ironwood => "ironwood"

private def poolOfText : String → Except String Pool
  | "sprout" => pure .sprout
  | "sapling" => pure .sapling
  | "orchard" => pure .orchard
  | "ironwood" => pure .ironwood
  | name => throw s!"unknown nullifier pool: {name}"

private structure ActionInput where
  enableSpends : Bool
  enableOutputs : Bool
  nullifiers : List Hash32

private structure Phase where
  id : String
  role : String
  sprout : List (Hash32 × Hash32)
  sapling : List Hash32
  orchard : Option ActionInput
  ironwood : Option ActionInput

private def decodePair (value : Json) : Except String (Hash32 × Hash32) := do
  match ← array value with
  | [first, second] => pure (hashOfNat (← natural first), hashOfNat (← natural second))
  | _ => throw "Sprout nullifier pair expected"

private def decodeAction (value : Json) : Except String (Option ActionInput) := do
  match value with
  | .null => pure none
  | _ =>
      onlyFields value ["enableSpends", "enableOutputs", "nullifiers"]
      pure (some {
        enableSpends := ← booleanField value "enableSpends"
        enableOutputs := ← booleanField value "enableOutputs"
        nullifiers := ← hashes (← field value "nullifiers") })

private def decodePhase (value : Json) : Except String Phase := do
  onlyFields value ["id", "role", "sprout", "sapling", "orchard", "ironwood"]
  pure {
    id := ← stringField value "id"
    role := ← stringField value "role"
    sprout := ← (← array (← field value "sprout")).mapM decodePair
    sapling := ← hashes (← field value "sapling")
    orchard := ← decodeAction (← field value "orchard")
    ironwood := ← decodeAction (← field value "ironwood") }

private def joinsplit (anchor : Hash32) (nullifiers : Hash32 × Hash32) : Zcash.Pools.Sprout.JoinSplit :=
  { vpubOld := 0, vpubNew := 0, anchor, nullifiers,
    commitments := (hashOfNat 1, hashOfNat 2) }

private def spend (anchor nullifier : Hash32) : Zcash.Pools.Sapling.Spend := ⟨anchor, nullifier⟩

private def bundle (anchor : Hash32) (value : ActionInput) : Zcash.Pools.Orchard.Historical.Bundle :=
  { enableSpends := value.enableSpends
    enableOutputs := value.enableOutputs
    valueBalance := 0
    anchor
    actions := value.nullifiers.map fun nullifier =>
      { nullifier, commitment := hashOfNat (1_000_000 + nullifier.toNat) }
    proofLength := Zcash.Pools.Orchard.Historical.canonicalProofLength value.nullifiers.length }

private def fixedBlock : Block := {
  rawSha256 := 1, hash := 2, parentHash := 0, version := 4, time := 900,
  nBits := 0x0300ffff, merkleRoot := 3, commitment := 4, rawSize := 100, transactions := [] }

private def modelState (profile : Profile) (parentHeight : Nat) : State :=
  { genesisState profile fixedBlock 0 with height := parentHeight, tip := 0, headers := #[] }

private def selected (profile : Profile) (parentHeight candidateHeight : Nat) : Except String Policy := do
  unless candidateHeight = parentHeight + 1 do
    throw "nullifier sequence requires the next candidate height"
  match selectPolicy profile ⟨⟨parentHeight⟩, candidateHeight⟩ with
  | .selected policy => pure policy
  | .unsupportedNu7 => throw "unsupported nu7"
  | .unsupportedNu8 => throw "unsupported nu8"
  | .unresolvedCandidate => throw "unresolved candidate context"
  | .invalidDeployment => throw "invalid deployment"

private def eraName : Era → String
  | .sprout => "sprout" | .overwinter => "overwinter" | .sapling => "sapling"
  | .blossom => "blossom" | .heartwood => "heartwood" | .canopy => "canopy"
  | .nu5 => "nu5" | .nu6 => "nu6" | .nu6_1 => "nu6-1" | .nu6_2 => "nu6-2"
  | .nu6_3 => "nu6-3" | .nu7 | .unsupportedNu7 => "nu7"

private def formatName : Zcash.Transaction.Historical.Format → String
  | .legacy => "legacy"
  | .overwinteredV3 => "v3"
  | .overwinteredV4 => "v4"
  | .nu5 => "nu5"
  | .nu6_3 => "nu6-3"
  | .nu7 => "nu7"

private def branchText (branch : Nat) : String :=
  if branch = branchId .nu6 then "c8e71055"
  else if branch = branchId .nu6_1 then "4dec4df0"
  else if branch = branchId .nu6_2 then "5437f330"
  else if branch = branchId .nu6_3 then "37a5165b"
  else if branch = branchId .nu5 then "c2d6d0b4"
  else if branch = branchId .canopy then "e9ff75a6"
  else toString branch

private def contextJson (profile : Profile) (policy : Policy) (parentHeight candidateHeight : Nat) : Json :=
  Json.mkObj [
    ("profile", toJson profile.profileId), ("parentHeight", toJson parentHeight),
    ("candidateHeight", toJson candidateHeight), ("era", eraName policy.era),
    ("orchardApplicable", policy.orchard), ("ironwoodApplicable", policy.ironwood),
    ("transactionFormat", formatName policy.format)]

private def initialFold (before : State) : Fold := {
  utxos := ∅
  sproutNullifiers := before.sprout.nullifiers
  saplingNullifiers := before.sapling.nullifiers
  contextsRev := [[]]
  fees := 0
  sproutValueDelta := 0
  saplingValueDelta := 0
  transparentValueDelta := 0
  orchardNullifiers := before.orchard.nullifiers
  orchardValueDelta := 0
  ironwoodNullifiers := before.ironwood.nullifiers
  ironwoodValueDelta := 0 }


private def foldSetsJson (fold : Fold) : Json :=
  poolSetsJson fold.sproutNullifiers fold.saplingNullifiers fold.orchardNullifiers fold.ironwoodNullifiers

private def stateFromInput (profile : Profile) (_policy : Policy) (parentHeight : Nat) (input : Json) : Except String State := do
  let state ← field input "stateBefore"
  onlyFields state ["sprout", "sapling", "orchard", "ironwood"]
  let sprout ← hashSet <$> hashes (← field state "sprout")
  let sapling ← hashSet <$> hashes (← field state "sapling")
  let orchard ← hashSet <$> hashes (← field state "orchard")
  let ironwood ← hashSet <$> hashes (← field state "ironwood")
  let initial := modelState profile parentHeight
  pure { initial with
    sprout := { initial.sprout with nullifiers := sprout }
    sapling := { initial.sapling with nullifiers := sapling }
    orchard := { initial.orchard with
      active := activeAt profile.consensus.activations.nu5 parentHeight, nullifiers := orchard }
    ironwood := { initial.ironwood with
      active := activeAt profile.consensus.activations.nu6_3 parentHeight, nullifiers := ironwood } }

private def transactionFor (before : State) (policy : Policy) (index : Nat) (phase : Phase) : Except String Transaction := do
  if (phase.orchard.isSome || phase.ironwood.isSome) && !phase.sprout.isEmpty then
    throw "a v5 or v6 Action transaction cannot carry a Sprout JoinSplit"
  let orchard := phase.orchard.map (bundle before.orchard.current.root)
  let ironwood := phase.ironwood.map (bundle before.ironwood.current.root)
  let version := if ironwood.isSome then 6 else if orchard.isSome then 5 else 4
  pure {
    hash := hashOfNat (1000 + index)
    version
    overwintered := true
    versionGroupId := if version = 6 then 0xd884b698 else if version = 5 then 0x26a7270a else 0x892f2085
    expiryHeight := 0
    rawSize := 100
    lockTime := 0
    inputs := []
    outputs := []
    outputsBounded := by decide
    joinSplits := phase.sprout.map (joinsplit before.sprout.current.root)
    saplingBalance := 0
    saplingSpends := phase.sapling.map (spend before.sapling.current.root)
    saplingCommitments := if phase.sapling.isEmpty then [] else [hashOfNat 42]
    orchard
    ironwood
    consensusBranchId := if version = 5 || version = 6 then some (branchId policy.era) else none
    authDigest := if version = 5 || version = 6 then some (hashOfNat 1) else none }

private def pairJson (value : Hash32 × Hash32) : Json :=
  .arr #[hashJson value.1, hashJson value.2]

private def sproutJson (value : Zcash.Pools.Sprout.JoinSplit) : Json := Json.mkObj [
  ("anchor", hashJson value.anchor), ("nullifiers", pairJson value.nullifiers)]

private def saplingJson (value : Zcash.Pools.Sapling.Spend) : Json := Json.mkObj [
  ("anchor", hashJson value.anchor), ("nullifier", hashJson value.nullifier)]
private def inputJson (input : TxInput) : Json := Json.mkObj [
  ("point", Json.mkObj [("hash", hashJson input.point.hash), ("index", input.point.index.toNat)]),
  ("sequence", input.sequence), ("scriptSig", toJson (input.scriptSig.data.map UInt8.toNat))]

private def outputJson (output : Output) : Json := Json.mkObj [
  ("value", toJson output.value), ("scriptPubKey", toJson (output.scriptPubKey.data.map UInt8.toNat))]


private def actionJson (value : Option Zcash.Pools.Orchard.Historical.Bundle) : Json :=
  match value with
  | none => .null
  | some bundle => Json.mkObj [
      ("anchor", hashJson bundle.anchor), ("enableSpends", bundle.enableSpends),
      ("enableOutputs", bundle.enableOutputs),
      ("nullifiers", .arr (bundle.actions.toArray.map fun action => hashJson action.nullifier))]
private def transactionJson (phase : Phase) (transaction : Transaction) : Json := Json.mkObj [
  ("id", phase.id), ("role", phase.role), ("hash", hashJson transaction.hash),
  ("version", transaction.version), ("versionGroupId", transaction.versionGroupId),
  ("consensusBranchId", match transaction.consensusBranchId with
    | none => .null | some branch => .str (branchText branch)),
  ("authDigest", match transaction.authDigest with | none => .null | some digest => hashJson digest),
  ("inputs", .arr (transaction.inputs.toArray.map inputJson)),
  ("outputs", .arr (transaction.outputs.toArray.map outputJson)),
  ("sprout", .arr (transaction.joinSplits.toArray.map sproutJson)),
  ("sapling", .arr (transaction.saplingSpends.toArray.map saplingJson)),
  ("saplingCommitments", .arr (transaction.saplingCommitments.toArray.map hashJson)),
  ("orchard", actionJson transaction.orchard), ("ironwood", actionJson transaction.ironwood)]

private def reasonName : RejectReason → String
  | .profile => "profile" | .blockShape => "block-shape" | .parent => "parent"
  | .headerVersion => "header-version" | .headerTime => "header-time" | .difficulty => "difficulty"
  | .pow => "pow" | .coinbase => "coinbase" | .bip34 => "bip34" | .founders => "founders"
  | .funding => "funding" | .transactionShape => "transaction-shape"
  | .transactionVersion => "transaction-version" | .timing => "timing" | .amount => "amount"
  | .duplicateInput => "duplicate-input" | .missingUtxo => "missing-utxo"
  | .immatureCoinbase => "immature-coinbase" | .bip30 => "bip30"
  | .shieldedBudget => "shielded-budget"
  | .unknownAnchor => "unknown-anchor" | .duplicateNullifier => "duplicate-nullifier"
  | .conservation => "conservation" | .subsidy => "subsidy" | .sigops => "sigops"
  | .commitment => "commitment" | .history => "history" | .receipt => "receipt-invalid"
  | .nativeInvalid => "negative-primitive-result"
  | .orchardRestricted => "orchard-restricted" | .orchardProofLength => "orchard-proof-length"
  | .ironwoodProofLength => "ironwood-proof-length"
private def stageName : Stage → String
  | .initialize => "initialize"
  | .prepare => "prepare"
  | .finalize => "finalize"


private def buildTransactions (before : State) (policy : Policy) : Nat → List Phase → Except String (List (Phase × Transaction))
  | _, [] => pure []
  | index, phase :: phases => do
      let transaction ← transactionFor before policy index phase
      pure ((phase, transaction) :: (← buildTransactions before policy (index + 1) phases))

private def orderedFailureStage (before : State) (policy : Policy) (height : Nat) : Fold → List Transaction → String
  | _, [] => "ordered-fold"
  | fold, transaction :: rest =>
      match transactionChecks before.profile.consensus policy height 900 transaction with
      | .error _ => "transaction-checks"
      | .ok _ => match applyOrdinary before policy height 900 fold transaction with
        | .ok after => orderedFailureStage before policy height after rest
        | .error .duplicateNullifier => "nullifier-insertion"
        | .error _ => "ordinary-fold"

private def phaseRows (before : State) (policy : Policy) (height : Nat) : Fold → List (Phase × Transaction) → Except String (Fold × List Json)
  | fold, [] => pure (fold, [])
  | fold, (phase, transaction) :: rest => do
      match transactionChecks before.profile.consensus policy height 900 transaction with
      | .error reason =>
          let result ← phaseRows before policy height fold rest
          let last := result.1
          let rows := result.2
          let row := Json.mkObj [
            ("id", phase.id), ("role", phase.role), ("stage", "transaction-checks"), ("outcome", "reject"),
            ("reason", reasonName reason), ("returnedFold", "not-returned"),
            ("retainedNullifiers", foldSetsJson fold)]
          pure (last, row :: rows)
      | .ok _ => match applyOrdinary before policy height 900 fold transaction with
        | .ok after =>
            let result ← phaseRows before policy height after rest
            let last := result.1
            let rows := result.2
            let row := Json.mkObj [
              ("id", phase.id), ("role", phase.role), ("outcome", "accept"),
              ("nullifiersAfter", foldSetsJson after)]
            pure (last, row :: rows)
        | .error reason =>
            let result ← phaseRows before policy height fold rest
            let last := result.1
            let rows := result.2
            let row := Json.mkObj [
              ("id", phase.id), ("role", phase.role), ("stage",
                if reason = .duplicateNullifier then "nullifier-insertion" else "ordinary-fold"),
              ("outcome", "reject"), ("reason", reasonName reason), ("returnedFold", "not-returned"),
              ("retainedNullifiers", foldSetsJson fold)]
            pure (last, row :: rows)
private def helperObservation (pool : Pool) (before : HashSet) (result : Except RejectReason HashSet) : Json :=
  match result with
  | .ok after => Json.mkObj [
      ("stage", "nullifier-helper"), ("outcome", "accept"), ("pool", pool.name),
      ("nullifiersAfter", setJson after), ("nativeCrypto", "not-executed-supplied-context")]
  | .error reason => Json.mkObj [
      ("stage", "nullifier-helper"), ("outcome", "reject"), ("pool", pool.name),
      ("reason", reasonName reason), ("returnedSet", "not-returned"),
      ("retainedNullifiers", setJson before),
      ("nativeCrypto", "not-executed-supplied-context")]

private def runHelper (input : Json) : Except String (Json × Json) := do
  let pool ← poolOfText (← stringField input "pool")
  let before ← hashSet <$> hashes (← field input "initialNullifiers")
  match pool with
  | .sprout =>
      onlyFields input ["schema", "op", "pool", "initialNullifiers", "entries"]
      let values ← (← array (← field input "entries")).mapM decodePair
      let entries := values.map (joinsplit (hashOfNat 0))
      let decoded := Json.mkObj [
        ("pool", pool.name), ("initialNullifiers", setJson before),
        ("entries", Json.mkObj [("joinSplits", .arr (entries.toArray.map sproutJson))])]
      pure (decoded, helperObservation pool before
        (addSproutNullifiers RejectReason.duplicateNullifier before entries))
  | .sapling =>
      onlyFields input ["schema", "op", "pool", "initialNullifiers", "entries"]
      let values ← hashes (← field input "entries")
      let entries := values.map (spend (hashOfNat 0))
      let decoded := Json.mkObj [
        ("pool", pool.name), ("initialNullifiers", setJson before),
        ("entries", Json.mkObj [("spends", .arr (entries.toArray.map saplingJson))])]
      pure (decoded, helperObservation pool before
        (addSaplingNullifiers RejectReason.duplicateNullifier before entries))
  | .orchard | .ironwood =>
      onlyFields input ["schema", "op", "pool", "initialNullifiers", "entries", "flags"]
      let flags ← field input "flags"
      onlyFields flags ["enableSpends", "enableOutputs"]
      let value := bundle (hashOfNat 0) {
        enableSpends := ← booleanField flags "enableSpends"
        enableOutputs := ← booleanField flags "enableOutputs"
        nullifiers := ← hashes (← field input "entries") }
      let decoded := Json.mkObj [
        ("pool", pool.name), ("initialNullifiers", setJson before),
        ("entries", Json.mkObj [("bundle", actionJson (some value))])]
      pure (decoded, helperObservation pool before
        (addOrchardNullifiers before (some value)))

private def runSequence (profile : Profile) (input : Json) : Except String (Json × Json) := do
  onlyFields input ["schema", "op", "pool", "parentHeight", "candidateHeight", "stateBefore", "phases", "generator"]
  let parentHeight ← natural (← field input "parentHeight")
  let candidateHeight ← natural (← field input "candidateHeight")
  let pool ← stringField input "pool"
  let policy ← selected profile parentHeight candidateHeight
  let before ← stateFromInput profile policy parentHeight input
  let phases ← (← array (← field input "phases")).mapM decodePhase
  let transactions ← buildTransactions before policy 0 phases
  let fold := initialFold before
  let decoded := Json.mkObj [
    ("context", contextJson profile policy parentHeight candidateHeight),
    ("stateBefore", Json.mkObj [
      ("nullifiers", foldSetsJson fold), ("orchardActive", before.orchard.active),
      ("ironwoodActive", before.ironwood.active)]),
    ("transactions", .arr (transactions.toArray.map fun (phase, transaction) => transactionJson phase transaction))]
  let ordered := match applyOrdinaries before policy candidateHeight 900 fold (transactions.map Prod.snd) with
    | .ok after => Json.mkObj [("stage", "ordered-fold"), ("outcome", "accept"),
        ("stateAfter", foldSetsJson after)]
    | .error reason => Json.mkObj [("stage", orderedFailureStage before policy candidateHeight fold
        (transactions.map Prod.snd)), ("outcome", "reject"), ("reason", reasonName reason)]
  let (after, rows) ← phaseRows before policy candidateHeight fold transactions
  let outcome ← stringField ordered "outcome"
  pure (decoded, Json.mkObj [
    ("stage", "ordered-nullifier-sequence"), ("outcome", outcome), ("pool", pool),
    ("ordered", ordered), ("phases", .arr rows.toArray), ("stateAfter", foldSetsJson after),
    ("nativeCrypto", "not-executed-supplied-context")])

private def stateSetsJson (state : State) : Json :=
  poolSetsJson state.sprout.nullifiers state.sapling.nullifiers state.orchard.nullifiers state.ironwood.nullifiers

private def syntheticHistory (branch : Nat) (root : Hash32) (leafCount : Nat := 1) : History :=
  {
    branchId := branch
    leafCount
    nodeCount := 2 * leafCount - popCount leafCount
    root
    peaks := #[{ index := 0, entry := ⟨Array.replicate (entryBytes branch) 0⟩ }]
  }

private def nextHistory (before : State) (policy : Policy) : History :=
  let leafCount := if policy.history.reset then 1 else
    (before.history.map (fun history => history.leafCount + 1)).getD 1
  syntheticHistory policy.history.branch 77 leafCount

private def workerCoinbase (profile : Profile) (height : Nat) (policy : Policy) :
    Except String Transaction := do
  let subsidy := blockSubsidy policy.rewards.emission profile.consensus.subsidy height
  let funding : List Output := (activeFundingPayments policy.rewards profile.consensus height subsidy).map fun payment =>
    { value := payment.value, scriptPubKey := payment.recipient.scriptPubKey }
  let claim := subsidy - deferredContribution policy.rewards profile.consensus height subsidy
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

private def workerBlock (profile : Profile) (before : State) (height : Nat) (policy : Policy)
    (transaction : Transaction) (hash : Hash32) : Except String Block := do
  let coinbase ← workerCoinbase profile height policy
  let nBits := (Tests.HistoricalLegacyDifficulty.expectedLegacyBits profile.consensus.pow policy.spacing
    before.height before.headers fixedBlock.time).getD fixedBlock.nBits
  pure { fixedBlock with
    hash
    rawSha256 := hash
    parentHash := before.tip
    nBits
    commitment := 66
    transactions := [coinbase, transaction] }

private def workerPlainReceipt (job : Job) : Receipt :=
  { job, ok := true, code := .ok, sigops := 0, merkleRoot := none, mutated := false,
    sproutRoot := none, sproutFrontier := none, saplingRoot := none, saplingFrontier := none,
    anchorTrace := [], history := none, recoveredOutputs := [], proofs := 0, spendSignatures := 0,
    bindingSignatures := 0 }

private def workerReceipt (before : State) (block : Block) (policy : Policy) (job : Job) : Receipt :=
  let plain := workerPlainReceipt job
  match job.kind with
  | .header => { plain with merkleRoot := some block.merkleRoot }
  | .sapling =>
      match block.transactions[job.txIndex]? with
      | none => plain
      | some transaction => { plain with
          proofs := transaction.saplingSpends.length + transaction.saplingCommitments.length
          spendSignatures := transaction.saplingSpends.length
          bindingSignatures := 1 }
  | .ironwoodVerify =>
      match block.transactions[job.txIndex]? with
      | none => plain
      | some transaction => { plain with
          proofs := 1
          spendSignatures := Zcash.Pools.Orchard.Historical.actionCount transaction.ironwood
          bindingSignatures := 1 }
  | .sproutAppend => { plain with
      sproutRoot := some before.sprout.current.root
      sproutFrontier := some before.sprout.current.frontier }
  | .saplingAppend => { plain with
      saplingRoot := some before.sapling.current.root
      saplingFrontier := some before.sapling.current.frontier }
  | .orchardAppend => { plain with
      orchardRoot := some before.orchard.current.root
      orchardFrontier := some before.orchard.current.frontier }
  | .ironwoodAppend => { plain with
      ironwoodRoot := some before.ironwood.current.root
      ironwoodFrontier := some before.ironwood.current.frontier }
  | .historyAuthCommitment => { plain with blockCommitment := some block.commitment }
  | .historyAppend => { plain with history := some (nextHistory before policy) }
  | _ => plain

private def workerFault (stage reason : String) : Json := Json.mkObj [
  ("stage", stage), ("outcome", "reject"), ("reason", reason),
  ("nativeCrypto", "not-executed-supplied-context")]

private def runWorkerSequence (profile : Profile) (input : Json) : Except String (Json × Json) := do
  onlyFields input ["schema", "op", "parentHeight", "candidateHeight", "stateBefore",
    "rejectedNullifier", "healthyNullifier"]
  let parentHeight ← natural (← field input "parentHeight")
  let candidateHeight ← natural (← field input "candidateHeight")
  let policy ← selected profile parentHeight candidateHeight
  let supplied ← stateFromInput profile policy parentHeight input
  let history := syntheticHistory (branchId .canopy) 44
  let before := { supplied with history := some history }
  let rejectedNullifier ← hashOfNat <$> natural (← field input "rejectedNullifier")
  let healthyNullifier ← hashOfNat <$> natural (← field input "healthyNullifier")
  let rejectedPhase : Phase := {
    id := "duplicate", role := "duplicate", sprout := [], sapling := [rejectedNullifier],
    orchard := none, ironwood := none }
  let healthyPhase : Phase := {
    id := "healthy", role := "continuation", sprout := [], sapling := [healthyNullifier],
    orchard := none, ironwood := none }
  let rejectedTransaction ← transactionFor before policy 0 rejectedPhase
  let healthyTransaction ← transactionFor before policy 1 healthyPhase
  let rejectedBlock ← workerBlock profile before candidateHeight policy rejectedTransaction (hashOfNat 2000)
  let healthyBlock ← workerBlock profile before candidateHeight policy healthyTransaction (hashOfNat 2001)
  let decoded := Json.mkObj [
    ("context", contextJson profile policy parentHeight candidateHeight),
    ("stateBefore", Json.mkObj [
      ("nullifiers", stateSetsJson before), ("orchardActive", before.orchard.active),
      ("ironwoodActive", before.ironwood.active), ("historyPrerequisite", Json.mkObj [
        ("branch", branchText history.branchId), ("leafCount", history.leafCount)])]),
    ("rejectedTransaction", transactionJson rejectedPhase rejectedTransaction),
    ("healthyTransaction", transactionJson healthyPhase healthyTransaction)]
  let (returned, rejection) := workerPrepare (.ready before none) rejectedBlock 900
  match returned, rejection with
  | .ready rejected none, .rejected .prepare .duplicateNullifier =>
      if rejected.sprout.nullifiers != before.sprout.nullifiers ||
          rejected.sapling.nullifiers != before.sapling.nullifiers ||
          rejected.orchard.nullifiers != before.orchard.nullifiers ||
          rejected.ironwood.nullifiers != before.ironwood.nullifiers then
        pure (decoded, workerFault "worker-duplicate-rejection" "rejection-changed-nullifier-state")
      else
        let (pending, prepared) := workerPrepare returned healthyBlock 900
        match pending, prepared with
        | .ready _ (some _), .prepared jobs =>
            let (completed, final) := workerFinalize pending (jobs.map (workerReceipt rejected healthyBlock policy))
            match completed, final with
            | .ready accepted none, .accepted height tip =>
                if height = candidateHeight && tip = healthyBlock.hash then
                  pure (decoded, Json.mkObj [
                    ("stage", "worker-nullifier-sequence"), ("outcome", "accept"),
                    ("rejected", Json.mkObj [
                      ("stage", "prepare"), ("outcome", "reject"), ("reason", "duplicate-nullifier"),
                      ("pending", "none"), ("returnedNullifiers", stateSetsJson rejected)]),
                    ("healthy", Json.mkObj [
                      ("stage", "finalize"), ("outcome", "accept"), ("height", height),
                      ("nullifiers", stateSetsJson accepted)]),
                    ("nativeCrypto", "supplied-successful-receipts")])
                else pure (decoded, workerFault "worker-healthy-finalize" "accepted-state-identity-mismatch")
            | _, .rejected stage reason =>
                pure (decoded, workerFault "worker-healthy-finalize" s!"{stageName stage}-{reasonName reason}")
            | _, _ => pure (decoded, workerFault "worker-healthy-finalize" "unexpected-finalize-response")
        | _, .rejected stage reason =>
            pure (decoded, workerFault "worker-healthy-prepare" s!"{stageName stage}-{reasonName reason}")
        | _, _ => pure (decoded, workerFault "worker-healthy-prepare" "unexpected-prepare-response")
  | _, .rejected stage reason =>
      pure (decoded, workerFault "worker-duplicate-rejection" s!"{stageName stage}-{reasonName reason}")
  | _, _ => pure (decoded, workerFault "worker-duplicate-rejection" "unexpected-prepare-response")

private def runIronwoodActivationWorker (profile : Profile) (input : Json) : Except String (Json × Json) := do
  onlyFields input ["schema", "op", "parentHeight", "candidateHeight", "stateBefore", "ironwoodNullifier"]
  let parentHeight ← natural (← field input "parentHeight")
  let candidateHeight ← natural (← field input "candidateHeight")
  unless profile.profileId == "configured-regtest-nu63" && parentHeight = 419 && candidateHeight = 420 do
    throw "Ironwood activation worker requires configured NU6.3 H419 to H420"
  let policy ← selected profile parentHeight candidateHeight
  let supplied ← stateFromInput profile policy parentHeight input
  let history := syntheticHistory (branchId .nu6_2) 44
  let before := { supplied with history := some history }
  let ironwoodNullifier ← hashOfNat <$> natural (← field input "ironwoodNullifier")
  let phase : Phase := {
    id := "activation", role := "positive", sprout := [], sapling := [], orchard := none,
    ironwood := some { enableSpends := true, enableOutputs := true, nullifiers := [ironwoodNullifier] } }
  let transaction ← transactionFor before policy 0 phase
  let block ← workerBlock profile before candidateHeight policy transaction (hashOfNat 2100)
  let decoded := Json.mkObj [
    ("context", contextJson profile policy parentHeight candidateHeight),
    ("stateBefore", Json.mkObj [
      ("nullifiers", stateSetsJson before), ("orchardActive", before.orchard.active),
      ("ironwoodActive", before.ironwood.active), ("historyPrerequisite", Json.mkObj [
        ("branch", branchText history.branchId), ("leafCount", history.leafCount)])]),
    ("activationTransaction", transactionJson phase transaction)]
  if before.ironwood.active || before.ironwood.nullifiers.size != 0 then
    pure (decoded, workerFault "worker-ironwood-activation-parent" "parent-ironwood-not-inactive-empty")
  else
    let (pending, prepared) := workerPrepare (.ready before none) block 900
    match pending, prepared with
    | .ready _ (some _), .prepared jobs =>
        let (completed, final) := workerFinalize pending (jobs.map (workerReceipt before block policy))
        match completed, final with
        | .ready accepted none, .accepted height tip =>
            if height = candidateHeight && tip = block.hash && accepted.ironwood.active &&
                accepted.ironwood.nullifiers.contains ironwoodNullifier && accepted.ironwood.nullifiers.size = 1 &&
                accepted.ironwood.current.leafCount = before.ironwood.current.leafCount + 1 &&
                accepted.sprout.nullifiers == before.sprout.nullifiers &&
                accepted.sapling.nullifiers == before.sapling.nullifiers &&
                accepted.orchard.nullifiers == before.orchard.nullifiers then
              pure (decoded, Json.mkObj [
                ("stage", "worker-ironwood-activation-installation"), ("outcome", "accept"),
                ("prepared", Json.mkObj [
                  ("stage", "prepare"), ("outcome", "accept"), ("pending", "present")]),
                ("installed", Json.mkObj [
                  ("stage", "finalize"), ("outcome", "accept"), ("height", height),
                  ("ironwoodActive", accepted.ironwood.active),
                  ("ironwoodLeafCount", accepted.ironwood.current.leafCount),
                  ("nullifiers", stateSetsJson accepted)]),
                ("nativeCrypto", "supplied-successful-receipts")])
            else pure (decoded, workerFault "worker-ironwood-activation-finalize" "installed-state-mismatch")
        | _, .rejected stage reason =>
            pure (decoded, workerFault "worker-ironwood-activation-finalize" s!"{stageName stage}-{reasonName reason}")
        | _, _ => pure (decoded, workerFault "worker-ironwood-activation-finalize" "unexpected-finalize-response")
    | _, .rejected stage reason =>
        pure (decoded, workerFault "worker-ironwood-activation-prepare" s!"{stageName stage}-{reasonName reason}")
    | _, _ => pure (decoded, workerFault "worker-ironwood-activation-prepare" "unexpected-prepare-response")

def run (profile : Profile) (input : Json) : Except String (Json × Json) := do
  let schema ← stringField input "schema"
  unless schema == "zpoon-neutral-nullifier-case-v1" do
    throw "unsupported nullifier case schema"
  match ← stringField input "op" with
  | "nullifier-helper" => runHelper input
  | "nullifier-ordered-sequence" => runSequence profile input
  | "nullifier-worker-sequence" => runWorkerSequence profile input
  | "nullifier-ironwood-activation-worker-installation" => runIronwoodActivationWorker profile input
  | operation => throw s!"unsupported nullifier operation: {operation}"

end Tests.HistoricalNullifierCases
