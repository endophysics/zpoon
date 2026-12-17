module

public import Lean.Data.Json
public import Zcash.Runtime.Historical.Protocol
public import Zcash.Accounting.Historical.Exec

public section

namespace Tests.HistoricalMonetaryCases

open Lean
open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Commitments.Historical
open Zcash.Primitives.Historical
open Zcash.Validation.Historical
open Zcash.Accounting.Historical

private abbrev JObject := Std.TreeMap.Raw String Json compare

private def object (json : Json) : Except String JObject :=
  json.getObj?.mapError (fun _ => "object expected")

private def field (value : JObject) (name : String) : Except String Json :=
  match value.get? name with
  | some result => .ok result
  | none => .error s!"missing field {name}"

private def string (json : Json) : Except String String :=
  json.getStr?.mapError (fun _ => "string expected")

private def natural (json : Json) : Except String Nat :=
  json.getNat?.mapError (fun _ => "unsigned integer expected")

private def integer (json : Json) : Except String Int :=
  json.getInt?.mapError (fun _ => "integer expected")

private def boolean (json : Json) : Except String Bool :=
  json.getBool?.mapError (fun _ => "boolean expected")

private def array (json : Json) : Except String (Array Json) :=
  json.getArr?.mapError (fun _ => "array expected")

private def optional (value : JObject) (name : String) (decode : Json → Except String α) (fallback : α) : Except String α :=
  match value.get? name with
  | none => .ok fallback
  | some json => decode json

private def hexDigit : Char → Except String Nat
  | '0' => .ok 0 | '1' => .ok 1 | '2' => .ok 2 | '3' => .ok 3 | '4' => .ok 4
  | '5' => .ok 5 | '6' => .ok 6 | '7' => .ok 7 | '8' => .ok 8 | '9' => .ok 9
  | 'a' => .ok 10 | 'b' => .ok 11 | 'c' => .ok 12 | 'd' => .ok 13 | 'e' => .ok 14 | 'f' => .ok 15
  | _ => .error "lowercase hexadecimal expected"

private def hexBytesGo : List Char → ByteArray → Except String ByteArray
  | [], result => .ok result
  | high :: low :: rest, result => do
      let high ← hexDigit high
      let low ← hexDigit low
      hexBytesGo rest (result.push (UInt8.ofNat (high * 16 + low)))
  | _, _ => .error "hexadecimal has odd length"

private def hexBytes (json : Json) : Except String ByteArray := do
  hexBytesGo (← string json).toList ByteArray.empty

private structure CaseContext where
  height : Nat
  maxMoney : Int
  zebraCompatible : Bool
  canopyActive : Bool
  nu6Active : Bool

private def decodeContext (input : JObject) : Except String CaseContext := do
  let height ← natural (← field input "effectiveHeight")
  let context ← object (← field input "context")
  let contextHeight ← natural (← field context "effectiveHeight")
  if height != contextHeight then throw "effective height does not match context"
  pure {
    height
    maxMoney := ← integer (← field context "maxMoney")
    zebraCompatible := ← boolean (← field context "zebraCompatible")
    canopyActive := ← boolean (← field context "canopyActive")
    nu6Active := ← boolean (← field context "nu6Active")
  }

private def activationJson : Option Nat → Json
  | some height => toJson height
  | none => Json.null

private def contextJson (profile : Profile) (context : CaseContext) : Json :=
  let consensus := profile.consensus
  Json.mkObj [
    ("effectiveHeight", context.height), ("maxMoney", consensus.subsidy.maxMoney),
    ("zebraCompatible", profile.zebraCompatible),
    ("canopyActive", activeAt consensus.activations.canopy context.height),
    ("nu6Active", activeAt consensus.activations.nu6 context.height),
    ("profileCanopyActivation", activationJson consensus.activations.canopy),
    ("profileNu6Activation", activationJson consensus.activations.nu6)]

private def profileWithMoney (profile : Profile) (context : CaseContext) : Profile :=
  { profile with
    zebraCompatible := context.zebraCompatible
    consensus := { profile.consensus with
      subsidy := { profile.consensus.subsidy with maxMoney := context.maxMoney } } }

private def contextApplicabilityObservation (profile : Profile) (context : CaseContext) : Option Json :=
  let consensus := profile.consensus
  let canopyActive := activeAt consensus.activations.canopy context.height
  let nu6Active := activeAt consensus.activations.nu6 context.height
  if context.canopyActive != canopyActive then some <| Json.mkObj [
    ("stage", "context-applicability"), ("outcome", "unsupported-input"),
    ("componentInvoked", false), ("reason", "canopy-active-mismatch"),
    ("requestedCanopyActive", context.canopyActive), ("profileCanopyActive", canopyActive)]
  else if context.nu6Active != nu6Active then some <| Json.mkObj [
    ("stage", "context-applicability"), ("outcome", "unsupported-input"),
    ("componentInvoked", false), ("reason", "nu6-active-mismatch"),
    ("requestedNu6Active", context.nu6Active), ("profileNu6Active", nu6Active)]
  else none

private def validateEnvelope (input : JObject) : Except String Unit := do
  let schema ← string (← field input "schema")
  if schema != "zpoon.monetary-case-input.v1" then throw "unsupported monetary case schema"
  let _ ← string (← field input "scope")
  pure ()

private structure PoolAmounts where
  transparent : Int
  sprout : Int
  sapling : Int
  orchard : Int
  ironwood : Int

private def zeroPools : PoolAmounts := ⟨0, 0, 0, 0, 0⟩

private def poolsJson (amounts : PoolAmounts) : Json := Json.mkObj [
  ("transparent", amounts.transparent), ("sprout", amounts.sprout),
  ("sapling", amounts.sapling), ("orchard", amounts.orchard),
  ("ironwood", amounts.ironwood)]

private def quotedCoordinates (coordinates : List String) : String :=
  "[" ++ String.intercalate ", " (coordinates.map fun coordinate => "'" ++ coordinate ++ "'") ++ "]"

private def decodePools (json : Json) (includeDeferred : Bool := false) : Except String PoolAmounts := do
  let value ← object json
  let unknown := value.foldl (init := []) fun fields name _ =>
    if name = "transparent" || name = "sprout" || name = "sapling" || name = "orchard" ||
        name = "ironwood" || (includeDeferred && name = "deferred") then fields else fields ++ [name]
  if !unknown.isEmpty then throw s!"unknown pool coordinates: {quotedCoordinates unknown}"
  pure {
    transparent := ← optional value "transparent" integer 0
    sprout := ← optional value "sprout" integer 0
    sapling := ← optional value "sapling" integer 0
    orchard := ← optional value "orchard" integer 0
    ironwood := ← optional value "ironwood" integer 0
  }

private def addPools (left right : PoolAmounts) : PoolAmounts :=
  ⟨left.transparent + right.transparent, left.sprout + right.sprout,
    left.sapling + right.sapling, left.orchard + right.orchard, left.ironwood + right.ironwood⟩

private def negatePools (amounts : PoolAmounts) : PoolAmounts :=
  ⟨-amounts.transparent, -amounts.sprout, -amounts.sapling, -amounts.orchard, -amounts.ironwood⟩

private structure Contribution where
  name : String
  zebra : PoolAmounts

private def decodeContribution (json : Json) : Except String Contribution := do
  let value ← object json
  pure { name := ← string (← field value "id"), zebra := ← decodePools (← field value "zebra") }

private def contributionJson (contribution : Contribution) : Json := Json.mkObj [
  ("id", contribution.name), ("zebra", poolsJson contribution.zebra)]

private def poolPrefixObservation (profile : Profile) (context : CaseContext)
    (contributions : List Contribution) : Json :=
  let rec go (total : PoolAmounts) (index : Nat) : List Contribution → List Json → Json
    | [], observations => Json.mkObj [
      ("stage", "pool-prefix"), ("outcome", "accepted"),
      ("prefixes", .arr observations.toArray)]
    | contribution :: rest, observations =>
      let total := addPools total contribution.zebra
      let chain := negatePools total
      let accepted := blockPoolPrefixInRange profile context.height
        chain.transparent chain.sprout chain.sapling chain.orchard chain.ironwood
      let observation := Json.mkObj [
        ("index", index), ("id", contribution.name), ("zebra", poolsJson contribution.zebra),
        ("zebraPrefix", poolsJson total), ("chainDelta", poolsJson chain), ("accepted", accepted)]
      if accepted then go total (index + 1) rest (observations ++ [observation])
      else Json.mkObj [
        ("stage", "pool-prefix"), ("outcome", "rejected"),
        ("reason", "amount"), ("prefixes", .arr (observations ++ [observation]).toArray)]
  go zeroPools 0 contributions []

private def runPoolPrefix (profile : Profile) (context : CaseContext) (input : JObject) : Except String (Json × Json) := do
  let contributions ← (← array (← field input "contributions")).toList.mapM decodeContribution
  let semantic := Json.mkObj [
    ("op", "pool-prefix"), ("effectiveHeight", context.height),
    ("context", contextJson (profileWithMoney profile context) context),
    ("contributions", .arr (contributions.toArray.map contributionJson))]
  pure (semantic, poolPrefixObservation (profileWithMoney profile context) context contributions)

private structure TxAmounts where
  transparentInputs : List Int
  transparentOutputs : List Int
  saplingBalance : Int
  orchardBalance : Int
  ironwoodBalance : Int

private def decodeIntegers (json : Json) : Except String (List Int) := do
  (← array json).toList.mapM integer

private def decodeTxAmounts (json : Json) : Except String TxAmounts := do
  let value ← object json
  unless value.foldl (init := true) (fun known name _ => known &&
      ["id", "transparentInputs", "transparentOutputs", "saplingBalance", "orchardBalance", "ironwoodBalance",
        "joinSplits"].contains name) do
    throw "unknown monetary transaction field"
  let joinsplits ← optional value "joinSplits" array #[]
  if !joinsplits.isEmpty then throw "component transaction adapter does not decode JoinSplits"
  pure {
    transparentInputs := ← optional value "transparentInputs" decodeIntegers []
    transparentOutputs := ← decodeIntegers (← field value "transparentOutputs")
    saplingBalance := ← integer (← field value "saplingBalance")
    orchardBalance := ← integer (← field value "orchardBalance")
    ironwoodBalance := ← optional value "ironwoodBalance" integer 0
  }

private def txAmountsJson (amounts : TxAmounts) : Json := Json.mkObj [
  ("transparentInputs", .arr (amounts.transparentInputs.toArray.map toJson)),
  ("transparentOutputs", .arr (amounts.transparentOutputs.toArray.map toJson)),
  ("saplingBalance", amounts.saplingBalance), ("orchardBalance", amounts.orchardBalance),
  ("ironwoodBalance", amounts.ironwoodBalance)]

private def sumInt (values : List Int) : Int := values.foldl (· + ·) 0

private def indexedAux (index : Nat) : List α → List (Nat × α)
  | [] => []
  | value :: rest => (index, value) :: indexedAux (index + 1) rest

private def indexed (values : List α) : List (Nat × α) :=
  indexedAux 0 values

private def rejectReasonText : RejectReason → String
  | .profile => "profile"
  | .blockShape => "block-shape"
  | .parent => "parent"
  | .headerVersion => "header-version"
  | .headerTime => "header-time"
  | .difficulty => "difficulty"
  | .pow => "pow"
  | .coinbase => "coinbase"
  | .bip34 => "bip34"
  | .founders => "founders"
  | .funding => "funding"
  | .transactionShape => "transaction-shape"
  | .transactionVersion => "transaction-version"
  | .orchardRestricted => "orchard-restricted"
  | .timing => "timing"
  | .amount => "amount"
  | .duplicateInput => "duplicate-input"
  | .missingUtxo => "missing-utxo"
  | .immatureCoinbase => "immature-coinbase"
  | .bip30 => "bip30"
  | .shieldedBudget => "shielded-budget"
  | .unknownAnchor => "unknown-anchor"
  | .duplicateNullifier => "duplicate-nullifier"
  | .conservation => "conservation"
  | .subsidy => "subsidy"
  | .sigops => "sigops"
  | .commitment => "commitment"
  | .orchardProofLength => "orchard-proof-length"
  | .ironwoodProofLength => "ironwood-proof-length"
  | .history => "history"
  | .receipt => "receipt"
  | .nativeInvalid => "native-invalid"

private def monetaryTransaction (consensus : Consensus) (height : Nat) (hash : Hash32)
    (inputs : List TxInput) (amounts : TxAmounts) : Except String Transaction := do
  let outputs := amounts.transparentOutputs.map fun value => Output.mk value ByteArray.empty
  let modern := amounts.orchardBalance != 0 || amounts.ironwoodBalance != 0
  let ironwood := amounts.ironwoodBalance != 0
  let branch := (eraAt consensus height).map branchId
  if bound : outputs.length ≤ UInt32.size then
    pure {
      hash, version := if ironwood then 6 else if modern then 5 else 4, overwintered := true,
      versionGroupId := if ironwood then 0xd884b698 else if modern then 0x26a7270a else 0x892f2085,
      expiryHeight := height, rawSize := 100, lockTime := 0, inputs, outputs,
      outputsBounded := by simpa using bound,
      joinSplits := [], saplingBalance := amounts.saplingBalance, saplingSpends := [],
      saplingCommitments := if amounts.saplingBalance = 0 then [] else [0],
      consensusBranchId := if modern then branch else none,
      authDigest := if modern then some 0 else none,
      orchard := if amounts.orchardBalance = 0 then none else
        some ⟨false, true, amounts.orchardBalance, 0, [⟨0, 0⟩], 4992, false⟩,
      ironwood := if amounts.ironwoodBalance = 0 then none else
        some ⟨if 0 < amounts.ironwoodBalance then true else false,
          if amounts.ironwoodBalance < 0 then true else false, amounts.ironwoodBalance,
          0, [⟨0, 0⟩], 4992, false⟩
    }
  else throw "too many transparent outputs"

private def transactionObservation (consensus : Consensus) (transaction : Transaction)
    (amounts : TxAmounts) : Json :=
  let valueOut := transactionValueOut consensus transaction
  let shieldedIn := transactionShieldedIn consensus transaction
  let valueIn := shieldedIn.bind (checkedAdd consensus (sumInt amounts.transparentInputs))
  match valueOut, valueIn with
  | none, _ => Json.mkObj [
      ("stage", "transaction-value-out"), ("outcome", "rejected"), ("reason", "amount")]
  | _, none => Json.mkObj [
      ("stage", "transaction-value-in"), ("outcome", "rejected"), ("reason", "amount")]
  | some out, some valueIn =>
      if out > valueIn then Json.mkObj [
        ("stage", "transaction-conservation"), ("outcome", "rejected"), ("valueIn", valueIn), ("valueOut", out)]
      else Json.mkObj [
        ("stage", "transaction-fee"), ("outcome", "accepted"),
        ("transparentInputs", sumInt amounts.transparentInputs),
        ("transparentOutputs", sumInt amounts.transparentOutputs), ("valueIn", valueIn), ("valueOut", out),
        ("fee", valueIn - out),
        ("zebraContribution", poolsJson ⟨sumInt amounts.transparentInputs - sumInt amounts.transparentOutputs,
          0, amounts.saplingBalance, amounts.orchardBalance, amounts.ironwoodBalance⟩),
        ("chainDelta", poolsJson ⟨sumInt amounts.transparentOutputs - sumInt amounts.transparentInputs,
          0, -amounts.saplingBalance, -amounts.orchardBalance, -amounts.ironwoodBalance⟩)]

private def runTransactionAmounts (profile : Profile) (context : CaseContext) (input : JObject) : Except String (Json × Json) := do
  let amounts ← decodeTxAmounts (← field input "transaction")
  let transaction ← monetaryTransaction profile.consensus context.height 1 [] amounts
  pure (
    Json.mkObj [("op", "transaction-amounts"), ("effectiveHeight", context.height),
      ("context", contextJson (profileWithMoney profile context) context), ("transaction", txAmountsJson amounts)],
    transactionObservation (profileWithMoney profile context).consensus transaction amounts)

private def ordinaryTransaction (consensus : Consensus) (height index : Nat) (amounts : TxAmounts) :
    Except String (Transaction × OutPoint) := do
  let [_] := amounts.transparentInputs | throw "ordinary fee fold requires exactly one transparent input"
  let point : OutPoint := ⟨index + 1, 0⟩
  let input : TxInput := ⟨point, 0xffffffff, ByteArray.empty⟩
  let transaction ← monetaryTransaction consensus height (index + 20) [input] amounts
  pure (transaction, point)

private def feeFoldObservation (profile : Profile) (selected : Policy) (context : CaseContext)
    (amounts : List TxAmounts) : Except String Json := do
  let built ← (indexed amounts).mapM fun (index, amount) =>
    ordinaryTransaction profile.consensus context.height index amount
  let table := (indexed amounts).foldl (init := (∅ : UtxoTable)) fun table (index, amount) =>
    let point : OutPoint := ⟨index + 1, 0⟩
    let value := amount.transparentInputs.head?.getD 0
    table.insert point { point, output := ⟨value, ByteArray.empty⟩, originHeight := 0, coinbase := false, originVersion := 4 }
  let header : Block := ⟨0, 0, 0, 4, 0, 0x0300ffff, 0, 0, 0, []⟩
  let start := genesisState profile header 1
  let orchardAnchors := start.orchard.anchors.insert 0 0
  let orchard := { start.orchard with active := true, anchors := orchardAnchors }
  let ironwood := if activeAt profile.consensus.activations.nu6_3 (context.height - 1) then
      { start.ironwood with active := true, anchors := start.ironwood.anchors.insert 0 0 }
    else start.ironwood
  let state := { start with height := context.height - 1, utxos := table, orchard, ironwood }
  let fold : Fold := {
    utxos := state.utxos, sproutNullifiers := ∅, saplingNullifiers := ∅, contextsRev := [[]], fees := 0,
    sproutValueDelta := 0, saplingValueDelta := 0, transparentValueDelta := 0 }
  match applyOrdinaries state selected context.height 900 fold (built.map (·.1)) with
  | .ok result => pure <| Json.mkObj [
      ("stage", "ordinary-fee-fold"), ("outcome", "accepted"),
      ("feeTotal", result.fees), ("transparentDelta", result.transparentValueDelta),
      ("saplingDelta", result.saplingValueDelta), ("orchardDelta", result.orchardValueDelta),
      ("ironwoodDelta", result.ironwoodValueDelta)]
  | .error reason => pure <| Json.mkObj [
      ("stage", "ordinary-fee-fold"), ("outcome", "rejected"),
      ("reason", rejectReasonText reason)]

private def runFeeFold (profile : Profile) (context : CaseContext) (input : JObject) : Except String (Json × Json) := do
  let amounts ← (← array (← field input "transactions")).toList.mapM decodeTxAmounts
  let effective := profileWithMoney profile context
  let decoded := Json.mkObj [("op", "ordinary-fee-fold"), ("effectiveHeight", context.height),
    ("context", contextJson effective context), ("transactions", .arr (amounts.toArray.map txAmountsJson))]
  if let .selected selected := selectPolicy effective ⟨⟨context.height - 1⟩, context.height⟩ then
    if selected.era == .nu6_3 || (selected.era == .nu6 && amounts.all (·.ironwoodBalance == 0)) then
      return (decoded, ← feeFoldObservation effective selected context amounts)
  pure (decoded, Json.mkObj [("stage", "context-applicability"), ("outcome", "unsupported-input"),
    ("componentInvoked", false), ("reason", "ordinary-fold-requires-appropriate-nu6-or-nu6-3-context")])

private def decodeLockboxDisbursement (json : Json) : Except String LockboxDisbursement := do
  let value ← object json
  return {
    address := ← string (← field value "address")
    scriptPubKey := ← hexBytes (← field value "scriptPubKey")
    value := ← integer (← field value "value")
  }

private def lockboxJson (disbursement : LockboxDisbursement) : Json := Json.mkObj [
  ("address", disbursement.address),
  ("scriptPubKey", Zcash.Runtime.Historical.Protocol.hexOfBytes disbursement.scriptPubKey),
  ("value", disbursement.value)]

private def claimConsensus (profile : Profile) (context : CaseContext) (subsidy deferred : Int)
    (lockboxActivation : Option Nat) (lockboxes : List LockboxDisbursement) : Consensus :=
  let streams := if deferred = 0 || subsidy ≤ 0 then #[] else #[{
    id := 0, startHeight := 0, endHeight := context.height + 1,
    numerator := deferred.toNat, denominator := subsidy.toNat, recipients := #[.deferred] }]
  let base := (profileWithMoney profile context).consensus
  { base with
    activations := match lockboxActivation with
      | none => base.activations
      | some activation => { base.activations with nu6_1 := some activation }
    subsidy := { base.subsidy with
      maxSubsidy := subsidy, slowStartInterval := 0,
      preBlossomHalvingInterval := context.height + 1,
      postBlossomHalvingInterval := context.height + 1,
      fundingPeriodLength := 1, fundingStreams := streams, lockboxDisbursements := lockboxes.toArray } }

private def coinbaseTransaction (consensus : Consensus) (height : Nat) (amounts : TxAmounts) :
    Except String Transaction :=
  monetaryTransaction consensus height 0 [⟨⟨0, 0xffffffff⟩, 0xffffffff, ByteArray.empty⟩] amounts

private def coinbaseValueObservation (consensus : Consensus) (transaction : Transaction)
    (amounts : TxAmounts) : Json :=
  match outputValue consensus transaction with
  | none => Json.mkObj [
      ("stage", "coinbase-transparent-output"), ("outcome", "rejected"), ("reason", "money-range")]
  | some transparentTotal =>
    let afterSapling := transparentTotal - amounts.saplingBalance
    match checkedSignedSub consensus transparentTotal amounts.saplingBalance with
    | none => Json.mkObj [
        ("stage", "coinbase-sapling-subtraction"), ("outcome", "rejected"), ("reason", "signed-range"),
        ("transparentTotal", transparentTotal), ("saplingBalance", amounts.saplingBalance),
        ("afterSapling", afterSapling)]
    | some _ =>
      let afterOrchard := afterSapling - amounts.orchardBalance
      match checkedSignedSub consensus afterSapling amounts.orchardBalance with
      | none => Json.mkObj [
          ("stage", "coinbase-orchard-subtraction"), ("outcome", "rejected"), ("reason", "signed-range"),
          ("transparentTotal", transparentTotal), ("saplingBalance", amounts.saplingBalance),
          ("afterSapling", afterSapling), ("orchardBalance", amounts.orchardBalance),
          ("afterOrchard", afterOrchard)]
      | some _ =>
        let afterIronwood := afterOrchard - amounts.ironwoodBalance
        match checkedSignedSub consensus afterOrchard amounts.ironwoodBalance with
        | none => Json.mkObj [
            ("stage", "coinbase-ironwood-subtraction"), ("outcome", "rejected"), ("reason", "signed-range"),
            ("transparentTotal", transparentTotal), ("saplingBalance", amounts.saplingBalance),
            ("afterSapling", afterSapling), ("orchardBalance", amounts.orchardBalance),
            ("afterOrchard", afterOrchard), ("ironwoodBalance", amounts.ironwoodBalance),
            ("coinbaseValue", afterIronwood)]
        | some coinbaseValue => Json.mkObj [
            ("stage", "coinbase-output-value"), ("outcome", "accepted"),
            ("transparentTotal", transparentTotal), ("saplingBalance", amounts.saplingBalance),
            ("afterSapling", afterSapling), ("orchardBalance", amounts.orchardBalance),
            ("afterOrchard", afterOrchard), ("ironwoodBalance", amounts.ironwoodBalance),
            ("coinbaseValue", coinbaseValue)]

private def runCoinbaseClaim (profile : Profile) (context : CaseContext) (input : JObject) : Except String (Json × Json) := do
  let coinbase ← decodeTxAmounts (← field input "coinbase")
  if !coinbase.transparentInputs.isEmpty then throw "coinbase must not include transparent inputs"
  let subsidy ← integer (← field input "subsidy")
  let fees ← integer (← field input "fees")
  let deferred ← integer (← field input "deferredContribution")
  let mode ← string (← field input "claimMode")
  let exact ← match mode with
    | "exact" => pure true
    | "upper-bound" => pure false
    | _ => throw "unknown coinbase claim mode"
  let suppliedLockboxes := input.get? "lockboxDisbursements"
  let lockboxes ← match suppliedLockboxes with
    | none => pure []
    | some value => (← array value).toList.mapM decodeLockboxDisbursement
  let lockboxActivation ← match suppliedLockboxes with
    | none => pure none
    | some _ => some <$> natural (← field input "lockboxActivation")
  let consensus := claimConsensus profile context subsidy deferred lockboxActivation lockboxes
  let rules : RewardRules := ⟨emissionAt false none, deferred != 0, exact⟩
  let transaction ← coinbaseTransaction consensus context.height coinbase
  let ironwoodEra := match selectPolicy (profileWithMoney profile context)
      ⟨⟨context.height - 1⟩, context.height⟩ with
    | .selected selected => selected.era == .nu6_3
    | _ => false
  let actualSubsidy := blockSubsidy rules.emission consensus.subsidy context.height
  let actualDeferred := deferredContribution rules consensus context.height actualSubsidy
  let actualDisbursement := deferredDisbursement rules consensus context.height
  let selectedLockboxes := scheduledLockboxDisbursements consensus context.height
  let decodedBase := [
    ("op", toJson "coinbase-claim"), ("effectiveHeight", toJson context.height),
    ("context", contextJson (profileWithMoney profile context) context),
    ("coinbase", txAmountsJson coinbase), ("subsidy", toJson actualSubsidy), ("fees", toJson fees),
    ("deferredContribution", toJson actualDeferred),
    ("claimMode", toJson (if rules.exactCoinbase then "exact" else "upper-bound"))]
  let decoded := Json.mkObj <| decodedBase ++
    (match suppliedLockboxes with
    | none => []
    | some _ => [
      ("lockboxDisbursements", .arr (selectedLockboxes.toArray.map lockboxJson)),
      ("deferredDisbursement", toJson actualDisbursement)])
  if coinbase.ironwoodBalance != 0 && !ironwoodEra then
    return (decoded, Json.mkObj [("stage", "context-applicability"), ("outcome", "unsupported-input"),
      ("componentInvoked", false), ("reason", "coinbase-requires-nu6-3")])
  if actualSubsidy != subsidy || actualDeferred != deferred then
    return (decoded, Json.mkObj [("stage", "claim-parameters"), ("outcome", "unsupported-input"),
      ("componentInvoked", false), ("reason", "unrepresentable-claim-amounts")])
  let derived := coinbaseOutputValue consensus transaction
  let checked := derived.bind fun value => checkedCoinbaseClaimAndDelta rules consensus context.height value fees 0
  let observation := match derived, checked with
    | none, _ => coinbaseValueObservation consensus transaction coinbase
    | some value, none => Json.mkObj [
      ("stage", "coinbase-claim"), ("outcome", "constructor-rejected"),
      ("coinbaseValue", value), ("reason", "amount")]
    | some value, some result =>
      Json.mkObj <| [
        ("stage", toJson "coinbase-claim"),
        ("outcome", toJson (if result.claim then "accepted" else "rejected")),
        ("coinbaseValue", toJson value),
        ("deferredContribution", toJson actualDeferred),
        ("subsidy", toJson actualSubsidy),
        ("fees", toJson fees)] ++
        (match suppliedLockboxes with
        | none => []
        | some _ => [
          ("deferredDisbursement", toJson actualDisbursement),
          ("deferredNetChange", toJson result.deferredNetChange)])
  pure (decoded, observation)

private def decodeRecipient (json : Json) : Except String FundingRecipient := do
  let value ← object json
  match ← string (← field value "kind") with
  | "deferred" => pure .deferred
  | "transparent" => pure (.direct ⟨.transparent, "", ← hexBytes (← field value "scriptPubKey")⟩)
  | "sapling" => pure (.direct ⟨.sapling, "", ← hexBytes (← field value "scriptPubKey")⟩)
  | _ => throw "unknown funding recipient kind"

private def recipientJson : FundingRecipient → Json
  | .deferred => Json.mkObj [("kind", "deferred")]
  | .direct address => Json.mkObj [("kind", match address.kind with | .transparent => "transparent" | .sapling => "sapling"),
      ("scriptPubKey", Zcash.Runtime.Historical.Protocol.hexOfBytes address.scriptPubKey)]

private def decodeStream (json : Json) : Except String FundingStream := do
  let value ← object json
  pure {
    id := ← natural (← field value "id"), startHeight := ← natural (← field value "startHeight"),
    endHeight := ← natural (← field value "endHeight"), numerator := ← natural (← field value "numerator"),
    denominator := ← natural (← field value "denominator"),
    recipients := (← (← array (← field value "recipients")).toList.mapM decodeRecipient).toArray }

private def streamJson (stream : FundingStream) : Json := Json.mkObj [
  ("id", stream.id), ("startHeight", stream.startHeight), ("endHeight", stream.endHeight),
  ("numerator", stream.numerator), ("denominator", stream.denominator),
  ("recipients", .arr (stream.recipients.map recipientJson))]

private def obligationJson (consensus : Consensus) (height : Nat) (obligation : FundingObligation) : Json :=
  let stream := consensus.subsidy.fundingStreams.toList.find? fun candidate => candidate.id = obligation.streamId
  let index := match obligation.recipient, stream with
    | .deferred, _ => Json.null
    | .direct _, some candidate => toJson (fundingPeriodIndex consensus candidate height)
    | .direct _, none => Json.null
  Json.mkObj [
    ("streamId", obligation.streamId), ("value", obligation.value), ("recipient", recipientJson obligation.recipient),
    ("recipientIndex", index)]

private def fundingConsensus (profile : Profile) (context : CaseContext) (subsidy : Int)
    (firstHalvingHeight postBlossomInterval length : Nat) (streams : List FundingStream) : Consensus :=
  let base := profileWithMoney profile context
  let unadjusted := base.consensus.subsidy.preBlossomHalvingInterval + base.consensus.subsidy.slowStartInterval / 2
  let blossomHeight := 2 * unadjusted - firstHalvingHeight
  let provisional : Consensus := { base.consensus with
    activations := { base.consensus.activations with blossom := some blossomHeight },
    subsidy := { base.consensus.subsidy with
      maxSubsidy := 0, postBlossomHalvingInterval := postBlossomInterval,
      fundingPeriodLength := length, fundingStreams := streams.toArray } }
  let rules := rewardsAt provisional context.height
  let scale : Int := 2 ^ (halving rules.emission provisional.subsidy context.height +
    if rules.emission.blossom then 1 else 0)
  { provisional with subsidy := { provisional.subsidy with maxSubsidy := subsidy * scale } }

private def fundingPeriodJson (consensus : Consensus) : Json := Json.mkObj [
  ("firstHalvingHeight", fundingFirstHalvingHeight consensus),
  ("postBlossomInterval", consensus.subsidy.postBlossomHalvingInterval),
  ("length", consensus.subsidy.fundingPeriodLength),
  ("blossomHeight", activationJson consensus.activations.blossom),
  ("maxSubsidy", consensus.subsidy.maxSubsidy)]

private def fundingScheduleObservation (reason : String) : Json := Json.mkObj [
  ("stage", "funding-schedule"), ("outcome", "unsupported-input"),
  ("componentInvoked", false), ("reason", reason)]

private def runFundingObligations (profile : Profile) (context : CaseContext) (input : JObject) : Except String (Json × Json) := do
  let subsidy ← integer (← field input "subsidy")
  let period ← object (← field input "fundingPeriod")
  let firstHalvingHeight ← natural (← field period "firstHalvingHeight")
  let postBlossomInterval ← natural (← field period "postBlossomInterval")
  let length ← natural (← field period "length")
  let streams ← (← array (← field input "streams")).toList.mapM decodeStream
  let consensus := fundingConsensus profile context subsidy firstHalvingHeight postBlossomInterval length streams
  let rules := rewardsAt consensus context.height
  let scheduled := blockSubsidy rules.emission consensus.subsidy context.height
  let semantic := Json.mkObj [
    ("op", "funding-obligations"), ("effectiveHeight", context.height),
    ("context", contextJson (profileWithMoney profile context) context),
    ("subsidy", scheduled),
    ("fundingPeriod", fundingPeriodJson consensus),
    ("streams", .arr (consensus.subsidy.fundingStreams.map streamJson))]
  if !rules.emission.blossom then
    pure (semantic, fundingScheduleObservation "post-blossom-schedule-inactive")
  else if fundingFirstHalvingHeight consensus != firstHalvingHeight then
    pure (semantic, fundingScheduleObservation "first-halving-height-unrepresentable")
  else
    let obligations := activeFundingObligations rules consensus context.height scheduled
    let payments := activeFundingPayments rules consensus context.height scheduled
    pure (semantic,
      Json.mkObj [("stage", "funding-selection"), ("outcome", "accepted"),
        ("obligations", .arr (obligations.toArray.map (obligationJson consensus context.height))),
        ("directPayments", .arr (payments.toArray.map fun payment => Json.mkObj [
          ("streamId", payment.streamId), ("value", payment.value), ("recipient", Json.mkObj [
            ("kind", match payment.recipient.kind with | .transparent => "transparent" | .sapling => "sapling"),
            ("scriptPubKey", Zcash.Runtime.Historical.Protocol.hexOfBytes payment.recipient.scriptPubKey)])])),
        ("deferredContribution", deferredContribution rules consensus context.height scheduled)])

private structure RequestedPayment where
  streamId : Nat
  value : Int
  recipient : FundingRecipient

private def decodeRequestedPayment (json : Json) : Except String RequestedPayment := do
  let object ← object json
  let streamId ← natural (← field object "streamId")
  let value ← integer (← field object "value")
  let recipient ← decodeRecipient (← field object "recipient")
  pure { streamId, value, recipient }

private def decodeFundingOutputs (json : Json) : Except String (List Output) := do
  (← array json).toList.mapM fun value => do
    let object ← object value
    let value ← integer (← field object "value")
    let scriptPubKey ← hexBytes (← field object "scriptPubKey")
    pure ⟨value, scriptPubKey⟩

private def decodeRecoveredFundingOutputs (json : Json) : Except String (List RecoveredOutput) := do
  (indexed (← array json).toList).mapM fun (index, input) => do
    let object ← object input
    let recipient ← hexBytes (← field object "scriptPubKey")
    let value ← integer (← field object "value")
    pure { outputIndex := index, recipient, value, plaintextVersion := 2 }

private def fundingMatchConsensus (profile : Profile) (context : CaseContext)
    (required : List RequestedPayment) (lockboxActivation : Option Nat)
    (lockboxes : List LockboxDisbursement) : Consensus :=
  let streams := required.map fun payment => {
    id := payment.streamId, startHeight := context.height, endHeight := context.height + 1,
    numerator := payment.value.toNat, denominator := 100, recipients := #[payment.recipient] }
  let base := (profileWithMoney profile context).consensus
  { base with
    activations := match lockboxActivation with
      | none => base.activations
      | some activation => { base.activations with nu6_1 := some activation }
    subsidy := { base.subsidy with
      maxSubsidy := 100, slowStartInterval := 0, preBlossomHalvingInterval := context.height + 1,
      postBlossomHalvingInterval := context.height + 1, fundingPeriodLength := context.height + 1,
      fundingStreams := streams.toArray, lockboxDisbursements := lockboxes.toArray } }

private def fundingCoinbase (height : Nat) (outputs : List Output) : Except String Transaction := do
  if bound : outputs.length ≤ UInt32.size then
    pure {
      hash := 0, version := 4, overwintered := true, versionGroupId := 0x892f2085, expiryHeight := height,
      rawSize := 100, lockTime := 0, inputs := [⟨⟨0, 0xffffffff⟩, 0xffffffff, ByteArray.empty⟩], outputs,
      outputsBounded := by simpa using bound, joinSplits := [], saplingBalance := 0, saplingSpends := [], saplingCommitments := [],
      orchard := none }
  else throw "too many transparent outputs"

private def simpleCoinbase (height : Nat) : Transaction :=
  { hash := 0, version := 4, overwintered := true, versionGroupId := 0x892f2085, expiryHeight := height,
    rawSize := 100, lockTime := 0, inputs := [⟨⟨0, 0xffffffff⟩, 0xffffffff, ByteArray.empty⟩],
    outputs := [⟨0, ByteArray.empty⟩], outputsBounded := by change 1 ≤ UInt32.size; decide,
    joinSplits := [], saplingBalance := 0, saplingSpends := [], saplingCommitments := [], orchard := none }

private def simpleOrdinary (height : Nat) : Transaction :=
  { hash := 1, version := 4, overwintered := true, versionGroupId := 0x892f2085, expiryHeight := height,
    rawSize := 100, lockTime := 0, inputs := [⟨⟨1, 0⟩, 0xffffffff, ByteArray.empty⟩],
    outputs := [⟨0, ByteArray.empty⟩], outputsBounded := by change 1 ≤ UInt32.size; decide,
    joinSplits := [], saplingBalance := 0, saplingSpends := [], saplingCommitments := [], orchard := none }

private def runFundingMatch (profile : Profile) (context : CaseContext) (input : JObject) : Except String (Json × Json) := do
  let required ← (← array (← field input "requiredObligations")).toList.mapM decodeRequestedPayment
  let shielded ← decodeRecoveredFundingOutputs (← field input "shieldedOutputs")
  let transparent ← decodeFundingOutputs (← field input "transparentOutputs")
  let suppliedLockboxes := input.get? "lockboxDisbursements"
  let lockboxes ← match suppliedLockboxes with
    | none => pure []
    | some value => (← array value).toList.mapM decodeLockboxDisbursement
  let lockboxActivation ← match suppliedLockboxes with
    | none => pure none
    | some _ => some <$> natural (← field input "lockboxActivation")
  let consensus := fundingMatchConsensus profile context required lockboxActivation lockboxes
  let rules : RewardRules := ⟨emissionAt false none, true, true⟩
  let coinbase ← fundingCoinbase context.height transparent
  let result := if required.any (fun payment => payment.value < 0) then
    fundingScheduleObservation "negative-funding-requirement"
  else
    let scheduled := blockSubsidy rules.emission consensus.subsidy context.height
    let accepted := fundingSatisfied rules consensus context.height scheduled coinbase shielded
    Json.mkObj [("stage", "funding-payments"), ("outcome", if accepted then "accepted" else "rejected")]
  let selectedLockboxes := scheduledLockboxDisbursements consensus context.height
  let decodedBase := [
    ("op", toJson "funding-match"), ("effectiveHeight", toJson context.height),
    ("context", contextJson (profileWithMoney profile context) context),
    ("fundingStreams", .arr (consensus.subsidy.fundingStreams.map streamJson)),
    ("shieldedOutputs", .arr (shielded.toArray.map fun output => Json.mkObj [
      ("value", output.value), ("scriptPubKey", Zcash.Runtime.Historical.Protocol.hexOfBytes output.recipient)])),
    ("transparentOutputs", .arr (coinbase.outputs.toArray.map fun output => Json.mkObj [
      ("value", output.value), ("scriptPubKey", Zcash.Runtime.Historical.Protocol.hexOfBytes output.scriptPubKey)]))]
  pure (Json.mkObj <| decodedBase ++
    (match suppliedLockboxes with
    | none => []
    | some _ => [("lockboxDisbursements", .arr (selectedLockboxes.toArray.map lockboxJson))]),
    result)

private def componentHistoryFor (branch leafCount : Nat) : History :=
  let nodeCount := expectedNodes leafCount
  let peaks := (List.range (popCount leafCount)).map fun index =>
    ⟨index, (List.range (entryBytes branch)).foldl (fun bytes _ => bytes.push 0) ByteArray.empty⟩
  ⟨branch, leafCount, nodeCount, 0, peaks.toArray⟩

private def componentHistory : History :=
  componentHistoryFor (branchId .canopy) 1

private def installProfile (profile : Profile) (context : CaseContext) : Profile :=
  let base := profileWithMoney profile context
  { base with
    consensus := { base.consensus with
      subsidy := { base.consensus.subsidy with fundingStreams := #[], lockboxDisbursements := #[] } } }

private def installBlock (height : Nat) (ordinaryCount : Nat := 0) : Block :=
  ⟨0, 0, 0, 4, 0, 0x0300ffff, 0, componentHistory.root, 0,
    simpleCoinbase height :: List.replicate ordinaryCount (simpleOrdinary height)⟩

private def installState (profile : Profile) (height : Nat) (before : PoolAmounts) (deferred : Int) : State :=
  let start := genesisState profile (installBlock height) 1
  { start with
    height := height - 1, history := some componentHistory,
    transparentValueBalance := before.transparent,
    sprout := { start.sprout with valueBalance := before.sprout },
    sapling := { start.sapling with active := true, valueBalance := before.sapling },
    orchard := { start.orchard with active := true, valueBalance := before.orchard },
    ironwood := { start.ironwood with active := true, valueBalance := before.ironwood },
    deferredValueBalance := deferred }

private def installationEra (profile : Profile) (context : CaseContext) : Except String Era :=
  match selectPolicy (profileWithMoney profile context) ⟨⟨context.height - 1⟩, context.height⟩ with
  | .selected selected => .ok selected.era
  | _ => .error "installed pools require a supported candidate era"

private def installPrepared (before : State) (era : Era) (delta : PoolAmounts) (deferredNetChange : Int)
    (ordinaryCount : Nat := 0) : Prepared :=
  { block := installBlock (before.height + 1) ordinaryCount, before, era,
    candidateUtxos := before.utxos, candidateSproutNullifiers := before.sprout.nullifiers,
    candidateSaplingNullifiers := before.sapling.nullifiers, scriptContexts := [[]], feeTotal := 0,
    deferredNetChange, sproutDelta := delta.sprout, saplingDelta := delta.sapling,
    transparentDelta := delta.transparent, sproutCommitments := 0, saplingCommitments := 0, jobs := [],
    candidateOrchardNullifiers := before.orchard.nullifiers, orchardDelta := delta.orchard, orchardCommitments := 0,
    candidateIronwoodNullifiers := before.ironwood.nullifiers, ironwoodDelta := delta.ironwood,
    ironwoodCommitments := 0 }

private def installedHistory (prepared : Prepared) : History :=
  let leafCount := if prepared.effective.history.reset then 1 else
    match prepared.before.history with
    | none => 1
    | some history => history.leafCount + 1
  componentHistoryFor prepared.effective.history.branch leafCount

private def installCompletion (prepared : Prepared) : Completion :=
  { sigops := 0, sprout := prepared.before.sprout.current, sapling := prepared.before.sapling.current,
    trace := [], history := some (installedHistory prepared), recovered := [],
    orchard := prepared.before.orchard.current, ironwood := prepared.before.ironwood.current,
    blockCommitment := some prepared.block.commitment }

private def installedPoolsJson (state : State) : Json := Json.mkObj [
  ("transparent", state.transparentValueBalance), ("sprout", state.sprout.valueBalance),
  ("sapling", state.sapling.valueBalance), ("orchard", state.orchard.valueBalance),
  ("ironwood", state.ironwood.valueBalance), ("deferred", state.deferredValueBalance)]

private def runInstalledPools (profile : Profile) (context : CaseContext) (input : JObject) : Except String (Json × Json) := do
  let beforeJson ← field input "before"
  let before ← object beforeJson
  let beforePools ← decodePools beforeJson true
  let beforeDeferred ← optional before "deferred" integer 0
  let delta ← decodePools (← field input "chainDelta")
  let contribution ← integer (← field input "deferredContribution")
  let suppliedDisbursement := input.get? "deferredDisbursement"
  let disbursement ← match suppliedDisbursement with
    | none => pure 0
    | some value => integer value
  let semanticBase := [
    ("op", toJson "installed-pools"), ("effectiveHeight", toJson context.height),
    ("context", contextJson (installProfile profile context) context),
    ("before", Json.mkObj [("transparent", beforePools.transparent), ("sprout", beforePools.sprout),
      ("sapling", beforePools.sapling), ("orchard", beforePools.orchard),
      ("ironwood", beforePools.ironwood), ("deferred", beforeDeferred)]),
    ("chainDelta", poolsJson delta), ("deferredContribution", toJson contribution)]
  let semantic := Json.mkObj <| semanticBase ++
    (match suppliedDisbursement with
    | none => []
    | some _ => [
      ("deferredDisbursement", toJson disbursement),
      ("deferredNetChange", toJson (contribution - disbursement))])
  let era ← installationEra profile context
  let state := installState (installProfile profile context) context.height beforePools beforeDeferred
  let prepared := installPrepared state era delta (contribution - disbursement)
  match acceptPrepared prepared (installCompletion prepared) with
  | .ok after => pure (semantic,
      Json.mkObj [("stage", "installed-pools"), ("outcome", "accepted"),
        ("proposed", installedPoolsJson after), ("total", after.transparentValueBalance + after.sprout.valueBalance +
          after.sapling.valueBalance + after.orchard.valueBalance + after.ironwood.valueBalance +
            after.deferredValueBalance)])
  | .error _ => pure (semantic,
      Json.mkObj [("stage", "installed-pools"), ("outcome", "rejected"),
        ("reason", "amount-or-prerequisite")])

private def runDeferredRecurrence (profile : Profile) (context : CaseContext) (input : JObject) : Except String (Json × Json) := do
  let initial ← integer (← field input "initialDeferredBalance")
  let blocks ← (← array (← field input "blocks")).toList.mapM fun value => do
    let block ← object value
    let suppliedDisbursement := block.get? "deferredDisbursement"
    let disbursement ← match suppliedDisbursement with
      | none => pure 0
      | some amount => integer amount
    pure (
      ← natural (← field block "height"),
      ← natural (← field block "ordinaryTransactionCount"),
      ← integer (← field block "deferredContribution"),
      disbursement,
      suppliedDisbursement.isSome)
  let blockJson : Nat × Nat × Int × Int × Bool → Json
    | (height, transactionCount, contribution, disbursement, supplied) =>
      Json.mkObj <| [
        ("height", toJson height),
        ("ordinaryTransactionCount", toJson transactionCount),
        ("deferredContribution", toJson contribution)] ++
        (if supplied then [
          ("deferredDisbursement", toJson disbursement),
          ("deferredNetChange", toJson (contribution - disbursement))] else [])
  let rec go : Int → List (Nat × Nat × Int × Int × Bool) → Except String (List Json)
    | _, [] => pure []
    | balance, (height, transactionCount, contribution, disbursement, supplied) :: rest => do
      let caseContext := { context with height }
      let era ← installationEra profile caseContext
      let state := installState (installProfile profile caseContext) height zeroPools balance
      let prepared := installPrepared state era zeroPools (contribution - disbursement) transactionCount
      let after ← acceptPrepared prepared (installCompletion prepared)
        |>.mapError (fun _ => "acceptPrepared deferred recurrence rejected")
      let observed := [
        ("height", toJson height),
        ("ordinaryTransactionCount", toJson transactionCount),
        ("deferredContribution", toJson contribution)] ++
        (if supplied then [
          ("deferredDisbursement", toJson disbursement),
          ("deferredNetChange", toJson (contribution - disbursement))] else []) ++
        [("deferredBalance", toJson after.deferredValueBalance)]
      let tail ← go after.deferredValueBalance rest
      pure (Json.mkObj observed :: tail)
  let observations ← go initial blocks
  pure (
    Json.mkObj [("op", "deferred-recurrence"), ("effectiveHeight", context.height),
      ("context", contextJson (installProfile profile context) context),
      ("initialDeferredBalance", initial), ("blocks", .arr (blocks.toArray.map blockJson))],
    Json.mkObj [("stage", "deferred-recurrence"), ("outcome", "accepted"),
      ("blocks", .arr observations.toArray), ("balances", .arr (observations.toArray.map fun value =>
        match value.getObj?.toOption.bind (·.get? "deferredBalance") with | some balance => balance | none => Json.null))])

private def runFundingHalving (profile : Profile) (context : CaseContext) (input : JObject) : Except String (Json × Json) := do
  let emission ← object (← field input "emission")
  let maxSubsidy ← integer (← field emission "maxSubsidy")
  let slowStart ← natural (← field emission "slowStartInterval")
  let preInterval ← natural (← field emission "preBlossomHalvingInterval")
  let postInterval ← natural (← field emission "postBlossomHalvingInterval")
  let blossomHeight ← natural (← field emission "blossomHeight")
  let heights : List Nat ← (← array (← field input "heights")).toList.mapM natural
  let streams : List FundingStream ← (← array (← field input "streams")).toList.mapM decodeStream
  let base := profileWithMoney profile context
  let consensus : Consensus := { base.consensus with
    activations := { base.consensus.activations with blossom := some blossomHeight },
    subsidy := { base.consensus.subsidy with
      maxSubsidy, slowStartInterval := slowStart, preBlossomHalvingInterval := preInterval,
      postBlossomHalvingInterval := postInterval, fundingStreams := streams.toArray } }
  let subsidies : List Json := heights.map fun (height : Nat) =>
    let rules := rewardsAt consensus height
    Json.mkObj [("height", toJson height),
      ("subsidy", toJson (blockSubsidy rules.emission consensus.subsidy height))]
  let shares : List Json := heights.flatMap fun (height : Nat) =>
    let rules := rewardsAt consensus height
    let scheduled := blockSubsidy rules.emission consensus.subsidy height
    consensus.subsidy.fundingStreams.toList.filterMap fun stream =>
      (activeFundingObligation rules consensus height scheduled stream).map fun obligation =>
        Json.mkObj [("height", toJson height), ("streamId", obligation.streamId), ("value", obligation.value)]
  pure (
    Json.mkObj [("op", "funding-halving"), ("effectiveHeight", context.height),
      ("context", contextJson (profileWithMoney profile context) context),
      ("emission", Json.mkObj [("maxSubsidy", consensus.subsidy.maxSubsidy),
        ("slowStartInterval", consensus.subsidy.slowStartInterval),
        ("preBlossomHalvingInterval", consensus.subsidy.preBlossomHalvingInterval),
        ("postBlossomHalvingInterval", consensus.subsidy.postBlossomHalvingInterval),
        ("blossomHeight", activationJson consensus.activations.blossom)]),
      ("heights", .arr (heights.toArray.map toJson)),
      ("streams", .arr (consensus.subsidy.fundingStreams.map streamJson))],
    Json.mkObj [("stage", "funding-subsidy-basis"), ("outcome", "accepted"),
      ("subsidies", .arr subsidies.toArray), ("shares", .arr shares.toArray)])

private def modelOnly (profile : Profile) (context : CaseContext) (input : JObject) : Except String (Json × Json) := do
  let requested ← integer (← field input "requestedDeferredInput")
  pure (
    Json.mkObj [("op", "deferred-disbursement"), ("effectiveHeight", context.height),
      ("context", contextJson (profileWithMoney profile context) context), ("requestedDeferredInput", requested)],
    Json.mkObj [("execution", "model-only"), ("stage", "applicability"), ("outcome", "not-applicable"),
      ("reason", "NU6 has no deferred-pool disbursement operation")])

private def lockboxSelection (profile : Profile) (context : CaseContext) (input : JObject) : Except String (Json × Json) := do
  let activation ← natural (← field input "lockboxActivation")
  let lockboxes ← (← array (← field input "lockboxDisbursements")).toList.mapM decodeLockboxDisbursement
  let base := (profileWithMoney profile context).consensus
  let consensus := {
    base with
    activations := { base.activations with nu6_1 := some activation }
    subsidy := { base.subsidy with lockboxDisbursements := lockboxes.toArray }
  }
  let selected := scheduledLockboxDisbursements consensus context.height
  pure (
    Json.mkObj [
      ("op", "lockbox-selection"), ("effectiveHeight", context.height),
      ("context", contextJson (profileWithMoney profile context) context),
      ("lockboxActivation", activation),
      ("lockboxDisbursements", .arr (consensus.subsidy.lockboxDisbursements.map lockboxJson))],
    Json.mkObj [
      ("stage", "lockbox-selection"), ("outcome", "accepted"),
      ("disbursements", .arr (selected.toArray.map lockboxJson))])

/-- Decode and re-encode the typed semantic DTO, then observe the named
production entry point. Model-only inputs are explicit and are never
represented as Lean execution. -/
def run (profile : Profile) (input : Json) : Except String (Json × Json) := do
  let value ← object input
  let _ ← validateEnvelope value
  let operation ← string (← field value "op")
  let context ← decodeContext value
  let effective := profileWithMoney profile context
  match contextApplicabilityObservation effective context with
  | some observation =>
      pure (Json.mkObj [("op", operation), ("effectiveHeight", context.height),
        ("context", contextJson effective context)], observation)
  | none =>
      match operation with
      | "pool-prefix" => runPoolPrefix profile context value
      | "transaction-amounts" => runTransactionAmounts profile context value
      | "ordinary-fee-fold" => runFeeFold profile context value
      | "coinbase-claim" => runCoinbaseClaim profile context value
      | "funding-obligations" => runFundingObligations profile context value
      | "funding-match" => runFundingMatch profile context value
      | "installed-pools" => runInstalledPools profile context value
      | "deferred-recurrence" => runDeferredRecurrence profile context value
      | "deferred-disbursement" => modelOnly profile context value
      | "funding-halving" => runFundingHalving profile context value
      | "lockbox-selection" => lockboxSelection profile context value
      | unsupported => throw s!"unsupported monetary operation: {unsupported}"

end Tests.HistoricalMonetaryCases
