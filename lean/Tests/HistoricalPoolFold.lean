module

import Zcash.Runtime.Historical.Protocol
meta import Zcash.Runtime.Historical.Protocol

open Lean
open Zcash.Types Zcash.Network.Historical Zcash.Upgrades.Historical
open Zcash.Validation.Historical
open Zcash.Primitives.Historical (Block)
open Zcash.Commitments.Historical (History)
open Zcash.Runtime.Historical.Protocol (snapshotCursor nextSnapshotFrame)

namespace Tests.HistoricalPoolFold

private def height : Nat := 2726400
private def parentCoins : Int := 800000000000000
private def withdrawal : Int := 700000000000000
private def claim : Int := 1500000137499999
private def fee : Int := 1499999999999999
private def script : ByteArray := ⟨#[0x51]⟩
private def parentPoint : OutPoint := ⟨8, 0⟩
private def withdrawalPoint : OutPoint := ⟨3, 0⟩

private def v4 (hash : Hash32) (inputs : List TxInput) (value : Int) : Transaction :=
  ⟨hash, 4, true, 0x892f2085, 0, 100, 0, inputs, [⟨value, script⟩], by change 1 ≤ UInt32.size; decide,
    [], 0, [], [], none, none, none, none⟩

private def header : Block := ⟨0, 9, 1, 4, 900, 0x0300ffff, 0, 0, 100, []⟩

private def history (era : Era) : History :=
  ⟨branchId era, 1, 1, 71, #[⟨0, ⟨Array.replicate 253 0⟩⟩]⟩

private def spend (point : OutPoint) : TxInput :=
  ⟨point, 0xffffffff, ByteArray.empty⟩

private def withCoin (before : State) (value : Int) : State :=
  { before with
    transparentValueBalance := value
    utxos := before.utxos.insert parentPoint ⟨parentPoint, ⟨value, script⟩, 1, false, 4⟩ }

-- Original Mainnet monetary parameters, but a model parent and header. No
-- native approval, accepted ancestry, or cryptographic claim is made here.
private def modelParent (consensus : Consensus) : State :=
  let profile : Profile := {
    profileId := "accounting-component"
    profileSha256 := ""
    zebraCompatible := true
    consensus := { consensus with pow := { consensus.pow with noRetargeting := true, powLimit := 65_535 } } }
  let start := genesisState profile { header with hash := 1, time := 800 } 1
  withCoin { start with
    height := height - 1
    sapling := { start.sapling with active := true, valueBalance := withdrawal }
    orchard := { start.orchard with active := true }
    history := some (history .nu5) } parentCoins

private def coinbase (before : State) (value : Int) : Transaction :=
  let consensus := before.profile.consensus
  let rules := rewardsAt consensus height
  let scheduled := blockSubsidy rules.emission consensus.subsidy height
  let direct := (activeFundingPayments rules consensus height scheduled).head?
  let miner := value - (direct.map (·.value)).getD 0
  let cb := v4 2 [⟨⟨0, 0xffffffff⟩, 0xffffffff, bip34Prefix height⟩] miner
  { cb with
    expiryHeight := height
    outputs := [⟨miner, script⟩, ⟨(direct.map (·.value)).getD 0, (direct.map (·.recipient.scriptPubKey)).getD script⟩]
    outputsBounded := by change 2 ≤ UInt32.size; decide }

private def withdraw (before : State) (value : Int) : Transaction :=
  { v4 3 [] value with saplingBalance := value, saplingSpends := [⟨before.sapling.current.root, 42⟩] }

private def candidate (before : State) : Block :=
  { header with transactions := [coinbase before claim, withdraw before before.sapling.valueBalance,
    v4 4 [spend parentPoint, spend withdrawalPoint] 1] }

private def review (before : State) : Except String Bool := do
  match prepareBlock before (candidate before) 900 with
  | .ok prepared =>
    unless prepared.feeTotal == fee && prepared.deferredNetChange == 18750000 &&
        prepared.transparentDelta == claim - before.transparentValueBalance + 1 &&
        prepared.saplingDelta == -before.sapling.valueBalance do
      throw "overshoot witness did not reach the exact fee, deferred and final pool effects"
    return true
  | .error (.rejected .prepare .amount) => return false
  | .error _ => throw "overshoot witness failed before the intended checked amount stage"

private def snapshot (state : State) : Option (List String) :=
  let rec collect (cursor : Zcash.Runtime.Historical.Protocol.SnapshotCursor) : Nat → Option (List String)
    | 0 => none
    | n + 1 => match nextSnapshotFrame cursor with
      | none => some []
      | some (frame, next) => (collect next n).map (frame.compress :: ·)
  collect (snapshotCursor state) 20

private def rejectedWithoutMutation (before : State) : Bool :=
  match workerPrepare (.ready before none) (candidate before) 900 with
  | (.ready after none, .rejected .prepare .amount) =>
      (snapshot before).isSome && snapshot before == snapshot after
  | _ => false

private def initialFold (before : State) : Fold :=
  { utxos := before.utxos, sproutNullifiers := ∅, saplingNullifiers := ∅, contextsRev := [[]],
    fees := 0, sproutValueDelta := 0, saplingValueDelta := 0, transparentValueDelta := 0 }

private def ordinary (before : State) (era : Era) (atHeight : Nat) (fold : Fold) (txs : List Transaction) :
    Except RejectReason Fold :=
  applyOrdinaries before (policy before.profile.consensus atHeight era) atHeight 900 fold txs

private def foldResult (name : String) (result : Except RejectReason Fold) (checked : Fold → Bool) :
    Except String Bool :=
  match result with
  | .ok fold => if checked fold then .ok true else .error s!"{name}: unexpected folded amounts"
  | .error .amount => .ok false
  | .error _ => .error s!"{name}: rejected outside the amount stage"

private inductive Pool where
  | transparent | sprout | sapling | orchard
  deriving BEq

private def Pool.name : Pool → String
  | .transparent => "transparent"
  | .sprout => "sprout"
  | .sapling => "sapling"
  | .orchard => "orchard"

private def Pool.seed (fold : Fold) (value : Int) : Pool → Fold
  | .transparent => { fold with transparentValueDelta := value }
  | .sprout => { fold with sproutValueDelta := value }
  | .sapling => { fold with saplingValueDelta := value }
  | .orchard => { fold with orchardValueDelta := value }

private def Pool.amount (fold : Fold) : Pool → Int
  | .transparent => fold.transparentValueDelta
  | .sprout => fold.sproutValueDelta
  | .sapling => fold.saplingValueDelta
  | .orchard => fold.orchardValueDelta

private def decimal (value : Int) : Json := .str (toString value)

private def decimalNat (value : Nat) : Json := .str (toString value)

private def jsonArray (values : List Json) : Json := .arr values.toArray

private def strings (values : List String) : Json := jsonArray (values.map Json.str)

private def poolAmounts (transparent sprout sapling orchard deferred : Int) : Json :=
  Json.mkObj [("transparent", decimal transparent), ("sprout", decimal sprout),
    ("sapling", decimal sapling), ("orchard", decimal orchard), ("deferred", decimal deferred)]

private def stateAmounts (state : State) : Json :=
  poolAmounts state.transparentValueBalance state.sprout.valueBalance state.sapling.valueBalance
    state.orchard.valueBalance state.deferredValueBalance

private def foldAmounts (fold : Fold) : Json :=
  poolAmounts fold.transparentValueDelta fold.sproutValueDelta fold.saplingValueDelta
    fold.orchardValueDelta 0

private def poolDelta (pool : Pool) (value : Int) : Json :=
  match pool with
  | .transparent => poolAmounts value 0 0 0 0
  | .sprout => poolAmounts 0 value 0 0 0
  | .sapling => poolAmounts 0 0 value 0 0
  | .orchard => poolAmounts 0 0 0 value 0

private def transaction (kind format : String) (transparentInputs transparentOutputs : List Int)
    (sproutOld sproutNew saplingBalance orchardBalance : Int) : Json :=
  Json.mkObj [("kind", .str kind), ("format", .str format),
    ("transparent_inputs", jsonArray (transparentInputs.map decimal)),
    ("transparent_outputs", jsonArray (transparentOutputs.map decimal)),
    ("sprout_vpub_old", decimal sproutOld), ("sprout_vpub_new", decimal sproutNew),
    ("sapling_value_balance", decimal saplingBalance), ("orchard_value_balance", decimal orchardBalance)]

private def modelInput (before : State) (entrypoint stage : String) (directGuard : Bool)
    (transactions : List Json) (proofs : List String) (components : Json) : Json :=
  Json.mkObj [("comparison_kind", .str "paired-property-witness"), ("entrypoint", .str entrypoint),
    ("observation_stage", .str stage),
    ("pool_sign_convention",
      .str "stored-chain and fold deltas: positive adds to the stored pool; transaction fields are converted by the model before the prefix guard"),
    ("direct_guard", .bool directGuard),
    ("supplied_context", Json.mkObj [("profile_id", .str before.profile.profileId),
      ("effective_height", decimalNat height), ("era", .str "nu6"),
      ("zebra_compatible", .bool before.profile.zebraCompatible),
      ("validator_scope", .str "synthetic accounting model; native proof, signature, script, ancestry, and receipt validation are not claimed")]),
    ("supplied_state", stateAmounts before), ("supplied_components", components),
    ("transactions", jsonArray transactions), ("unchecked_synthetic_proof_bundles", strings proofs)]

private def coinbaseTransaction (before : State) (value : Int) : Json :=
  let consensus := before.profile.consensus
  let rules := rewardsAt consensus height
  let scheduled := blockSubsidy rules.emission consensus.subsidy height
  let direct := (activeFundingPayments rules consensus height scheduled).head?
  let directValue := (direct.map (·.value)).getD 0
  transaction "coinbase" "v4" [] [value - directValue, directValue] 0 0 0 0

private def withdrawalTransaction (value : Int) : Json :=
  transaction "sapling-withdrawal" "v4" [] [value] 0 0 value 0

-- Each legal unit contribution goes through the ordinary fold. A positive
-- Sprout chain delta would require a forbidden deposit at this height; only
-- the actual signed prefix guard is probed in that direction.
private def boundary (before : State) (pool : Pool) (name : String) (zebraAmount : Int) :
    Except String Bool := do
  let delta := -zebraAmount
  let move : Int := if delta > 0 then 1 else -1
  if pool == .sprout && move > 0 then
    return blockPoolPrefixInRange before.profile height 0 delta 0 0 0
  let prior := pool.seed (initialFold before) (delta - move)
  let funding := [spend parentPoint]
  let tx := match pool with
    | .transparent => if move > 0 then withdraw before 1 else v4 3 funding 0
    | .sprout => { v4 3 [] 1 with joinSplits := [⟨0, 1, before.sprout.current.root, (51, 52), (53, 54)⟩] }
    | .sapling =>
        if move > 0 then
          { v4 3 funding 0 with saplingBalance := -1, saplingCommitments := [43] }
        else withdraw before 1
    | .orchard =>
        { v4 3 (if move > 0 then funding else []) (if move > 0 then 0 else 1) with
          version := 5, versionGroupId := 0x26a7270a, consensusBranchId := some (branchId .nu6), authDigest := some 1,
          orchard := some ⟨true, true, -move, before.orchard.current.root, [⟨44, 45⟩], 4992, false⟩ }
  foldResult name (ordinary before .nu6 height prior [tx]) (fun after => pool.amount after == delta)

private def completionFor (before : State) (block : Block) : Completion :=
  { sigops := 0, sprout := before.sprout.current, sapling := before.sapling.current,
    orchard := before.orchard.current, trace := [], history := some (history .nu6),
    recovered := [], blockCommitment := some block.commitment }

private def fundingFeeBasis (before : State) : Except String Bool := do
  let cb := coinbase before 137500100
  unless cb.outputs.any (fun output => output.value == 12500000) do
    throw "the NU6 8% direct payment was not supplied"
  let block := { header with transactions := [cb, v4 3 [spend parentPoint] 1] }
  let prepared ← (prepareBlock before block 900).mapError (fun _ => "funding basis probe failed at preparation")
  unless prepared.feeTotal == 100 && prepared.deferredNetChange == 18750000 do
    throw "funding basis probe did not bind the positive fee and deferred contribution"
  match acceptPrepared prepared (completionFor before block) with
  | .ok _ => return true
  | .error .funding => return false
  | .error _ => throw "funding basis probe failed outside the funding stage"

private def install (before : State) (twoOrdinary : Bool) : Except String Bool := do
  let block := { header with transactions := coinbase before 137500000 ::
    (if twoOrdinary then [v4 3 [spend parentPoint] 1, v4 4 [spend withdrawalPoint] 1] else []) }
  let prepared ← (prepareBlock before block 900).mapError (fun _ => "installation probe failed at preparation")
  unless prepared.deferredNetChange == 18750000 && prepared.transparentDelta == 137500000 && prepared.feeTotal == 0 do
    throw "installation probe did not prepare the exact NU6 contribution and claim"
  -- Only installation runs here. These are model completion inputs, not
  -- verified trees, commitments, or native receipts.
  match acceptPrepared prepared (completionFor before block) with
  | .ok after =>
      unless after.deferredValueBalance == before.deferredValueBalance + 18750000 &&
          after.transparentValueBalance == before.transparentValueBalance + 137500000 do
        throw "installed amounts do not reflect one deferred contribution and the direct coinbase"
      return true
  | .error .amount => return false
  | .error _ => throw "installation probe failed outside the amount stage"

private def reviewInput (before : State) : Json :=
  modelInput before "prepareBlock" "prepare.amount" false
    [coinbaseTransaction before claim, withdrawalTransaction before.sapling.valueBalance,
      transaction "transparent-spend" "v4"
        [before.transparentValueBalance, before.sapling.valueBalance] [1] 0 0 0 0]
    ["No byte proof bundle is supplied to this accounting model"]
    (Json.mkObj [("block_time", decimal 900)])

private def boundaryInput (before : State) (pool : Pool) (zebraAmount : Int) : Json :=
  let delta := -zebraAmount
  let move : Int := if delta > 0 then 1 else -1
  let prior := pool.seed (initialFold before) (delta - move)
  let components := Json.mkObj [("target_pool", .str pool.name),
    ("requested_zebra_amount", decimal zebraAmount), ("computed_chain_delta", decimal delta),
    ("supplied_fold", foldAmounts prior)]
  if pool == .sprout && move > 0 then
    modelInput before "blockPoolPrefixInRange" "pool-prefix-guard" true []
      ["No byte proof bundle is supplied to this accounting model"]
      (Json.mkObj [("target_pool", .str pool.name), ("guard_deltas", poolDelta pool delta)])
  else
    let tx := match pool with
      | .transparent =>
          if move > 0 then withdrawalTransaction 1
          else transaction "ordinary-transparent" "v4" [1] [0] 0 0 0 0
      | .sprout => transaction "ordinary-sprout" "v4" [] [1] 0 1 0 0
      | .sapling =>
          if move > 0 then transaction "ordinary-sapling" "v4" [1] [0] 0 0 (-1) 0
          else withdrawalTransaction 1
      | .orchard =>
          transaction "ordinary-orchard" "v5" (if move > 0 then [1] else [])
            (if move > 0 then [0] else [1]) 0 0 0 (-move)
    modelInput before "applyOrdinaries" "ordinary.amount" false [tx]
      ["No byte proof bundle is supplied to this accounting model"] components

private def installInput (before : State) (twoOrdinary : Bool) : Json :=
  let ordinary :=
    if twoOrdinary then
      [transaction "first-ordinary" "v4" [before.transparentValueBalance] [1] 0 0 0 0,
        transaction "second-ordinary" "v4" [1] [1] 0 0 0 0]
    else []
  modelInput before "acceptPrepared" "install.amount" false
    (coinbaseTransaction before 137500000 :: ordinary)
    ["No byte proof bundle is supplied to this accounting model"]
    (Json.mkObj [("supplied_completion",
      .str "synthetic model trees and history; no verified tree, commitment, or native receipt"),
      ("two_ordinary", .bool twoOrdinary)])

private structure ProbedCase where
  name : String
  accepted : Bool
  input : Json

private def probe (consensus : Consensus) : Except String Json := do
  let max := consensus.subsidy.maxMoney
  let before := modelParent consensus
  let one := withCoin before 1
  let start := initialFold one
  let crossing := max - claim + 1
  let coinbasePrefix := withCoin { before with sapling := { before.sapling with valueBalance := crossing } }
    (fee + 1 - crossing)
  let zeroSapling := { one with sapling := { one.sapling with valueBalance := 0 } }
  let ordinaryWithPrefix := [withdraw before 1]
  let atCanopy := consensus.activations.canopy.getD 0
  let letsCross := fun fold => fold.transparentValueDelta == max + 1
  let checkedBoundary := { start with transparentValueDelta := max }
  let zcashd := { before with profile := { before.profile with zebraCompatible := false } }
  let deferredOnce := { zeroSapling with deferredValueBalance := 1 }
  let installedPool := { zeroSapling with transparentValueBalance := max }
  let installedTotal := { zeroSapling with transparentValueBalance := max - 137500000 }
  let installedBoundary := { zeroSapling with transparentValueBalance := max - 156250000 }
  let installedNegative := { zeroSapling with transparentValueBalance := -137500001 }
  let cancellation := [withdraw before max, v4 4 [spend withdrawalPoint] 0]
  let withPriorFee := { start with fees := 1 }
  let cancellationInput := fun seed => modelInput one "applyOrdinaries" "ordinary.fee-total" false
    [withdrawalTransaction max,
      transaction "cancelling-transparent-spend" "v4" [max] [0] 0 0 0 0]
    ["No byte proof bundle is supplied to this accounting model"]
    (Json.mkObj [("supplied_fold", foldAmounts seed), ("starting_fees", decimal seed.fees)])
  let feeOverflow ← foldResult "ordinary-fee-accumulation-over-cap"
    (ordinary one .nu6 height withPriorFee cancellation)
    (fun after => after.transparentValueDelta == 0 && after.fees == max + 1)
  let cases : List ProbedCase := [
    { name := "overshoot-then-cancel", accepted := ← review before, input := reviewInput before },
    { name := "balanced-transaction-staging", accepted := ← foldResult "balanced-transaction-staging"
        (ordinary one .nu6 height checkedBoundary [v4 3 [spend parentPoint] 1])
        (fun after => after.transparentValueDelta == max && after.fees == 0),
      input := modelInput one "applyOrdinaries" "ordinary.amount" false
        [transaction "balanced-transparent" "v4" [1] [1] 0 0 0 0]
        ["No byte proof bundle is supplied to this accounting model"]
        (Json.mkObj [("supplied_fold", foldAmounts checkedBoundary)]) },
    { name := "within-range-cancellation", accepted := ← foldResult "within-range-cancellation"
        (ordinary one .nu6 height start cancellation)
        (fun after => after.transparentValueDelta == 0 && after.fees == max),
      input := cancellationInput start },
    { name := "coinbase-prefix", accepted := ← review coinbasePrefix, input := reviewInput coinbasePrefix },
    { name := "deferred-once", accepted := ← install deferredOnce true, input := installInput deferredOnce true },
    { name := "installed-pool-bound", accepted := ← install installedPool false, input := installInput installedPool false },
    -- No individual coordinate exceeds M; the separate deferred addition crosses the total.
    { name := "installed-total-bound", accepted := ← install installedTotal false, input := installInput installedTotal false },
    { name := "installed-boundary", accepted := ← install installedBoundary false, input := installInput installedBoundary false }]
  let limits ← [Pool.transparent, .sprout, .sapling, .orchard].flatMapM fun pool =>
    [("max", max), ("min", -max), ("above-max", max + 1), ("below-min", -max - 1)].mapM fun (suffix, amount) => do
      let name := pool.name ++ "-" ++ suffix
      return { name, accepted := ← boundary one pool name amount, input := boundaryInput one pool amount }
  let extensionVerdict ← install installedNegative false
  let feeParent := withCoin zeroSapling 101
  let feeBasisVerdict ← fundingFeeBasis feeParent
  let feeBasisInput := modelInput feeParent "acceptPrepared" "finalize.funding" false
    [coinbaseTransaction feeParent 137500100, transaction "fee-100" "v4" [101] [1] 0 0 0 0]
    ["Supplied completion; not native verification"]
    (Json.mkObj [("subsidy", decimal 156250000), ("direct", decimal 12500000), ("fee", decimal 100),
                 ("deferred", decimal 18750000)])
  let beforeCanopy ← foldResult "pre-canopy"
    (ordinary one .heartwood (atCanopy - 1) checkedBoundary ordinaryWithPrefix) letsCross
  let canopy ← foldResult "canopy"
    (ordinary one .canopy atCanopy checkedBoundary ordinaryWithPrefix) letsCross
  let zcashdInstall ← install { zeroSapling with profile := zcashd.profile, transparentValueBalance := max } false
  let controls := [("pre-canopy-unchanged", beforeCanopy), ("canopy-guard-active", !canopy),
    ("zcashd-only-prefix-unchanged", ← review zcashd), ("zcashd-only-install-unchanged", zcashdInstall),
    ("worker-prepare-nonmutation", rejectedWithoutMutation before)]
  let scopeInput (atHeight : Nat) := Json.mkObj [
    ("observation_stage", "ordinary.amount"), ("entrypoint", "applyOrdinaries"),
    ("height", atHeight), ("zebraCompatible", true), ("canopyActivation", atCanopy),
    ("supplied_chain_transparent_delta", max), ("transactions", toJson [withdrawalTransaction 1])]
  let object := fun (values : List (String × Bool)) => Json.mkObj (values.map fun (name, value) => (name, Json.bool value))
  let allCases := cases ++ limits
  return Json.mkObj [("scope", .str "synthetic-accounting-components"),
    ("cases", object (allCases.map fun item => (item.name, item.accepted))),
    ("semantic_inputs", Json.mkObj (allCases.map fun item => (item.name, item.input))),
    ("controls", object controls),
    ("scope_control_inputs", Json.mkObj [
      ("canopy-guard-active", scopeInput atCanopy),
      ("zcashd-only-prefix-unchanged", reviewInput zcashd)]),
    ("extension_cases", Json.mkObj [
      ("installed-negative-transparent", Json.mkObj [
        ("scope", "synthetic-supplied-parent"), ("accepted", extensionVerdict),
        ("input", installInput installedNegative false)]),
      ("funding-basis-excludes-positive-fees", Json.mkObj [
        ("scope", "synthetic-supplied-parent"), ("accepted", feeBasisVerdict), ("input", feeBasisInput)]),
      ("ordinary-fee-accumulation-over-cap", Json.mkObj [
        ("scope", "synthetic-supplied-parent"), ("accepted", feeOverflow), ("input", cancellationInput withPriorFee)])])]

end Tests.HistoricalPoolFold

open Tests.HistoricalPoolFold in
public def main (args : List String) : IO Unit := do
  let [profile] := args | throw (IO.userError "expected the bound Mainnet profile path")
  let document ← IO.FS.readFile profile
  let result := do
    let json ← Json.parse document
    let consensus ← Zcash.Runtime.Historical.Protocol.decodeConsensus (← json.getObjVal? "consensus")
    probe consensus
  match result with
  | .ok report => IO.println report.compress
  | .error reason => throw (IO.userError reason)
