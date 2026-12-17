module

import Zcash.Runtime.Historical.Protocol
import Zcash.Accounting.Historical.Exec

namespace Zcash.Runtime.Historical.PolicyObserver

open Lean Zcash.Network.Historical Zcash.Upgrades.Historical Zcash.Validation.Historical

private def eraLabel : Era → String
  | .sprout => "sprout" | .overwinter => "overwinter" | .sapling => "sapling" | .blossom => "blossom"
  | .heartwood => "heartwood" | .canopy => "canopy" | .nu5 => "nu5" | .nu6 => "nu6"
  | .nu6_1 => "nu6_1" | .nu6_2 => "nu6_2" | .nu6_3 => "nu6_3" | .nu7 | .unsupportedNu7 => "nu7"

private def circuitLabel : Zcash.Pools.Orchard.Historical.CircuitRevision → String
  | .insecurePreNu62 => "InsecurePreNu6_2"
  | .fixedPostNu62 => "FixedPostNu6_2"
  | .postNu63 => "PostNu6_3"

private def claim (rules : Zcash.Accounting.Historical.RewardRules) (consensus : Consensus)
    (height : Nat) (parentReserve subsidy deferred fees transparent sapling orchard : Int) : Json := Id.run do
  let feeInRange := moneyRange consensus fees
  let inputInRange := feeInRange && moneyRange consensus transparent &&
    signedMoneyRange consensus sapling && signedMoneyRange consensus orchard
  -- This projects the monetary fields only. It does not assert proof, encoding,
  -- or full coinbase validity for the supplied shielded components.
  let coinbase : Transaction := {
    hash := 0, version := 5, overwintered := true, versionGroupId := 0x26a7270a,
    expiryHeight := height, rawSize := 0, lockTime := 0,
    inputs := [⟨⟨0, 0xffffffff⟩, 0xffffffff, ByteArray.empty⟩],
    outputs := [⟨transparent, ByteArray.empty⟩], outputsBounded := by change 1 ≤ UInt32.size; decide,
    joinSplits := [], saplingBalance := sapling, saplingSpends := [],
    saplingCommitments := if sapling == 0 then [] else [0],
    orchard := if orchard == 0 then none else some {
      enableSpends := false, enableOutputs := true, valueBalance := orchard,
      anchor := 0, actions := [⟨0, 0⟩], proofLength := 0 } }
  let derived := if inputInRange then coinbaseOutputValue consensus coinbase else none
  let checked := derived.bind fun value => checkedCoinbaseClaim rules consensus height value fees parentReserve
  let (stage, kind) :=
    if !inputInRange then ("input_construction", "amount_domain")
    else if derived.isNone then ("derived_value", "rejected")
    else match checked with
      | none => ("claim_amount", "rejected")
      | some true => ("claim", "accepted")
      | some false => ("claim", "rejected")
  return Json.mkObj [
    ("fees", fees), ("coinbaseValue", toJson derived),
    ("claimedInRange", derived.any fun value => (checkedSignedAdd consensus value deferred).isSome),
    ("availableInRange", (checkedNsmAccounting rules consensus height fees parentReserve).any
      fun result => (checkedAdd consensus subsidy result.2.minerFees).isSome),
    ("feeInRange", feeInRange),
    ("input", Json.mkObj [
      ("kind", if sapling == 0 && orchard == 0 then "transparent_only" else "signed_shielded_components"),
      ("transparentValue", transparent), ("saplingValueBalance", sapling),
      ("orchardValueBalance", orchard), ("deferredBalanceChange", deferred)]),
    ("accepted", checked.getD false),
    ("modelVerdict", Json.mkObj [
      ("origin", "Zcash.Validation.Historical.coinbaseOutputValue -> checkedCoinbaseClaim"),
      ("stage", stage), ("kind", kind)])]

private def nsmVector (rules : Zcash.Accounting.Historical.RewardRules) (consensus : Consensus)
    (height : Nat) (parentReserve scheduled deferred fees : Int) : Except String Json := do
  let (totalSubsidy, change) ← match checkedNsmAccounting rules consensus height fees parentReserve with
    | some result => pure result
    | none => throw s!"invalid supplied NSM arithmetic context at {height} for aggregate fees {fees}"
  let exactCoinbase := totalSubsidy - deferred + change.minerFees
  let partition : List Int := if fees == 2 then [1, 1] else []
  let separatelyRoundedContribution :=
    if fees == 2 then Zcash.Accounting.Historical.nsmFeeContribution 1 +
      Zcash.Accounting.Historical.nsmFeeContribution 1 else 0
  return Json.mkObj [
    ("id", s!"fee-{fees}"), ("aggregateFees", fees), ("feePartition", toJson partition),
    ("separatelyRoundedContribution", separatelyRoundedContribution),
    ("scheduledSubsidy", scheduled), ("additionalSubsidy", change.additionalSubsidy),
    ("reissuancePayout", change.additionalSubsidy), ("totalSubsidy", totalSubsidy),
    ("feeContribution", change.feeContribution),
    ("minerEntitlement", change.minerFees),
    ("logicalParentReserve", nsmLogicalParentReserve consensus height parentReserve),
    ("nextReserve", change.childReserve),
    ("exactCoinbase", exactCoinbase),
    ("claims", Json.mkObj [
      ("exact", claim rules consensus height parentReserve totalSubsidy deferred fees exactCoinbase 0 0),
      ("under", claim rules consensus height parentReserve totalSubsidy deferred fees (exactCoinbase - 1) 0 0),
      ("over", claim rules consensus height parentReserve totalSubsidy deferred fees (exactCoinbase + 1) 0 0)])]


private def observation (consensus : Consensus) (storedReserve : Option Int) (height : Nat) : Except String Json := do
  if selectAt consensus ⟨⟨height - 1⟩, height⟩ == .unsupportedNu8 then
    return Json.mkObj [
      ("height", toJson height), ("era", .str "nu8"), ("branchId", .null),
      ("adapterCapability", Json.mkObj [
        ("historicalAdapterSupportsHeight", false), ("boundary", "nu8")])]
  let (era, selected) ← match selectAt consensus ⟨⟨height - 1⟩, height⟩ with
    | .selected policy => pure (policy.era, some policy)
    | .unsupportedNu7 => pure (.unsupportedNu7, none)
    | _ => throw s!"invalid deployment or non-successor height: {height}"
  let branch := branchId era
  let rules := rewardsAt consensus height
  let supported := selected.isSome
  let selection := Json.mkObj [
    ("v4EligibleBySelectedEra", selected.any fun p => p.format.acceptsVersion 4 true 0x892f2085 0),
    ("v5EligibleBySelectedEra", selected.any fun p => p.format.acceptsVersion 5 true 0x26a7270a 0),
    ("v6EligibleBySelectedEra", selected.any fun p => p.format.acceptsVersion 6 true 0xd884b698 0),
    ("exactCoinbaseBySelectedEra", rules.exactCoinbase)]
  let capability := Json.mkObj [
    ("historicalAdapterSupportsHeight", supported),
    ("boundary", "nu7")]
  let identity : List (String × Json) := [("height", height), ("era", eraLabel era), ("branchId", branch),
    ("exactCoinbase", rules.exactCoinbase), ("eraSelection", selection), ("adapterCapability", capability),
    ("orchardRestricted", orchardActionsDisabled consensus height),
    ("orchardEnabled", selected.any Policy.orchard), ("ironwoodEnabled", selected.any Policy.ironwood),
    ("orchardCircuit", toJson ((selected.bind Policy.orchardCircuit).map circuitLabel)),
    ("ironwoodCircuit", toJson ((selected.bind fun p => if p.ironwood then p.orchardCircuit else none).map circuitLabel)),
    ("orchardCanonicalProofs", selected.any Policy.orchardCanonicalProofs),
    ("historyReset", selected.any fun p => p.history.reset)]
  if !supported then return Json.mkObj identity
  if consensus.nu7.any (fun p => height ≥ p.nsmReissuanceHeight) && storedReserve.isNone then
    throw s!"height {height} requires an explicit --stored-nsm-reserve"
  let parentReserve := storedReserve.getD 0
  let scheduled := blockSubsidy rules.emission consensus.subsidy height
  let (subsidy, change) ← match checkedNsmAccounting rules consensus height 0 parentReserve with
    | some result => pure result
    | none => throw s!"invalid supplied parent reserve at {height}"
  let deferred := deferredContribution rules consensus height subsidy
  let deferredNet := deferredNetChange rules consensus height subsidy
  let lockboxDisbursements := (scheduledLockboxDisbursements consensus height).map fun disbursement =>
    Json.mkObj [("address", disbursement.address),
      ("scriptPubKey", Protocol.hexOfBytes disbursement.scriptPubKey), ("value", disbursement.value)]
  let claimable := subsidy - deferredNet
  let nsmAccounting ← if era == .nu7 then
    let vectors ← (List.range 20).mapM fun fee =>
      nsmVector rules consensus height parentReserve scheduled deferredNet (Int.ofNat fee)
    pure (some (Json.mkObj [
      ("scope", "supplied_context_component"),
      ("sourceRefinement", "Zcash.Accounting.Historical.checkedNsmTransition_iff_source"),
      ("fractionNumerator", nsmFractionNumerator consensus),
      ("reissuanceActive", nsmReissuanceActive rules consensus height),
      ("logicalParentReserve", nsmLogicalParentReserve consensus height parentReserve),
      ("vectors", toJson vectors)]))
  else pure none
  let nsmMetadata := nsmAccounting.toList.map fun accounting => ("nsmAccounting", accounting)

  let observeClaim := claim rules consensus height parentReserve subsidy deferredNet
  let baseClaims : List (String × Json) := [
    ("zeroFees", observeClaim 0 claimable 0 0),
    ("nonzeroFees", observeClaim 1 (claimable + 1) 0 0),
    ("underclaim", observeClaim 0 (max 0 (claimable - 1)) 0 0),
    ("overclaim", observeClaim 0 (claimable + 1) 0 0),
    ("maxCoinbase", observeClaim 0 consensus.subsidy.maxMoney 0 0),
    ("maxFees", observeClaim consensus.subsidy.maxMoney claimable 0 0),
    ("negativeFee", observeClaim (-1) claimable 0 0),
    ("outOfRangeCoinbase", observeClaim 0 (consensus.subsidy.maxMoney + 1) 0 0)]
  let claimCases := if era.hasOrchard then
    baseClaims ++ [("signedShielded", observeClaim 0 (claimable - 36) (-17) (-19))]
    else baseClaims
  let projections := if era.hasOrchard then [
    ("saplingOnly", observeClaim 0 (claimable - 17) (-17) 0),
    ("orchardOnly", observeClaim 0 (claimable - 19) 0 (-19)),
    ("signedNegative", observeClaim 0 0 3 2),
    ("derivedOverflowThenCancel", observeClaim 0 consensus.subsidy.maxMoney (-1) 1)]
    else []
  let funding := (consensus.subsidy.fundingStreams.toList.mergeSort (fun a b => a.id ≤ b.id)).filterMap fun stream => do
    let obligation ← activeFundingObligation rules consensus height subsidy stream
    let (index, address, script) := match obligation.recipient with
      | .deferred => (Json.null, Json.null, Json.null)
      | .direct address => (toJson (fundingPeriodIndex consensus stream height), toJson address.encoded,
          toJson (Protocol.hexOfBytes address.scriptPubKey))
    pure (Json.mkObj [("id", stream.id), ("startHeight", stream.startHeight), ("endHeight", stream.endHeight),
      ("numerator", stream.numerator), ("denominator", stream.denominator), ("index", index),
      ("encoded", address), ("scriptPubKey", script), ("value", obligation.value), ("roundedAt107", fundingShare 107 stream)])
  let reserveMetadata := if era == .nu7 then [
      ("totalSubsidy", toJson subsidy), ("parentStoredNsmValueBalance", toJson parentReserve),
      ("nextNsmValueBalanceWithoutFees", toJson change.childReserve)] else []
  return Json.mkObj (identity ++ [("halving", toJson (halving rules.emission consensus.subsidy height)),
    ("subsidy", scheduled), ("funding", toJson funding), ("deferred", deferred),
    ("lockboxDisbursements", toJson lockboxDisbursements), ("deferredNetChange", deferredNet),
    ("claimCases", Json.mkObj claimCases), ("claimProjectionCases", Json.mkObj projections)] ++
      reserveMetadata ++ nsmMetadata)

private def readReport (document heights : String) (storedReserve : Option Int) : Except String Json := do
  let consensus ← Protocol.decodeConsensus (← (← Json.parse document).getObjVal? "consensus")
  let heights ← (heights.splitOn ",").mapM fun height =>
    match height.toNat? with
    | some value => pure value
    | none => throw s!"invalid observation height: {height}"
  let rows ← heights.mapM (observation consensus storedReserve)
  return Json.mkObj [("schemaVersion", toJson (4 : Nat)), ("outcome", "ok"), ("observations", toJson rows)]

def run (args : List String) : IO UInt32 := do
  let observe (profile heights : String) (storedReserve : Option Int) : IO UInt32 := do
    match readReport (← IO.FS.readFile profile) heights storedReserve with
    | .ok result => IO.println (Json.compress result); return 0
    | .error problem => IO.eprintln problem; return 1
  match args with
  | [profile, "--heights", heights] => observe profile heights none
  | [profile, "--heights", heights, "--stored-nsm-reserve", reserve] =>
    match reserve.toInt? with
    | some value => observe profile heights (some value)
    | none => IO.eprintln "invalid --stored-nsm-reserve"; return 2
  | _ =>
    IO.eprintln "historical_policy_observer PROFILE --heights H,H,... [--stored-nsm-reserve ZAT]"
    return 2

end Zcash.Runtime.Historical.PolicyObserver

public def main (args : List String) : IO UInt32 := Zcash.Runtime.Historical.PolicyObserver.run args
