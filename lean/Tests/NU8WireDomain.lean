module
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
import all Zcash.Network.Historical
import all Zcash.Experimental.NU8.Zip219.RuleExec
public import Zcash.Experimental.NU8.Acceptance.DomainProofs
meta import Zcash.Experimental.NU8.Acceptance.Domain
public import Zcash.Runtime.Historical.Protocol
meta import Zcash.Runtime.Historical.Protocol

@[expose] public section

open Zcash.Network.Historical Zcash.Experimental.NU8.Acceptance

namespace Tests.NU8WireDomain

/-- A parameter-defined private deployment, not an imported fixture or an
assertion of accepted ancestry. -/
def profile : Profile :=
  ⟨"independent-private-deployment", "0000000000000000000000000000000000000000000000000000000000000000",
   ⟨⟨0, 0, "", 0, ByteArray.empty, 0, ByteArray.empty⟩,
    ⟨some 1, some 2, some 3, some 4, some 5, some 6,
     some 7, some 8, some 9, some 10, some 480, some 500⟩,
    ⟨200, 9, 1, 17, 16, 32, 150, 75, true, none⟩,
    ⟨2100000000000000, 1250000000, 0, 144, 288, 100, false,
     #[⟨"founder", ByteArray.empty⟩], 6, #[], #[]⟩,
    ⟨0, none, 0, false, none⟩, none, some ⟨0, 500⟩, none⟩, false⟩

theorem enabled : Deployment.enabled profile 500 = true := by
  simp [Deployment.enabled, Deployment.Parameters, Deployment.Equihash,
    Deployment.WireRepresentable, Deployment.WireIntegers, Deployment.WireEncoding, Deployment.required, profile,
    Zcash.Experimental.NU8.Zip219.validProfile, validDeployment, validActivations,
    validLockboxDisbursements, validOrchardRestriction, validNu7Parameters,
    validFundingStreams, fundingRangeConditions, fundingRateConditions, fundingCoverageConditions,
    Zcash.Experimental.NU8.Zip219.schedule, strictlyBefore, activeAt,
    nu7SpacingRatio, postNu7HalvingInterval, nsmFractionNumerator, nsmFractionDenominator,
    rangeGroups, rateGroups, Deployment.heightLimit, UInt32.size,
    Zcash.Header.Historical.averagingWindowAt, Zcash.Header.Historical.medianTimeWindow,
    nu7ActiveAt]
  decide

example : Deployment.Admissible profile 500 :=
  (Deployment.enabled_iff ..).mp enabled
example : Deployment.select profile 500 = .ok (.modern 500) :=
  (Deployment.select_iff ..).mpr ⟨(Deployment.enabled_iff ..).mp enabled, by decide, by decide⟩

/-- Both maintained Equihash parameter sets are inhabited by this deployment
family. No admitted deployment is assumed. -/
def equihashFamily : Bool → Profile
  | false => profile
  | true => { profile with consensus := { profile.consensus with
      pow := { profile.consensus.pow with equihashN := 48, equihashK := 5 } } }

theorem equihashFamily_enabled (small : Bool) :
    Deployment.enabled (equihashFamily small) 500 = true := by
  cases small
  · exact enabled
  · simp [equihashFamily, Deployment.enabled, Deployment.Parameters, Deployment.Equihash,
      Deployment.WireRepresentable, Deployment.WireIntegers, Deployment.WireEncoding, Deployment.required, profile,
      Zcash.Experimental.NU8.Zip219.validProfile, validDeployment, validActivations,
      validLockboxDisbursements, validOrchardRestriction, validNu7Parameters,
      validFundingStreams, fundingRangeConditions, fundingRateConditions, fundingCoverageConditions,
      Zcash.Experimental.NU8.Zip219.schedule, strictlyBefore, activeAt,
      nu7SpacingRatio, postNu7HalvingInterval, nsmFractionNumerator, nsmFractionDenominator,
      rangeGroups, rateGroups, Deployment.heightLimit, UInt32.size,
      Zcash.Header.Historical.averagingWindowAt, Zcash.Header.Historical.medianTimeWindow,
      nu7ActiveAt]
    decide

theorem equihashFamily_admissible (small : Bool) :
    Deployment.Admissible (equihashFamily small) 500 :=
  (Deployment.enabled_iff ..).mp (equihashFamily_enabled small)

def mtp (h : Option Nat) : Profile :=
  { profile with consensus := { profile.consensus with
    exceptions := { profile.consensus.exceptions with mtpFutureFirstHeight := h } } }

def minimumDifficulty (h : Option Nat) : Profile :=
  { profile with consensus := { profile.consensus with
    pow := { profile.consensus.pow with minDifficultyAfterParentHeight := h } } }

macro "checkWire" : tactic =>
  `(tactic| (simp [Deployment.WireRepresentable, Deployment.WireIntegers, Deployment.WireEncoding, mtp, minimumDifficulty, profile,
    Zcash.Experimental.NU8.Zip219.schedule]; all_goals decide))

example : Deployment.WireRepresentable (mtp none).consensus := by checkWire
example : Deployment.WireRepresentable (mtp (some 499)).consensus := by checkWire
example : Deployment.WireRepresentable (mtp (some 501)).consensus := by checkWire
example : Deployment.WireRepresentable (mtp (some (2^32-1))).consensus := by checkWire
example : ¬ Deployment.WireRepresentable (mtp (some (2^32))).consensus := by checkWire
example : Deployment.WireRepresentable (minimumDifficulty none).consensus := by checkWire
example : Deployment.WireRepresentable (minimumDifficulty (some 499)).consensus := by checkWire
example : Deployment.WireRepresentable (minimumDifficulty (some 501)).consensus := by checkWire
example : Deployment.WireRepresentable (minimumDifficulty (some (2^32-1))).consensus := by checkWire
example : ¬ Deployment.WireRepresentable (minimumDifficulty (some (2^32))).consensus := by checkWire

example : Deployment.enabled (mtp (some (2^32))) 500 = false := by
  simp [Deployment.enabled, Deployment.Parameters, Deployment.WireRepresentable, Deployment.WireIntegers, Deployment.WireEncoding, mtp, profile]

example : Deployment.enabled (minimumDifficulty (some (2^32))) 500 = false := by
  simp [Deployment.enabled, Deployment.Parameters, Deployment.WireRepresentable, Deployment.WireIntegers, Deployment.WireEncoding, minimumDifficulty, profile]

example : Deployment.enabled {profile with consensus := {profile.consensus with
    genesis := {profile.consensus.genesis with rawHex := "ab0"}}} 500 = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have even := ((Deployment.enabled_iff ..).mp h).wireRepresentable.2.2.1
  exact (by decide : "ab0".length % 2 ≠ 0) even

open Lean Zcash.Runtime.Historical.Protocol

example : decodeWireU32 (toJson (2^32-1 : Nat)) = .ok (2^32-1) := by
  apply (decodeWireU32_iff ..).mpr
  constructor
  · rfl
  · decide

example : decodeWireU32 (toJson (2^32 : Nat)) ≠ .ok (2^32) := by
  intro h
  have := (decodeWireU32_iff ..).mp h
  omega

example : decodeWireI64 (toJson (-(2^63) : Int)) = .ok (-(2^63)) := by
  apply (decodeWireI64_iff ..).mpr
  constructor
  · rfl
  · decide

private def consensusJson (mtp minDifficulty : Option Nat)
    (checkpoint : Option (Nat × Int)) : Json :=
  let hash := Json.str "0000000000000000000000000000000000000000000000000000000000000000"
  let cp := match checkpoint with
    | none => Json.null
    | some (height, value) => Json.mkObj [("height", toJson height),
        ("blockHash", hash), ("value", toJson value)]
  Json.mkObj [
    ("genesis", Json.mkObj [("blockHash", hash), ("rawSha256", hash), ("rawHex", .str ""),
      ("emptySproutRoot", hash), ("emptySproutFrontier", .str ""),
      ("emptySaplingRoot", hash), ("emptySaplingFrontier", .str "")]),
    ("activations", Json.mkObj [("overwinter", toJson (1 : Nat)), ("sapling", toJson (2 : Nat)),
      ("blossom", toJson (3 : Nat)), ("heartwood", toJson (4 : Nat)),
      ("canopy", toJson (5 : Nat)), ("nu5", toJson (6 : Nat)),
      ("nu6", toJson (7 : Nat)), ("nu6_1", toJson (8 : Nat)), ("nu6_2", toJson (9 : Nat)),
      ("nu6_3", toJson (10 : Nat)), ("nu7", toJson (480 : Nat)), ("nu8", toJson (500 : Nat))]),
    ("pow", Json.mkObj [("equihashN", toJson (200 : Nat)), ("equihashK", toJson (9 : Nat)),
      ("powLimit", hash), ("averagingWindow", toJson (17 : Nat)), ("maxAdjustUp", toJson (16 : Nat)),
      ("maxAdjustDown", toJson (32 : Nat)), ("preBlossomSpacing", toJson (150 : Nat)),
      ("postBlossomSpacing", toJson (75 : Nat)), ("noRetargeting", .bool true),
      ("minDifficultyAfterParentHeight", toJson minDifficulty)]),
    ("subsidy", Json.mkObj [("maxMoney", toJson (2100000000000000 : Int)),
      ("maxSubsidy", toJson (1250000000 : Int)), ("slowStartInterval", toJson (0 : Nat)),
      ("preBlossomHalvingInterval", toJson (144 : Nat)), ("postBlossomHalvingInterval", toJson (288 : Nat)),
      ("coinbaseMaturity", toJson (100 : Nat)), ("coinbaseMustBeShielded", .bool false),
      ("founders", .arr #[]), ("fundingPeriodLength", toJson (6 : Nat)), ("fundingStreams", .arr #[])]),
    ("exceptions", Json.mkObj [("localFutureSeconds", toJson (0 : Nat)),
      ("mtpFutureFirstHeight", toJson mtp), ("mtpFutureSeconds", toJson (0 : Nat)),
      ("zip209Enabled", .bool false), ("sproutBalanceCheckpoint", cp)])]

/-- Use a separate typed edit for each DTO field. A syntactically valid
height need not be a semantically valid activation in this ordering. -/
private def optionalHeights : List (String × Nat × (Consensus → Option Nat → Consensus)) :=
  [("overwinter", 1, fun c h => { c with activations := { c.activations with overwinter := h } }),
    ("sapling", 2, fun c h => { c with activations := { c.activations with sapling := h } }),
    ("blossom", 3, fun c h => { c with activations := { c.activations with blossom := h } }),
    ("heartwood", 4, fun c h => { c with activations := { c.activations with heartwood := h } }),
    ("canopy", 5, fun c h => { c with activations := { c.activations with canopy := h } }),
    ("nu5", 6, fun c h => { c with activations := { c.activations with nu5 := h } }),
    ("nu6", 7, fun c h => { c with activations := { c.activations with nu6 := h } }),
    ("nu6_1", 8, fun c h => { c with activations := { c.activations with nu6_1 := h } }),
    ("nu6_2", 9, fun c h => { c with activations := { c.activations with nu6_2 := h } }),
    ("nu6_3", 10, fun c h => { c with activations := { c.activations with nu6_3 := h } }),
    ("nu7", 480, fun c h => { c with activations := { c.activations with nu7 := h } }),
    ("nu8", 500, fun c h => { c with activations := { c.activations with nu8 := h } }),
    ("orchardRestrictionStart", 8, fun c h => { c with orchardRestrictionStart := h }),
    ("nu8Stop", 501, fun c h => { c with nu8Stop := h })]

#eval show IO Unit from do
  let json := consensusJson none none none
  let expected ← IO.ofExcept (decodeConsensus json)
  for (key, normal, change) in optionalHeights do
    let outer := key == "nu8Stop" || key == "orchardRestrictionStart"
    let acts ← IO.ofExcept (json.getObjVal? "activations")
    for value in [none, some normal, some (2^32-1), some (2^32)] do
      let candidate := { profile with consensus := change profile.consensus value }
      let fits := value != some (2^32)
      unless decide (Deployment.WireRepresentable candidate.consensus) == fits do
        throw (IO.userError s!"{key}: model width")
      let edited := if outer then json.setObjVal! key (toJson value)
        else json.setObjVal! "activations" (acts.setObjVal! key (toJson value))
      let result := decodeConsensus edited
      unless result.toOption == (if fits then some (change expected value) else none) do
        throw (IO.userError s!"{key}: decoding changed presence or numeric value")
      let accepts := (Deployment.select candidate 500).isOk
      if (!fits && accepts) || (value == some normal && !accepts) ||
          (value.isNone && accepts != outer) then
        throw (IO.userError s!"{key}: selection disagrees with schedule")

-- Exercise the maintained aggregate decoder, not a second model of it.
#eval show IO Unit from do
  for value in [none, some 499, some 501, some (2^32-1), some (2^32)] do
    for useMtp in ([true, false] : List Bool) do
      let json := consensusJson (if (useMtp : Bool) then value else none)
        (if (useMtp : Bool) then none else value) none
      let decoded := decodeConsensus json
      let candidate := if (useMtp : Bool) then mtp value else minimumDifficulty value
      unless Deployment.enabled candidate 500 == (value != some (2^32)) do
        throw (IO.userError "threshold selector mismatch")
      unless decoded.isOk == (value != some (2^32)) do
        throw (IO.userError "threshold decoder mismatch")
      if let .ok co := decoded then
        unless (if (useMtp : Bool) then co.exceptions.mtpFutureFirstHeight
                else co.pow.minDifficultyAfterParentHeight) == value do
          throw (IO.userError "optional height was not preserved")
  for (height, value, valid) in
      [(2^32-1, -(2^63 : Int), true), (2^32-1, 2^63-1, true),
       (2^32, 0, false), (0, -(2^63 : Int)-1, false), (0, 2^63, false)] do
    let candidate := { profile with consensus := { profile.consensus with
      exceptions := { profile.consensus.exceptions with
        sproutBalanceCheckpoint := some ⟨height, 0, value⟩ } } }
    unless Deployment.enabled candidate 500 == valid do
      throw (IO.userError "checkpoint selector mismatch")
    unless (decodeConsensus (consensusJson none none (some (height, value)))).isOk == valid do
      throw (IO.userError "checkpoint decoder mismatch")

end Tests.NU8WireDomain
