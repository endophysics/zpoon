module

import Lean.Data.Json
import Zcash.Header.Historical.Exec
meta import Zcash.Header.Historical.Exec

namespace Tests.HistoricalDifficultyVectorDriver

open Lean
open Zcash.Header.Historical
open Zcash.Network.Historical
open Zcash.Validation.Historical

abbrev Decode := Except String
abbrev JObject := Std.TreeMap.Raw String Json compare

private def exactObject (fields : List String) (json : Json) : Decode JObject := do
  let object ← json.getObj?
  let known := object.foldl (init := true) (fun known key _ => known && fields.contains key)
  if !known || !fields.all (fun key => (object.get? key).isSome) then
    throw "unexpected or missing object field"
  pure object

private def field (object : JObject) (name : String) : Decode Json :=
  match object.get? name with
  | some value => pure value
  | none => throw s!"missing field {name}"

private def natural (object : JObject) (name : String) : Decode Nat := do
  (← field object name).getNat?

private def boolean (object : JObject) (name : String) : Decode Bool := do
  (← field object name).getBool?

private def text (object : JObject) (name : String) : Decode String := do
  (← field object name).getStr?

private def optionalNatural (object : JObject) (name : String) : Decode (Option Nat) := do
  let value ← field object name
  if value.isNull then pure none else some <$> value.getNat?

structure DifficultyConsensus where
  scope : String
  powLimitBits : Nat
  powLimit : Nat
  legacyAveragingWindow : Nat
  legacyTargetSpacing : Nat
  nu7AveragingWindow : Nat
  nu7TargetSpacing : Nat
  maxAdjustUp : Nat
  maxAdjustDown : Nat
  blossomActivation : Option Nat
  nu7Activation : Option Nat
  minimumEligibleParent : Option Nat
  fixedDifficulty : Bool

private def decodeConsensus (json : Json) : Decode DifficultyConsensus := do
  let object ← exactObject ["scope", "powLimitBits", "powLimit", "legacyAveragingWindow",
    "legacyTargetSpacing", "nu7AveragingWindow", "nu7TargetSpacing", "maxAdjustUp",
    "maxAdjustDown", "blossomActivation", "nu7Activation", "minimumEligibleParent",
    "fixedDifficulty"] json
  let context := {
    scope := ← text object "scope"
    powLimitBits := ← natural object "powLimitBits"
    powLimit := ← natural object "powLimit"
    legacyAveragingWindow := ← natural object "legacyAveragingWindow"
    legacyTargetSpacing := ← natural object "legacyTargetSpacing"
    nu7AveragingWindow := ← natural object "nu7AveragingWindow"
    nu7TargetSpacing := ← natural object "nu7TargetSpacing"
    maxAdjustUp := ← natural object "maxAdjustUp"
    maxAdjustDown := ← natural object "maxAdjustDown"
    blossomActivation := ← optionalNatural object "blossomActivation"
    nu7Activation := ← optionalNatural object "nu7Activation"
    minimumEligibleParent := ← optionalNatural object "minimumEligibleParent"
    fixedDifficulty := ← boolean object "fixedDifficulty" }
  let compact ← match Zcash.Header.Compact.decodeCompact context.powLimitBits with
  | some target => pure target
  | none => throw "powLimitBits is not a compact target"
  if compact != context.powLimit then throw "powLimit does not expand powLimitBits"
  pure context

private def validateContext (context : DifficultyConsensus) : Decode Unit := do
  let shared := context.legacyAveragingWindow == 17 && context.legacyTargetSpacing == 75 &&
    context.nu7AveragingWindow == 102 && context.nu7TargetSpacing == 25 &&
    context.maxAdjustUp == 16 && context.maxAdjustDown == 32
  let valid := match context.scope with
    | "public-mainnet" => shared && context.powLimitBits == 0x1f07ffff &&
        context.blossomActivation == some 653600 && context.nu7Activation == some 3543405 &&
        context.minimumEligibleParent.isNone && !context.fixedDifficulty
    | "public-testnet" => shared && context.powLimitBits == 0x2007ffff &&
        context.blossomActivation == some 584000 && context.nu7Activation == some 4465026 &&
        context.minimumEligibleParent == some 299187 && !context.fixedDifficulty
    | "public-regtest" => shared && context.powLimitBits == 0x200f0f0f &&
        context.blossomActivation.isNone && context.nu7Activation.isNone &&
        context.minimumEligibleParent.isNone && context.fixedDifficulty
    | "configured-testnet" => shared && context.powLimitBits == 0x03040000 &&
        context.blossomActivation == some 1 && (context.nu7Activation == some 1000 ||
          context.nu7Activation == some 102 || context.nu7Activation == some 299188) &&
        context.minimumEligibleParent == some 299187 && !context.fixedDifficulty
    | _ => false
  if !valid then throw s!"unsupported difficulty consensus context: {context.scope}"

private def consensusFor (context : DifficultyConsensus) : Consensus := {
  genesis := ⟨0, 0, "", 0, ByteArray.empty, 0, ByteArray.empty⟩
  activations := {
    overwinter := none
    sapling := none
    blossom := context.blossomActivation
    heartwood := none
    canopy := none
    nu5 := none
    nu6 := none
    nu6_1 := none
    nu6_2 := none
    nu6_3 := none
    nu7 := context.nu7Activation }
  pow := {
    equihashN := 200
    equihashK := 9
    powLimit := context.powLimit
    averagingWindow := context.legacyAveragingWindow
    maxAdjustUp := context.maxAdjustUp
    maxAdjustDown := context.maxAdjustDown
    preBlossomSpacing := 150
    postBlossomSpacing := context.legacyTargetSpacing
    noRetargeting := context.fixedDifficulty
    minDifficultyAfterParentHeight := context.minimumEligibleParent }
  subsidy := {
    maxMoney := 0
    maxSubsidy := 0
    slowStartInterval := 0
    preBlossomHalvingInterval := 0
    postBlossomHalvingInterval := 0
    coinbaseMaturity := 0
    coinbaseMustBeShielded := false
    founders := #[]
    fundingPeriodLength := 0
    fundingStreams := #[]
    lockboxDisbursements := #[] }
  exceptions := ⟨0, none, 0, false, none⟩
  nu7 := context.nu7Activation.map fun activation => ⟨0, activation⟩ }

structure Vector where
  id : String
  consensus : DifficultyConsensus
  parentHeight : Nat
  candidateTime : Nat
  ancestors : Array HeaderRecord
  expectedSourceBits : Nat
  expectedNativeBits : Nat
  nativeAgreement : Bool

private def decodeAncestor (json : Json) : Decode HeaderRecord := do
  let object ← exactObject ["time", "bits"] json
  pure { hash := 0, time := ← natural object "time", nBits := ← natural object "bits", work := 0 }

private def decodeVector (json : Json) : Decode Vector := do
  let object ← exactObject ["id", "consensus", "parentHeight", "candidateTime", "ancestors",
    "expectedSourceBits", "expectedNativeBits", "nativeAgreement", "sourceDetails"] json
  let ancestors ← (← field object "ancestors").getArr?
  pure {
    id := ← text object "id"
    consensus := ← decodeConsensus (← field object "consensus")
    parentHeight := ← natural object "parentHeight"
    candidateTime := ← natural object "candidateTime"
    ancestors := ← ancestors.mapM decodeAncestor
    expectedSourceBits := ← natural object "expectedSourceBits"
    expectedNativeBits := ← natural object "expectedNativeBits"
    nativeAgreement := ← boolean object "nativeAgreement" }

private def observe (vector : Vector) : Decode Json := do
  validateContext vector.consensus
  let observed := expectedBitsAt (consensusFor vector.consensus) vector.parentHeight vector.ancestors vector.candidateTime
  if observed != some vector.expectedSourceBits then
    throw s!"{vector.id}: expectedBitsAt differs from the independent source prediction"
  pure <| Json.mkObj [("id", toJson vector.id), ("expectedBits", toJson observed)]

private def report (document : String) : Decode Json := do
  let input ← Json.parse document
  let object ← exactObject ["schemaVersion", "vectors"] input
  if (← natural object "schemaVersion") != 1 then throw "unsupported vector schema version"
  let vectors ← (← field object "vectors").getArr?
  let decoded ← vectors.mapM decodeVector
  if decoded.isEmpty then throw "difficulty vector inventory is empty"
  let ids := decoded.toList.map Vector.id
  if ids.eraseDups.length != ids.length then throw "difficulty vector input has duplicate ids"
  let observations ← decoded.mapM observe
  pure <| Json.mkObj [("schemaVersion", toJson (1 : Nat)), ("observations", toJson observations)]

def run (args : List String) : IO UInt32 := do
  match args with
  | [input] =>
    match report (← IO.FS.readFile input) with
    | .ok result => IO.println result.compress; return 0
    | .error problem => IO.eprintln problem; return 1
  | _ => IO.eprintln "historical_difficulty_vector_driver VECTORS.json"; return 2

end Tests.HistoricalDifficultyVectorDriver

public def main (args : List String) : IO UInt32 := Tests.HistoricalDifficultyVectorDriver.run args
