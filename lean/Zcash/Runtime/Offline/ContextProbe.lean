module

import Lean.Data.Json
import Zcash.Header.Offline.Spec
import Zcash.Network.Offline
import Zcash.Upgrades.Offline
import Zcash.Accounting.Offline
import Zcash.Runtime.Offline.Configuration
meta import Zcash.Header.Offline.Spec
meta import Zcash.Network.Offline
meta import Zcash.Upgrades.Offline
meta import Zcash.Accounting.Offline
meta import Zcash.Runtime.Offline.Configuration

open Lean
open Zcash.Header.Offline

private def maxRequestBytes : Nat := 1_048_576
private def maxU32 : Nat := 4_294_967_295
private def maxU64 : Nat := 18_446_744_073_709_551_615

private partial def readBoundedRequest (handle : IO.FS.Handle) (bytes : ByteArray) :
    IO (Except String String) := do
  let remaining := maxRequestBytes + 1 - bytes.size
  let chunk ← handle.read (USize.ofNat (min 65_536 remaining))
  let next := bytes ++ chunk
  if maxRequestBytes < next.size then
    return .error "context-probe request exceeds operational file limit"
  if chunk.isEmpty then
    match String.fromUTF8? next with
    | none => pure (.error "context-probe request is not UTF-8")
    | some body => pure (.ok body)
  else
    readBoundedRequest handle next

private def boundedNat (value : Json) (key : String) (maximum : Nat) : Except String Nat := do
  let number ← value.getObjValAs? Nat key
  if maximum < number then throw s!"{key} exceeds its unsigned wire bound"
  pure number

private def hashBytes (value : Json) (key : String) : Except String (List Nat) := do
  let bytes ← value.getObjValAs? (List Nat) key
  if bytes.length != 32 || bytes.any (fun byte => 255 < byte) then
    throw s!"{key} is not a 32-byte hash"
  pure bytes

private def decodeParent (value : Json) : Except String ParentHeader := do
  pure {
    height := ← boundedNat value "height" maxU32
    time := ← boundedNat value "time" maxU32
    bits := ← boundedNat value "difficulty_bits" maxU32
    hash := ← hashBytes value "block_hash"
    previousHash := ← hashBytes value "previous_block_hash"
    nsmValueBalance := ← boundedNat value "nsm_value_balance_zat" maxU64
  }

private def zeroHash : List Nat := List.replicate 32 0
private def zeroSolution : List Nat :=
  List.replicate Zcash.Network.Offline.equihashSolutionBytes 0

/-- The configuration export is an independently executable observation of the
resolved Lean deployment policy. It reports selected-policy behavior as well as
the fixed routing values; it does not admit a candidate. -/
private def runtimeConfiguration : Zcash.Runtime.Offline.Configuration.Observed :=
  let activation := Zcash.Network.Offline.activationHeight .nu7
  {
    deployment := {
      profileId := Zcash.Network.Offline.profileId
      networkName := Zcash.Network.Offline.profileNetworkName
      networkMagic := Zcash.Network.Offline.profileMagic
      proofOfWorkEnabled := Zcash.Network.Offline.proofOfWorkEnabled
      allowUnshieldedCoinbaseSpends := Zcash.Network.Offline.allowUnshieldedCoinbaseSpends
      equihashN := Zcash.Network.Offline.equihashN
      equihashK := Zcash.Network.Offline.equihashK
      equihashSolutionBytes := Zcash.Network.Offline.equihashSolutionBytes
      powLimitBits := Zcash.Network.Offline.targetLimitBits
      predecessorActivationHeight := Zcash.Network.Offline.activationHeight .nu6_3
      nu7ActivationHeight := activation
      maximumHeight := Zcash.Network.Offline.maximumHeight
      slowStartInterval := Zcash.Network.Offline.slowStartInterval
      preBlossomHalvingInterval := Zcash.Accounting.Offline.preBlossomHalvingInterval
      postBlossomHalvingInterval := Zcash.Accounting.Offline.postBlossomHalvingInterval
      coinbaseMaturity := Zcash.Network.Offline.coinbaseMaturity
      initialNsmZat := Zcash.Accounting.Offline.nsmInitialBalance
      nsmReissuanceDeploymentHeight := Zcash.Accounting.Offline.nsmReissuanceHeight
    }
    effectiveUpgradeBeforeNu7 := (Zcash.Upgrades.Offline.activeUpgrade (activation - 1)).code.toNat
    effectiveUpgradeAtNu7 := (Zcash.Upgrades.Offline.activeUpgrade activation).code.toNat
  }


/-- Arithmetic-only request evaluation for the contextual source comparisons. -/
private def evaluateArithmeticRequest (request : Json) (command : String) : Except String Json := do
  if command != "offline_context_arithmetic" then throw "unknown context-probe command"
  let name ← request.getObjValAs? String "case"
  let operation ← request.getObjValAs? String "operation"
  let headerValue ← request.getObjVal? "header"
  let contextValue ← request.getObjVal? "context"
  let height ← boundedNat contextValue "height" maxU32
  let receivedAt ← boundedNat contextValue "received_at" maxU64
  let parentsValue ← contextValue.getObjValAs? (List Json) "parents"
  if parentsValue.length > 113 then throw "context-probe parent vector exceeds the configured arithmetic span"
  let parents ← parentsValue.mapM decodeParent
  let parentNsm ← boundedNat contextValue "parent_nsm_value_balance_zat" maxU64
  let fees ← boundedNat contextValue "miner_fees_zat" maxU64
  let header : Header := {
    version := 4
    previousHash := zeroHash
    merkleRoot := zeroHash
    commitment := zeroHash
    time := ← boundedNat headerValue "time" maxU32
    bits := ← boundedNat headerValue "difficulty_bits" maxU32
    nonce := zeroHash
    solution := zeroSolution
  }
  let context : HeaderContext := {
    height
    receivedAt
    parents
    subsidy := {
      parentNsm
      minerFees := fees
      transparentOutputs := 0
      saplingValueBalance := 0
      orchardValueBalance := 0
      ironwoodValueBalance := 0
      deferredPoolChange := 0
      childNsm := 0
    }
  }
  let value ← match operation with
    | "expected_difficulty_bits" =>
      pure <| Json.mkObj [("difficulty_bits", toJson (expectedDifficultyBits header context))]
    | "minimum_difficulty" =>
      match parents with
      | [] => throw "minimum-difficulty probe requires the newest parent time"
      | newest :: _ => pure <| Json.mkObj [
          ("minimum_difficulty", toJson (isMinimumDifficultyBlock height header.time newest.time))]
    | "time_accepted" =>
      pure <| Json.mkObj [("time_accepted", toJson (decide (TimeAccepted header context)))]
    | "subsidy" => pure <| Json.mkObj [
        ("block_subsidy_zat", toJson (Zcash.Accounting.Offline.expectedBlockSubsidy height parentNsm)),
        ("nsm_after_zat", toJson (Zcash.Accounting.Offline.expectedNsmAfter height parentNsm fees)),
        ("nsm_fee_contribution_zat", toJson (Zcash.Accounting.Offline.nsmFeeContribution height fees))]
    | _ => throw "unknown context-probe operation"
  pure <| Json.mkObj [
    ("schema_version", toJson (1 : Nat)), ("case", toJson name),
    ("operation", toJson operation), ("outcome", toJson "ok"), ("value", value)]
/-- This executable observes protected arithmetic and policy functions only.
The fixed unused serialization fields do not assert a valid Equihash solution,
ParentContextComplete, or block admission. No result enters candidate acceptance. -/
private def evaluateRequest (body : String) : Except String Json := do
  if body.trimAscii.toString == Zcash.Runtime.Offline.Configuration.request then
    Zcash.Runtime.Offline.Configuration.response runtimeConfiguration
  else
    let request ← Json.parse body
    let command ← request.getObjValAs? String "command"
    if command != "offline_context_arithmetic" then
      throw "invalid configuration request or unknown context-probe command"
    let schema ← boundedNat request "schema_version" 1
    if schema != 1 then throw "unsupported arithmetic probe schema"
    evaluateArithmeticRequest request command

public def main (arguments : List String) : IO UInt32 := do
  let [path] := arguments | do
    IO.eprintln "usage: offline_context_probe REQUEST.json"
    return 2
  let handle ← IO.FS.Handle.mk path .read
  match ← readBoundedRequest handle ByteArray.empty with
  | .error reason =>
    IO.eprintln reason
    return 2
  | .ok body =>
    match evaluateRequest body with
    | .error reason =>
      IO.eprintln reason
      return 2
    | .ok response =>
      IO.println response.compress
      return 0
