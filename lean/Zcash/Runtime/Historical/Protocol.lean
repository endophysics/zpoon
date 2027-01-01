module
import all Lean.Data.Json.Basic

public import Lean.Data.Json
public import Zcash.Validation.Historical.Exec

public section

namespace Zcash.Runtime.Historical.Protocol

open Lean
open Zcash.Types
open Zcash.Network.Historical
open Zcash.Commitments.Historical
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical
open Zcash.Primitives.Historical

/-- Transport limits are operational limits, not consensus constants. -/
def workerSchemaVersion : Nat := 2
def maxFrameBytes : Nat := 268_435_456
private def maxU32 : Nat := 4_294_967_295
private def maxU64 : Nat := 18_446_744_073_709_551_615
private def minI32 : Int := -2_147_483_648
private def maxI32 : Int := 2_147_483_647
private def minI64 : Int := -9_223_372_036_854_775_808
private def maxI64 : Int := 9_223_372_036_854_775_807
private def snapshotPageEntries : Nat := 256

inductive DecodeFailure where
  | malformed (reason : String)
  deriving Inhabited

abbrev Decode := Except DecodeFailure
abbrev JObject := Std.TreeMap.Raw String Json compare

private def fail (reason : String) : Decode α := .error (.malformed reason)

private def exactObject (fields : List String) (json : Json) (optional : List String := []) : Decode JObject := do
  let object ← json.getObj?.mapError (fun _ => .malformed "object expected")
  let known := object.foldl (init := true) (fun known key _ => known && (fields.contains key || optional.contains key))
  if !known || !fields.all (fun key => (object.get? key).isSome) then fail "unexpected or missing object field"
  pure object

private def required (object : JObject) (name : String) : Decode Json :=
  match object.get? name with
  | some value => pure value
  | none => fail s!"missing field {name}"

private def optionalField (object : JObject) (name : String) (decode : Json → Decode α)
    (fallback : α) : Decode α :=
  match object.get? name with
  | some value => decode value
  | none => pure fallback

private def string (json : Json) : Decode String := json.getStr?.mapError (fun _ => .malformed "string expected")
private def boolean (json : Json) : Decode Bool := json.getBool?.mapError (fun _ => .malformed "boolean expected")
private def natural (json : Json) : Decode Nat := json.getNat?.mapError (fun _ => .malformed "unsigned integer expected")
private def integer (json : Json) : Decode Int := json.getInt?.mapError (fun _ => .malformed "integer expected")

private def u32 (json : Json) : Decode Nat := do
  let value ← natural json
  if value > maxU32 then fail "u32 out of range" else pure value

private def u64 (json : Json) : Decode Nat := do
  let value ← natural json
  if value > maxU64 then fail "u64 out of range" else pure value

private def i32 (json : Json) : Decode Int := do
  let value ← integer json
  if value < minI32 || value > maxI32 then fail "i32 out of range" else pure value

private def i64 (json : Json) : Decode Int := do
  let value ← integer json
  if value < minI64 || value > maxI64 then fail "i64 out of range" else pure value

/-- The integer primitives used by the consensus DTO decoder. -/
def decodeWireU32 (json : Json) : Decode Nat := u32 json
def decodeWireI64 (json : Json) : Decode Int := i64 json

theorem decodeWireU32_iff (json : Json) (n : Nat) :
    decodeWireU32 json = .ok n ↔ json.getNat? = .ok n ∧ n < 2^32 := by
  unfold decodeWireU32 u32 natural
  cases h : json.getNat? with
  | error e => simp [Except.mapError, bind, Except.bind]
  | ok x =>
    simp only [Except.mapError, bind, Except.bind]
    split <;> simp_all [fail, pure, Except.pure, maxU32] <;> omega

theorem decodeWireI64_iff (json : Json) (n : Int) :
    decodeWireI64 json = .ok n ↔ json.getInt? = .ok n ∧ -(2^63 : Int) ≤ n ∧ n < 2^63 := by
  unfold decodeWireI64 i64 integer
  cases h : json.getInt? with
  | error e => simp [Except.mapError, bind, Except.bind]
  | ok x =>
    simp only [Except.mapError, bind, Except.bind]
    split
    · rename_i bad
      simp only [Bool.or_eq_true, decide_eq_true_eq] at bad
      simp only [fail, reduceCtorEq, false_iff, Except.ok.injEq, not_and]
      intro eq lower upper
      subst x
      simp only [minI64, maxI64] at bad
      omega
    · rename_i good
      simp at good
      simp only [pure, Except.pure, Except.ok.injEq]
      subst_vars
      simp only [minI64, maxI64] at good
      omega

private theorem u32_bound {json : Json} {value : Nat} (h : u32 json = .ok value) :
    value < 2^32 :=
  ((decodeWireU32_iff ..).mp (by simpa [decodeWireU32] using h)).2

private theorem i64_bound {json : Json} {value : Int} (h : i64 json = .ok value) :
    -(2^63 : Int) ≤ value ∧ value < 2^63 :=
  ((decodeWireI64_iff ..).mp (by simpa [decodeWireI64] using h)).2

private def hexDigit? : Char → Option Nat
  | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3 | '4' => some 4
  | '5' => some 5 | '6' => some 6 | '7' => some 7 | '8' => some 8 | '9' => some 9
  | 'a' => some 10 | 'b' => some 11 | 'c' => some 12 | 'd' => some 13 | 'e' => some 14 | 'f' => some 15
  | _ => none

private def hexBytesGo : List Char → ByteArray → Decode ByteArray
  | [], out => .ok out
  | high :: low :: rest, out => match hexDigit? high, hexDigit? low with
    | some high, some low => hexBytesGo rest (out.push (UInt8.ofNat (high * 16 + low)))
    | _, _ => fail "hex must be lowercase"
  | _, _ => fail "hex has odd length"

private def hexBytes (json : Json) : Decode ByteArray := do
  let value ← string json
  hexBytesGo value.toList ByteArray.empty

private def hex64 (json : Json) : Decode String := do
  let value ← string json
  if value.length != 64 then fail "expected 64 lowercase hex digits"
  let bytes ← hexBytes json
  if bytes.size != 32 then fail "expected 32-byte hex" else pure value

private def hash32 (json : Json) : Decode Hash32 := do
  let value ← hex64 json
  match Hash32.ofDisplayHex value with
  | some hash => pure hash
  | none => fail "expected 32-byte display hash"

private def values (decode : Json → Decode α) (json : Json) : Decode (List α) := do
  let array ← json.getArr?.mapError (fun _ => .malformed "array expected")
  let reversed ← array.foldlM (init := []) fun reversed item => do
    pure ((← decode item) :: reversed)
  pure reversed.reverse

private def arrayValues (decode : Json → Decode α) (json : Json) : Decode (Array α) :=
  (values decode json).map List.toArray

private def nullable (decode : Json → Decode α) (json : Json) : Decode (Option α) :=
  match json with
  | .null => pure none
  | value => some <$> decode value

private theorem nullable_u32_bound {json : Json} {value : Option Nat}
    (decoded : nullable u32 json = .ok value) :
    value.all (· < 2^32) = true := by
  cases json <;> simp only [nullable, pure, Except.pure, Functor.map, Except.map] at decoded
  all_goals
    first
    | cases decoded; rfl
    | split at decoded <;> first
      | contradiction
      | rename_i n h
        cases decoded
        have bound := (decodeWireU32_iff ..).mp (by simpa [decodeWireU32] using h)
        simpa using bound.2

private def output (json : Json) : Decode Output := do
  let object ← exactObject ["value", "scriptPubKey"] json
  pure { value := ← i64 (← required object "value"), scriptPubKey := ← hexBytes (← required object "scriptPubKey") }

private def input (json : Json) : Decode TxInput := do
  let object ← exactObject ["prevHash", "index", "sequence", "scriptSig"] json
  pure {
    point := { hash := ← hash32 (← required object "prevHash"),
               index := UInt32.ofNat (← u32 (← required object "index")) }
    sequence := ← u32 (← required object "sequence")
    scriptSig := ← hexBytes (← required object "scriptSig")
  }

private def hashPair (json : Json) : Decode (Hash32 × Hash32) := do
  match ← values hash32 json with
  | [left, right] => pure (left, right)
  | _ => fail "hash pair must contain exactly two members"

private def joinSplit (json : Json) : Decode Zcash.Pools.Sprout.JoinSplit := do
  let object ← exactObject ["vpubOld", "vpubNew", "anchor", "nullifiers", "commitments"] json
  pure {
    vpubOld := ← i64 (← required object "vpubOld")
    vpubNew := ← i64 (← required object "vpubNew")
    anchor := ← hash32 (← required object "anchor")
    nullifiers := ← hashPair (← required object "nullifiers")
    commitments := ← hashPair (← required object "commitments")
  }

private def saplingSpend (json : Json) : Decode Zcash.Pools.Sapling.Spend := do
  let object ← exactObject ["anchor", "nullifier"] json
  pure { anchor := ← hash32 (← required object "anchor"), nullifier := ← hash32 (← required object "nullifier") }

private def shieldedAction (json : Json) : Decode Zcash.Pools.Orchard.Historical.Action := do
  let object ← exactObject ["nullifier", "commitment"] json
  pure { nullifier := ← hash32 (← required object "nullifier"),
         commitment := ← hash32 (← required object "commitment") }

private def actionBundle (json : Json) : Decode Zcash.Pools.Orchard.Historical.Bundle := do
  let object ← exactObject ["enableSpends", "enableOutputs", "enableCrossAddress",
    "valueBalance", "anchor", "actions", "proofLength"] json
  pure {
    enableSpends := ← boolean (← required object "enableSpends")
    enableOutputs := ← boolean (← required object "enableOutputs")
    enableCrossAddress := ← boolean (← required object "enableCrossAddress")
    valueBalance := ← i64 (← required object "valueBalance")
    anchor := ← hash32 (← required object "anchor")
    actions := ← values shieldedAction (← required object "actions")
    proofLength := ← u32 (← required object "proofLength")
  }

/-- Decode the historical worker's transaction projection, not transaction bytes. -/
def decodeTransactionProjection (json : Json) : Decode Transaction := do
  let object ← exactObject ["hash", "version", "overwintered", "versionGroupId", "expiryHeight", "rawSize", "lockTime", "inputs", "outputs", "joinSplits", "saplingBalance", "saplingSpends", "saplingCommitments"] json
    ["consensusBranchId", "authDigest", "orchard", "ironwood"]
  let version ← i32 (← required object "version")
  let overwintered ← boolean (← required object "overwintered")
  let ironwood ← optionalField object "ironwood" (nullable actionBundle) none
  if ironwood.isSome && !(overwintered && version == 6) then
    fail "only flagged V6 transactions can carry an Ironwood bundle"
  let outputs ← values output (← required object "outputs")
  if bound : outputs.length ≤ UInt32.size then
    pure {
      hash := ← hash32 (← required object "hash")
      version
      overwintered
      versionGroupId := ← u32 (← required object "versionGroupId")
      expiryHeight := ← u32 (← required object "expiryHeight")
      rawSize := ← natural (← required object "rawSize")
      lockTime := ← u32 (← required object "lockTime")
      inputs := ← values input (← required object "inputs")
      outputs
      outputsBounded := bound
      joinSplits := ← values joinSplit (← required object "joinSplits")
      saplingBalance := ← i64 (← required object "saplingBalance")
      saplingSpends := ← values saplingSpend (← required object "saplingSpends")
      saplingCommitments := ← values hash32 (← required object "saplingCommitments")
      consensusBranchId := ← optionalField object "consensusBranchId" (nullable u32) none
      authDigest := ← optionalField object "authDigest" (nullable hash32) none
      orchard := ← optionalField object "orchard" (nullable actionBundle) none
      ironwood
    }
  else fail "output indices exceed u32 domain"

private theorem projectedField {json : Json} {fields optional : List String} {object : JObject}
    {name : String} {field : Json} (opened : exactObject fields json optional = .ok object)
    (found : required object name = .ok field) : json.getObjVal? name = .ok field := by
  cases json <;> simp [exactObject, Json.getObj?, bind, Except.bind, Except.mapError,
    pure, Except.pure, throw] at opened
  case obj entries =>
    split at opened
    · simp [fail] at opened
    · simp only [Except.ok.injEq] at opened
      subst object
      cases lookup : entries.get? name <;>
        simp_all [required, Json.getObjVal?, pure, Except.pure, throw, fail]

/-- A successful DTO decode retains both original header fields. Neither
layout classification nor era admission changes the projected integer. -/
theorem decodeTransactionProjection_preserves_version_header {json : Json} {tx : Transaction}
    (decoded : decodeTransactionProjection json = .ok tx) :
    (json.getObjVal? "version" >>= Json.getInt?) = .ok tx.version ∧
      (json.getObjVal? "overwintered" >>= Json.getBool?) = .ok tx.overwintered := by
  simp only [decodeTransactionProjection, bind, Except.bind] at decoded
  split at decoded <;> try contradiction
  rename_i object opened
  split at decoded <;> try contradiction
  rename_i rawField rawFound
  split at decoded <;> try contradiction
  rename_i raw rawDecoded
  split at decoded <;> try contradiction
  rename_i flagField flagFound
  split at decoded <;> try contradiction
  rename_i flag flagDecoded
  repeat' (split at decoded <;> try contradiction)
  simp only [pure, Except.pure, Except.ok.injEq] at decoded
  subst tx
  rw [projectedField opened rawFound, projectedField opened flagFound]
  change rawField.getInt? = .ok raw ∧ flagField.getBool? = .ok flag
  constructor
  · cases evaluated : rawField.getInt? <;>
      simp only [i32, integer, bind, Except.bind, Except.mapError, evaluated] at rawDecoded
    · contradiction
    · split at rawDecoded
      · simp [fail] at rawDecoded
      · simpa [pure, Except.pure] using rawDecoded
  · simp only [boolean, Except.mapError] at flagDecoded
    split at flagDecoded <;> simp_all

/-- Decode the historical worker's complete block projection DTO. -/
def decodeBlockProjection (json : Json) : Decode Block := do
  let object ← exactObject ["rawSha256", "hash", "parentHash", "version", "time", "nBits", "merkleRoot", "commitment", "rawSize", "transactions"] json
  pure {
    rawSha256 := ← hash32 (← required object "rawSha256")
    hash := ← hash32 (← required object "hash")
    parentHash := ← hash32 (← required object "parentHash")
    version := ← i32 (← required object "version")
    time := ← u32 (← required object "time")
    nBits := ← u32 (← required object "nBits")
    merkleRoot := ← hash32 (← required object "merkleRoot")
    commitment := ← hash32 (← required object "commitment")
    rawSize := ← natural (← required object "rawSize")
    transactions := ← values decodeTransactionProjection (← required object "transactions")
  }

private def genesis (json : Json) : Decode Genesis := do
  let object ← exactObject ["blockHash", "rawSha256", "rawHex", "emptySproutRoot", "emptySproutFrontier", "emptySaplingRoot", "emptySaplingFrontier"] json
  let rawHex ← string (← required object "rawHex")
  let _ ← hexBytes (.str rawHex)
  pure {
    blockHash := ← hash32 (← required object "blockHash")
    rawSha256 := ← hash32 (← required object "rawSha256")
    rawHex
    emptySproutRoot := ← hash32 (← required object "emptySproutRoot")
    emptySproutFrontier := ← hexBytes (← required object "emptySproutFrontier")
    emptySaplingRoot := ← hash32 (← required object "emptySaplingRoot")
    emptySaplingFrontier := ← hexBytes (← required object "emptySaplingFrontier")
  }

private def activations (json : Json) : Decode Activations := do
  let object ← exactObject ["overwinter", "sapling", "blossom", "heartwood", "canopy", "nu5"] json ["nu6", "nu6_1", "nu6_2", "nu6_3", "nu7", "nu8"]
  pure {
    overwinter := ← nullable u32 (← required object "overwinter")
    sapling := ← nullable u32 (← required object "sapling")
    blossom := ← nullable u32 (← required object "blossom")
    heartwood := ← nullable u32 (← required object "heartwood")
    canopy := ← nullable u32 (← required object "canopy")
    nu5 := ← nullable u32 (← required object "nu5")
    nu6 := ← optionalField object "nu6" (nullable u32) none
    nu6_1 := ← optionalField object "nu6_1" (nullable u32) none
    nu6_2 := ← optionalField object "nu6_2" (nullable u32) none
    nu6_3 := ← optionalField object "nu6_3" (nullable u32) none
    nu7 := ← optionalField object "nu7" (nullable u32) none
    nu8 := ← optionalField object "nu8" (nullable u32) none
  }

private def pow (json : Json) : Decode Pow := do
  let object ← exactObject ["equihashN", "equihashK", "powLimit", "averagingWindow", "maxAdjustUp", "maxAdjustDown", "preBlossomSpacing", "postBlossomSpacing", "noRetargeting", "minDifficultyAfterParentHeight"] json
  let limit ← hash32 (← required object "powLimit")
  pure {
    equihashN := ← u32 (← required object "equihashN")
    equihashK := ← u32 (← required object "equihashK")
    powLimit := Hash32.value limit
    averagingWindow := ← u32 (← required object "averagingWindow")
    maxAdjustUp := ← u32 (← required object "maxAdjustUp")
    maxAdjustDown := ← u32 (← required object "maxAdjustDown")
    preBlossomSpacing := ← u32 (← required object "preBlossomSpacing")
    postBlossomSpacing := ← u32 (← required object "postBlossomSpacing")
    noRetargeting := ← boolean (← required object "noRetargeting")
    minDifficultyAfterParentHeight := ← nullable u32 (← required object "minDifficultyAfterParentHeight")
  }

private theorem pow_minimum_bound {json : Json} {value : Pow}
    (decoded : pow json = .ok value) :
    value.minDifficultyAfterParentHeight.all (· < 2^32) = true := by
  simp only [pow, bind, Except.bind] at decoded
  repeat' (split at decoded <;> try contradiction)
  simp only [pure, Except.pure, Except.ok.injEq] at decoded
  subst value
  apply nullable_u32_bound
  assumption

private def founder (json : Json) : Decode Founder := do
  let object ← exactObject ["address", "scriptPubKey"] json
  pure { address := ← string (← required object "address"), scriptPubKey := ← hexBytes (← required object "scriptPubKey") }

private def recipientKind (json : Json) : Decode RecipientKind := do
  match ← string json with
  | "transparent" => pure .transparent
  | "sapling" => pure .sapling
  | _ => fail "unknown funding recipient kind"

private def fundingRecipient (json : Json) : Decode FundingRecipient := do
  let object ← json.getObj?.mapError (fun _ => .malformed "object expected")
  match ← string (← required object "kind") with
  | "transparent" | "sapling" =>
      let direct ← exactObject ["kind", "encoded", "scriptPubKey"] json
      pure (.direct {
        kind := ← recipientKind (← required direct "kind")
        encoded := ← string (← required direct "encoded")
        scriptPubKey := ← hexBytes (← required direct "scriptPubKey")
      })
  | "deferred" =>
      let _ ← exactObject ["kind"] json
      pure .deferred
  | _ => fail "unknown funding recipient kind"

private def fundingStream (json : Json) : Decode FundingStream := do
  let object ← exactObject ["id", "startHeight", "endHeight", "numerator", "denominator", "recipients"] json
  pure {
    id := ← u32 (← required object "id")
    startHeight := ← u32 (← required object "startHeight")
    endHeight := ← u32 (← required object "endHeight")
    numerator := ← u32 (← required object "numerator")
    denominator := ← u32 (← required object "denominator")
    recipients := ← arrayValues fundingRecipient (← required object "recipients")
  }

private def lockboxDisbursement (json : Json) : Decode LockboxDisbursement := do
  let object ← exactObject ["address", "scriptPubKey", "value"] json
  pure {
    address := ← string (← required object "address")
    scriptPubKey := ← hexBytes (← required object "scriptPubKey")
    value := ← i64 (← required object "value")
  }

private def subsidy (json : Json) : Decode Subsidy := do
  let object ← exactObject ["maxMoney", "maxSubsidy", "slowStartInterval", "preBlossomHalvingInterval", "postBlossomHalvingInterval", "coinbaseMaturity", "coinbaseMustBeShielded", "founders", "fundingPeriodLength", "fundingStreams"] json ["lockboxDisbursements"]
  pure {
    maxMoney := ← i64 (← required object "maxMoney")
    maxSubsidy := ← i64 (← required object "maxSubsidy")
    slowStartInterval := ← u32 (← required object "slowStartInterval")
    preBlossomHalvingInterval := ← u32 (← required object "preBlossomHalvingInterval")
    postBlossomHalvingInterval := ← u32 (← required object "postBlossomHalvingInterval")
    coinbaseMaturity := ← u32 (← required object "coinbaseMaturity")
    coinbaseMustBeShielded := ← boolean (← required object "coinbaseMustBeShielded")
    founders := ← arrayValues founder (← required object "founders")
    fundingPeriodLength := ← u32 (← required object "fundingPeriodLength")
    fundingStreams := ← arrayValues fundingStream (← required object "fundingStreams")
    lockboxDisbursements := ← optionalField object "lockboxDisbursements" (arrayValues lockboxDisbursement) #[]
  }

private def balanceCheckpoint (json : Json) : Decode SproutBalanceCheckpoint := do
  let object ← exactObject ["height", "blockHash", "value"] json
  pure { height := ← u32 (← required object "height"), blockHash := ← hash32 (← required object "blockHash"), value := ← i64 (← required object "value") }

private theorem balanceCheckpoint_bound {json : Json} {value : SproutBalanceCheckpoint}
    (decoded : balanceCheckpoint json = .ok value) :
    value.height < 2^32 ∧ -(2^63 : Int) ≤ value.value ∧ value.value < 2^63 := by
  simp only [balanceCheckpoint, bind, Except.bind] at decoded
  repeat' (split at decoded <;> try contradiction)
  simp only [pure, Except.pure, Except.ok.injEq] at decoded
  subst value
  constructor
  · apply u32_bound; assumption
  · apply i64_bound; assumption

private theorem nullable_checkpoint_bound {json : Json} {value : Option SproutBalanceCheckpoint}
    (decoded : nullable balanceCheckpoint json = .ok value) :
    value.all (fun c => c.height < 2^32 && -(2^63 : Int) ≤ c.value && c.value < 2^63) = true := by
  cases json <;> simp only [nullable, pure, Except.pure, Functor.map, Except.map] at decoded
  all_goals
    first
    | cases decoded; rfl
    | split at decoded <;> first
      | contradiction
      | rename_i n h
        cases decoded
        have bound := balanceCheckpoint_bound h
        simpa [and_assoc] using bound

private def exceptions (json : Json) : Decode Exceptions := do
  let object ← exactObject ["localFutureSeconds", "mtpFutureFirstHeight", "mtpFutureSeconds", "zip209Enabled", "sproutBalanceCheckpoint"] json
  pure {
    localFutureSeconds := ← u32 (← required object "localFutureSeconds")
    mtpFutureFirstHeight := ← nullable u32 (← required object "mtpFutureFirstHeight")
    mtpFutureSeconds := ← u32 (← required object "mtpFutureSeconds")
    zip209Enabled := ← boolean (← required object "zip209Enabled")
    sproutBalanceCheckpoint := ← nullable balanceCheckpoint (← required object "sproutBalanceCheckpoint")
  }

/-- The exception threshold decoded by the historical profile import remains
within its u32 wire domain, including the absent case. -/
private theorem exceptions_mtp_bound {json : Json} {value : Exceptions}
    (decoded : exceptions json = .ok value) :
    value.mtpFutureFirstHeight.all (· < 2^32) = true ∧
    value.sproutBalanceCheckpoint.all (fun c =>
      c.height < 2^32 && -(2^63 : Int) ≤ c.value && c.value < 2^63) = true := by
  simp only [exceptions, bind, Except.bind] at decoded
  repeat' (split at decoded <;> try contradiction)
  simp only [pure, Except.pure, Except.ok.injEq] at decoded
  subst value
  constructor
  · apply nullable_u32_bound; assumption
  · apply nullable_checkpoint_bound; assumption

private def nu7Parameters (json : Json) : Decode Nu7Parameters := do
  let object ← exactObject ["initialNsmValueBalance", "nsmReissuanceHeight"] json
  pure {
    initialNsmValueBalance := ← i64 (← required object "initialNsmValueBalance")
    nsmReissuanceHeight := ← u32 (← required object "nsmReissuanceHeight")
  }

private def consensus (json : Json) : Decode Consensus := do
  let object ← exactObject ["genesis", "activations", "pow", "subsidy", "exceptions"] json ["orchardRestrictionStart", "nu7", "nu8Stop"]
  pure {
    genesis := ← genesis (← required object "genesis")
    activations := ← activations (← required object "activations")
    pow := ← pow (← required object "pow")
    subsidy := ← subsidy (← required object "subsidy")
    exceptions := ← exceptions (← required object "exceptions")
    orchardRestrictionStart := ← optionalField object "orchardRestrictionStart" (nullable u32) none
    nu7 := ← optionalField object "nu7" (nullable nu7Parameters) none
    nu8Stop := ← optionalField object "nu8Stop" (nullable u32) none
  }

/-- Strict standalone consensus decoder shared with compiled policy observers. -/
def decodeConsensus (json : Json) : Except String Consensus :=
  (consensus json).mapError fun
    | .malformed reason => reason

/-- The full consensus import preserves the u32 representation bounds for
both optional difficulty and median-time exception thresholds. -/
theorem decodeConsensus_optionalHeight_bounds {json : Json} {co : Consensus}
    (decoded : decodeConsensus json = .ok co) :
    co.pow.minDifficultyAfterParentHeight.all (· < 2^32) = true ∧
    co.exceptions.mtpFutureFirstHeight.all (· < 2^32) = true ∧
    co.exceptions.sproutBalanceCheckpoint.all (fun c =>
      c.height < 2^32 && -(2^63 : Int) ≤ c.value && c.value < 2^63) = true := by
  unfold decodeConsensus at decoded
  cases h : consensus json with
  | error e => simp [h, Except.mapError] at decoded
  | ok c =>
    simp [h, Except.mapError] at decoded
    subst co
    simp only [consensus, bind, Except.bind] at h
    repeat' (split at h <;> try contradiction)
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst c
    constructor
    · apply pow_minimum_bound; assumption
    · apply exceptions_mtp_bound; assumption

private def jobKind (json : Json) : Decode JobKind := do
  match ← natural json with
  | 0 => pure .header | 1 => pure .scripts | 2 => pure .joinSplitSignature | 3 => pure .phgr
  | 4 => pure .sproutAppend | 5 => pure .sproutGroth16 | 6 => pure .sapling | 7 => pure .saplingAppend
  | 8 => pure .sproutAnchorTrace | 9 => pure .historyAppend | 10 => pure .coinbaseRecovery
  | 11 => pure .orchardVerify | 12 => pure .orchardAppend | 13 => pure .historyAuthCommitment
  | 14 => pure .orchardCoinbaseRecovery
  | 15 => pure .ironwoodVerify | 16 => pure .ironwoodAppend | 17 => pure .ironwoodCoinbaseRecovery
  | 18 => pure .orchardSignatures | 19 => pure .ironwoodSignatures
  | _ => fail "unknown job kind"

private def anchorTree (json : Json) : Decode SproutAnchorTree := do
  let object ← exactObject ["root", "frontier"] json
  pure { root := ← hash32 (← required object "root"), frontier := ← hexBytes (← required object "frontier") }

private def historyPeak (json : Json) : Decode HistoryPeak := do
  let object ← exactObject ["index", "entry"] json
  pure { index := ← u64 (← required object "index"), entry := ← hexBytes (← required object "entry") }

private def history (json : Json) : Decode History := do
  let object ← exactObject ["branchId", "leafCount", "nodeCount", "root", "peaks"] json
  pure {
    branchId := ← u32 (← required object "branchId")
    leafCount := ← u64 (← required object "leafCount")
    nodeCount := ← u64 (← required object "nodeCount")
    root := ← hash32 (← required object "root")
    peaks := ← arrayValues historyPeak (← required object "peaks")
  }

private def job (json : Json) : Decode Job := do
  let object ← exactObject ["kind", "height", "parentHash", "blockHash", "rawSha256", "profileSha256", "txIndex", "joinSplitIndex", "previousOutputs", "sproutFrontier", "saplingFrontier", "sproutAnchorTrees", "history"] json
    ["orchardFrontier", "ironwoodFrontier"]
  pure {
    kind := ← jobKind (← required object "kind")
    height := ← u32 (← required object "height")
    parentHash := ← hash32 (← required object "parentHash")
    blockHash := ← hash32 (← required object "blockHash")
    rawSha256 := ← hash32 (← required object "rawSha256")
    profileSha256 := ← hex64 (← required object "profileSha256")
    txIndex := ← u32 (← required object "txIndex")
    joinSplitIndex := ← u32 (← required object "joinSplitIndex")
    previousOutputs := ← values output (← required object "previousOutputs")
    sproutFrontier := ← hexBytes (← required object "sproutFrontier")
    saplingFrontier := ← hexBytes (← required object "saplingFrontier")
    sproutAnchorTrees := ← values anchorTree (← required object "sproutAnchorTrees")
    history := ← nullable history (← required object "history")
    orchardFrontier := ← optionalField object "orchardFrontier" hexBytes ByteArray.empty
    ironwoodFrontier := ← optionalField object "ironwoodFrontier" hexBytes ByteArray.empty
  }

private def nativeCode (json : Json) : Decode NativeCode := do
  match ← string json with
  | "ok" => pure .ok | "equihash" => pure .equihash | "proof_of_work" => pure .proofOfWork
  | "merkle" => pure .merkle | "mutated" => pure .mutated | "script" => pure .script
  | "joinsplit_signature" => pure .joinSplitSignature | "phgr" => pure .phgr | "sprout_groth16" => pure .sproutGroth16
  | "sapling" => pure .sapling | "coinbase_recovery" => pure .coinbaseRecovery
  | "sprout_anchor" => pure .sproutAnchor | "history_root" => pure .historyRoot
  | "orchard" => pure .orchard | "orchard_proof_length" => pure .orchardProofLength
  | "ironwood" => pure .ironwood | "ironwood_proof_length" => pure .ironwoodProofLength
  | _ => fail "unknown finite native code"

private def optionalHash (json : Json) : Decode (Option Hash32) := do
  let value ← string json
  if value.isEmpty then pure none else some <$> hash32 (.str value)

private def optionalHex (json : Json) : Decode (Option ByteArray) := do
  let value ← string json
  if value.isEmpty then pure none else some <$> hexBytes (.str value)

private def anchorTrace (json : Json) : Decode AnchorTrace := do
  let object ← exactObject ["txIndex", "joinSplitIndex", "inputRoot", "inputFrontier", "outputRoot", "outputFrontier"] json
  pure {
    txIndex := ← u32 (← required object "txIndex")
    joinSplitIndex := ← u32 (← required object "joinSplitIndex")
    inputRoot := ← hash32 (← required object "inputRoot")
    inputFrontier := ← hexBytes (← required object "inputFrontier")
    outputRoot := ← hash32 (← required object "outputRoot")
    outputFrontier := ← hexBytes (← required object "outputFrontier")
  }

private def recoveredOutput (kind : JobKind) (json : Json) : Decode RecoveredOutput := do
  let object ← exactObject ["outputIndex", "recipient", "value", "plaintextVersion"] json
  pure {
    outputIndex := ← u32 (← required object "outputIndex")
    recipient := ← hexBytes (← required object "recipient")
    value := ← if kind == .coinbaseRecovery || kind == .ironwoodCoinbaseRecovery then
        Int.ofNat <$> u64 (← required object "value")
      else i64 (← required object "value")
    plaintextVersion := ← u32 (← required object "plaintextVersion")
  }

private def wireWord (json : Json) : Decode Hash32 := do
  let bytes ← hexBytes json
  let some word := Hash32.ofWireBytes bytes | fail "expected 32-byte wire word"
  return word

private def spendCall (json : Json) : Decode SaplingSpendCall := do
  let o ← exactObject ["cv", "rk", "nullifier", "proof", "signature", "inputs"] json
  return ⟨← wireWord (← required o "cv"), ← wireWord (← required o "rk"),
    ← wireWord (← required o "nullifier"), ← hexBytes (← required o "proof"),
    ← hexBytes (← required o "signature"), ← values (fun v => Hash32.value <$> wireWord v) (← required o "inputs")⟩

private def outputCall (json : Json) : Decode SaplingOutputCall := do
  let o ← exactObject ["cv", "cmu", "ephemeralKey", "proof", "inputs"] json
  return ⟨← wireWord (← required o "cv"), ← wireWord (← required o "cmu"),
    ← wireWord (← required o "ephemeralKey"), ← hexBytes (← required o "proof"),
    ← values (fun v => Hash32.value <$> wireWord v) (← required o "inputs")⟩

private def saplingBatch (json : Json) : Decode SaplingBatch := do
  let o ← exactObject ["source", "format", "balance", "anchor", "sighash", "bindingKey", "bindingSignature",
    "spends", "outputs", "spendKeySha256", "outputKeySha256", "queued", "validated"] json
  unless (← string (← required o "source")) == "sapling-batch-validator" do fail "foreign Sapling observation"
  return ⟨← u32 (← required o "format"), ← i64 (← required o "balance"),
    ← nullable wireWord (← required o "anchor"), ← hexBytes (← required o "sighash"),
    ← wireWord (← required o "bindingKey"), ← hexBytes (← required o "bindingSignature"),
    ← values spendCall (← required o "spends"), ← values outputCall (← required o "outputs"),
    ← hex64 (← required o "spendKeySha256"), ← hex64 (← required o "outputKeySha256"),
    ← boolean (← required o "queued"), ← boolean (← required o "validated")⟩

private def spendV4Call (json : Json) : Decode SaplingV4SpendCall := do
  let o ← exactObject ["cv", "rk", "nullifier", "anchor", "proof", "signature", "inputs"] json
  return ⟨← wireWord (← required o "cv"), ← wireWord (← required o "rk"),
    ← wireWord (← required o "nullifier"), ← wireWord (← required o "anchor"),
    ← hexBytes (← required o "proof"), ← hexBytes (← required o "signature"),
    ← values (fun v => Hash32.value <$> wireWord v) (← required o "inputs")⟩

private def saplingV4Batch (json : Json) : Decode SaplingV4Batch := do
  let o ← exactObject ["source", "format", "branchId", "balance", "sighash", "bindingKey",
    "bindingSignature", "spends", "outputs", "spendKeySha256", "outputKeySha256", "queued", "validated"] json
  unless (← string (← required o "source")) == "sapling-v4-batch-validator-v1" do
    fail "foreign V4 Sapling observation"
  return ⟨← u32 (← required o "format"), ← u32 (← required o "branchId"),
    ← i64 (← required o "balance"), ← hexBytes (← required o "sighash"),
    ← wireWord (← required o "bindingKey"), ← hexBytes (← required o "bindingSignature"),
    ← values spendV4Call (← required o "spends"), ← values outputCall (← required o "outputs"),
    ← hex64 (← required o "spendKeySha256"), ← hex64 (← required o "outputKeySha256"),
    ← boolean (← required o "queued"), ← boolean (← required o "validated")⟩

private def sproutProofCall (json : Json) : Decode SproutProofCall := do
  let o ← exactObject ["source", "format", "branchId", "revision", "keySha256", "proof", "hSig",
    "hSigPersonalization", "hSigMessage", "publicBytes", "inputs"] json
  unless (← string (← required o "source")) == "sprout-proof-v1" do fail "foreign Sprout proof observation"
  return ⟨← u32 (← required o "format"), ← u32 (← required o "branchId"), ← string (← required o "revision"),
    ← hex64 (← required o "keySha256"), ← hexBytes (← required o "proof"),
    ← hexBytes (← required o "hSig"), ← hexBytes (← required o "hSigPersonalization"),
    ← hexBytes (← required o "hSigMessage"), ← hexBytes (← required o "publicBytes"),
    ← values (fun v => Hash32.value <$> wireWord v) (← required o "inputs")⟩

private def sproutSignatureCall (json : Json) : Decode SproutSignatureCall := do
  let o ← exactObject ["source", "format", "branchId", "revision", "publicKey", "signature", "sighash"] json
  unless (← string (← required o "source")) == "sprout-signature-v1" do
    fail "foreign Sprout signature observation"
  return ⟨← u32 (← required o "format"), ← u32 (← required o "branchId"), ← string (← required o "revision"),
    ← hexBytes (← required o "publicKey"), ← hexBytes (← required o "signature"),
    ← hexBytes (← required o "sighash")⟩

private def primitiveCall (make : String → ByteArray → ByteArray → α) (json : Json) : Decode α := do
  let o ← exactObject ["role", "input", "output"] json
  return make (← string (← required o "role")) (← hexBytes (← required o "input"))
    (← hexBytes (← required o "output"))

private def saplingTrace (json : Json) : Decode Zcash.Pools.Sapling.Recovery.Trace := do
  let o ← exactObject ["rawSha256", "branchId", "format", "outputIndex", "start", "output", "calls", "sdkPlaintext"] json
  return ⟨← hash32 (← required o "rawSha256"), ← u32 (← required o "branchId"),
    ← u32 (← required o "format"), ← u32 (← required o "outputIndex"),
    ← u32 (← required o "start"), ← hexBytes (← required o "output"),
    ← values (primitiveCall Zcash.Pools.Sapling.Recovery.Call.mk) (← required o "calls"),
    ← hexBytes (← required o "sdkPlaintext")⟩

private def ironwoodTrace (json : Json) : Decode Zcash.Pools.Orchard.Recovery.Trace := do
  let o ← exactObject ["rawSha256", "branchId", "actionIndex", "action", "calls", "sdkPlaintext"] json
  return ⟨← hash32 (← required o "rawSha256"), ← u32 (← required o "branchId"),
    ← u32 (← required o "actionIndex"), ← hexBytes (← required o "action"),
    ← values (primitiveCall Zcash.Pools.Orchard.Recovery.Call.mk) (← required o "calls"),
    ← hexBytes (← required o "sdkPlaintext")⟩

private def receipt (json : Json) (compareJoinSplitSignature : Bool := false) : Decode Receipt := do
  let object ← exactObject ["job", "ok", "code", "sigops", "merkleRoot", "mutated", "sproutRoot", "sproutFrontier", "saplingRoot", "saplingFrontier", "anchorTrace", "history", "recoveredOutputs", "proofs", "spendSignatures", "bindingSignatures"] json
    ["orchardRoot", "orchardFrontier", "blockCommitment", "ironwoodRoot", "ironwoodFrontier", "actionAuthorization",
     "saplingAuthorization", "saplingFailure", "ironwoodRecovery", "saplingRecovery",
     "saplingV4Authorization", "sproutProof", "sproutSignature"]
  let requested ← job (← required object "job")
  let valid ← boolean (← required object "ok")
  let batch ← optionalField object "saplingAuthorization" (fun value => some <$> saplingBatch value) none
  let v4Batch ← optionalField object "saplingV4Authorization" (fun value => some <$> saplingV4Batch value) none
  let sproutProof ← optionalField object "sproutProof" (fun value => some <$> sproutProofCall value) none
  let sproutSignature ← optionalField object "sproutSignature" (fun value => some <$> sproutSignatureCall value) none
  if (object.get? "saplingRecovery").isSome && (!valid || requested.kind != .coinbaseRecovery || requested.txIndex != 0) then
    fail "foreign Sapling recovery trace"
  if (object.get? "ironwoodRecovery").isSome && (!valid || requested.kind != .ironwoodCoinbaseRecovery) then
    fail "foreign Ironwood recovery trace"
  if batch.isSome && (!valid || requested.kind != .sapling) then fail "unexpected Sapling success"
  if v4Batch.isSome && (!valid || requested.kind != .sapling || batch.isSome) then
    fail "unexpected V4 Sapling success"
  if sproutProof.isSome && (!valid || (requested.kind != .phgr && requested.kind != .sproutGroth16)) then
    fail "unexpected Sprout proof success"
  let code ← nativeCode (← required object "code")
  if sproutSignature.isSome && (requested.kind != .joinSplitSignature ||
      (!valid && !(compareJoinSplitSignature && code == .joinSplitSignature))) then
    fail "unexpected Sprout signature success"
  if let some stage := object.get? "saplingFailure" then
    unless !valid && requested.kind == .sapling && ["queue", "batch"].contains (← string stage) do
      fail "unexpected Sapling failure"
  -- The verifier-input observation is public, raw runtime evidence; it never
  -- supplies validity or changes any installed field. Only verification jobs
  -- can carry it. Qualification checks the full observation against originals.
  if let some observation := object.get? "actionAuthorization" then
    let fields ← exactObject ["source", "pool", "format", "revision", "flags", "balance", "anchor", "sighash",
      "proof", "bindingKey", "bindingSignature", "actions"] observation
    let pool ← string (← required fields "pool")
    let observed := (requested.kind == .orchardVerify && pool == "orchard") ||
      (requested.kind == .ironwoodVerify && pool == "ironwood")
    unless observed && (← string (← required fields "source")) == "zebra-halo2-item-input" do
      fail "foreign Action authorization observation"
  pure {
    job := requested
    ok := valid
    saplingAuthorization := batch
    saplingV4Authorization := v4Batch
    sproutProof := sproutProof
    sproutSignature := sproutSignature
    code
    sigops := ← u32 (← required object "sigops")
    merkleRoot := ← optionalHash (← required object "merkleRoot")
    mutated := ← boolean (← required object "mutated")
    sproutRoot := ← optionalHash (← required object "sproutRoot")
    sproutFrontier := ← optionalHex (← required object "sproutFrontier")
    saplingRoot := ← optionalHash (← required object "saplingRoot")
    saplingFrontier := ← optionalHex (← required object "saplingFrontier")
    anchorTrace := ← values anchorTrace (← required object "anchorTrace")
    history := ← nullable history (← required object "history")
    recoveredOutputs := ← values (recoveredOutput requested.kind) (← required object "recoveredOutputs")
    ironwoodRecovery := ← optionalField object "ironwoodRecovery" (values ironwoodTrace) []
    saplingRecovery := ← optionalField object "saplingRecovery" (values saplingTrace) []
    proofs := ← u32 (← required object "proofs")
    spendSignatures := ← u32 (← required object "spendSignatures")
    bindingSignatures := ← u32 (← required object "bindingSignatures")
    orchardRoot := ← optionalField object "orchardRoot" (fun value => some <$> hash32 value) none
    orchardFrontier := ← optionalField object "orchardFrontier" (fun value => some <$> hexBytes value) none
    blockCommitment := ← optionalField object "blockCommitment" (fun value => some <$> hash32 value) none
    ironwoodRoot := ← optionalField object "ironwoodRoot" (fun value => some <$> hash32 value) none
    ironwoodFrontier := ← optionalField object "ironwoodFrontier" (fun value => some <$> hexBytes value) none
  }

private inductive Request where
  | initialize (profile : Profile) (block : Block) (receipt : Receipt)
  | prepare (block : Block) (receivedAt : Nat)
  | unsupportedNu8
  | finalize (receipts : List Receipt)
  | snapshot
  | close

private def decodeRequest (worker : Worker) (json : Json) (compareJoinSplitSignature : Bool := false) : Decode Request := do
  let object ← json.getObj?.mapError (fun _ => .malformed "request must be an object")
  let command ← string (← required object "command")
  match command with
  | "initialize" =>
      let exact ← exactObject ["schemaVersion", "command", "profileId", "profileSha256", "consensus", "zebraCompatible", "block", "receipt"] json
      if (← u32 (← required exact "schemaVersion")) != workerSchemaVersion then fail "unsupported transport schema"
      let profileId ← string (← required exact "profileId")
      let profileSha256 ← hex64 (← required exact "profileSha256")
      let consensus ← consensus (← required exact "consensus")
      let zebraCompatible ← boolean (← required exact "zebraCompatible")
      let block ← decodeBlockProjection (← required exact "block")
      let receipt ← receipt (← required exact "receipt")
      pure (.initialize { profileId, profileSha256, consensus, zebraCompatible } block receipt)
  | "prepare" =>
      let exact ← exactObject ["schemaVersion", "command", "block", "receivedAt"] json
      if (← u32 (← required exact "schemaVersion")) != workerSchemaVersion then fail "unsupported transport schema"
      if let .ready state none := worker then
        if nu8CutoffAt state.profile.consensus (state.height + 1) then
          return .unsupportedNu8
      .prepare <$> decodeBlockProjection (← required exact "block") <*> u64 (← required exact "receivedAt")
  | "finalize" =>
      let exact ← exactObject ["schemaVersion", "command", "receipts"] json
      if (← u32 (← required exact "schemaVersion")) != workerSchemaVersion then fail "unsupported transport schema"
      .finalize <$> values (receipt · compareJoinSplitSignature) (← required exact "receipts")
  | "snapshot" =>
      let exact ← exactObject ["schemaVersion", "command"] json
      if (← u32 (← required exact "schemaVersion")) != workerSchemaVersion then fail "unsupported transport schema"
      pure .snapshot
  | "close" =>
      let exact ← exactObject ["schemaVersion", "command"] json
      if (← u32 (← required exact "schemaVersion")) != workerSchemaVersion then fail "unsupported transport schema"
      pure .close
  | _ => fail "unknown command"

private def decodeLine (worker : Worker) (line : String) (compareJoinSplitSignature : Bool := false) : Decode Request := do
  if line.utf8ByteSize > maxFrameBytes then fail "frame exceeds operational limit"
  let json ← Json.parse line |>.mapError (fun _ => .malformed "malformed JSON")
  decodeRequest worker json compareJoinSplitSignature

/-- A branch command can choose a physical frame budget independently of the
legacy line reader. Decode its already parsed argument exactly once. -/
def decodeFinalizeJson (frame : Json) (compareJoinSplitSignature : Bool := false) : Decode (List Receipt) := do
  match ← decodeRequest .cold frame compareJoinSplitSignature with
  | .finalize receipts => pure receipts
  | _ => fail "expected finalize request"

/-- Decode a retained finalize frame with the same association and shape
inputs used by the historical worker. This does not certify its receipts. -/
def decodeFinalizeFrame (line : String) : Decode (List Receipt) := do
  match ← decodeLine .cold line with
  | .finalize receipts => pure receipts
  | _ => fail "expected finalize request"

/-- Only the selected comparison actor can read a signature operation echo
on a native negative. The caller must bind that exact echo before using it. -/
def decodeSignatureComparisonFrame (line : String) : Decode (List Receipt) := do
  match ← decodeLine .cold line true with
  | .finalize receipts => pure receipts
  | _ => fail "expected finalize request"

private def nibbleChar : Nat → Char
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

def hexOfBytes (bytes : ByteArray) : String :=
  let rec collect : List UInt8 → List Char → List Char
    | [], reverseChars => reverseChars.reverse
    | byte :: rest, reverseChars =>
      collect rest (nibbleChar (byte.toNat % 16) :: nibbleChar (byte.toNat / 16) :: reverseChars)
  String.ofList (collect bytes.toList [])

private def hashText (hash : Hash32) : String := Hash32.displayHex hash
private def optionalHashJson (value : Option Hash32) : Json := match value with | none => "" | some hash => hashText hash
private def optionalHexJson (value : Option ByteArray) : Json := match value with | none => "" | some bytes => hexOfBytes bytes

private def outputJson (value : Output) : Json := Json.mkObj [("value", value.value), ("scriptPubKey", hexOfBytes value.scriptPubKey)]
private def inputJson (value : TxInput) : Json := Json.mkObj [("prevHash", hashText value.point.hash), ("index", value.point.index.toNat), ("sequence", value.sequence), ("scriptSig", hexOfBytes value.scriptSig)]
private def hashPairJson (value : Hash32 × Hash32) : Json := .arr #[hashText value.1, hashText value.2]
private def joinSplitJson (value : Zcash.Pools.Sprout.JoinSplit) : Json := Json.mkObj [("vpubOld", value.vpubOld), ("vpubNew", value.vpubNew), ("anchor", hashText value.anchor), ("nullifiers", hashPairJson value.nullifiers), ("commitments", hashPairJson value.commitments)]
private def saplingSpendJson (value : Zcash.Pools.Sapling.Spend) : Json := Json.mkObj [("anchor", hashText value.anchor), ("nullifier", hashText value.nullifier)]

private def actionBundleJson (value : Zcash.Pools.Orchard.Historical.Bundle) : Json := Json.mkObj [
  ("enableSpends", value.enableSpends), ("enableOutputs", value.enableOutputs),
  ("enableCrossAddress", value.enableCrossAddress),
  ("valueBalance", value.valueBalance), ("anchor", hashText value.anchor),
  ("actions", .arr (value.actions.toArray.map fun action => Json.mkObj [
    ("nullifier", hashText action.nullifier), ("commitment", hashText action.commitment)])),
  ("proofLength", value.proofLength)]

private def optionalJsonField (key : String) (encode : α → Json) : Option α → List (String × Json)
  | none => []
  | some value => [(key, encode value)]

private def transactionJson (value : Transaction) : Json := Json.mkObj (([
  ("hash", hashText value.hash), ("version", value.version), ("overwintered", value.overwintered), ("versionGroupId", value.versionGroupId),
  ("expiryHeight", value.expiryHeight), ("rawSize", value.rawSize), ("lockTime", value.lockTime),
  ("inputs", .arr (value.inputs.toArray.map inputJson)), ("outputs", .arr (value.outputs.toArray.map outputJson)),
  ("joinSplits", .arr (value.joinSplits.toArray.map joinSplitJson)), ("saplingBalance", value.saplingBalance),
  ("saplingSpends", .arr (value.saplingSpends.toArray.map saplingSpendJson)), ("saplingCommitments", .arr (value.saplingCommitments.toArray.map fun hash => Json.str (hashText hash)))] : List (String × Json)) ++
  optionalJsonField "consensusBranchId" toJson value.consensusBranchId ++
  optionalJsonField "authDigest" (Json.str ∘ hashText) value.authDigest ++
  optionalJsonField "orchard" actionBundleJson value.orchard ++
  optionalJsonField "ironwood" actionBundleJson value.ironwood)

def encodeBlockProjection (value : Block) : Json := Json.mkObj [
  ("rawSha256", hashText value.rawSha256), ("hash", hashText value.hash), ("parentHash", hashText value.parentHash), ("version", value.version),
  ("time", value.time), ("nBits", value.nBits), ("merkleRoot", hashText value.merkleRoot), ("commitment", hashText value.commitment),
  ("rawSize", value.rawSize), ("transactions", .arr (value.transactions.toArray.map transactionJson))]

private def jobKindJson : JobKind → Nat
  | .header => 0 | .scripts => 1 | .joinSplitSignature => 2 | .phgr => 3 | .sproutAppend => 4 | .sproutGroth16 => 5
  | .sapling => 6 | .saplingAppend => 7 | .sproutAnchorTrace => 8 | .historyAppend => 9 | .coinbaseRecovery => 10
  | .orchardVerify => 11 | .orchardAppend => 12 | .historyAuthCommitment => 13 | .orchardCoinbaseRecovery => 14
  | .ironwoodVerify => 15 | .ironwoodAppend => 16 | .ironwoodCoinbaseRecovery => 17
  | .orchardSignatures => 18 | .ironwoodSignatures => 19

private def historyPeakJson (peak : HistoryPeak) : Json := Json.mkObj [("index", peak.index), ("entry", hexOfBytes peak.entry)]
private def historyJson (value : History) : Json := Json.mkObj [("branchId", value.branchId), ("leafCount", value.leafCount), ("nodeCount", value.nodeCount), ("root", hashText value.root), ("peaks", .arr (value.peaks.map historyPeakJson))]
private def historyMetaJson (value : History) : Json := Json.mkObj [("branchId", value.branchId), ("leafCount", value.leafCount), ("nodeCount", value.nodeCount), ("root", hashText value.root)]
private def historyOptionJson (value : Option History) : Json := match value with | none => .null | some history => historyJson history
private def historyMetaOptionJson (value : Option History) : Json := match value with | none => .null | some history => historyMetaJson history
private def anchorTreeJson (tree : SproutAnchorTree) : Json := Json.mkObj [("root", hashText tree.root), ("frontier", hexOfBytes tree.frontier)]

private def jobJson (value : Job) : Json := Json.mkObj (([
  ("kind", jobKindJson value.kind), ("height", value.height), ("parentHash", hashText value.parentHash), ("blockHash", hashText value.blockHash),
  ("rawSha256", hashText value.rawSha256), ("profileSha256", value.profileSha256), ("txIndex", value.txIndex), ("joinSplitIndex", value.joinSplitIndex),
  ("previousOutputs", .arr (value.previousOutputs.toArray.map outputJson)), ("sproutFrontier", hexOfBytes value.sproutFrontier),
  ("saplingFrontier", hexOfBytes value.saplingFrontier), ("sproutAnchorTrees", .arr (value.sproutAnchorTrees.toArray.map anchorTreeJson)),
  ("history", historyOptionJson value.history)] : List (String × Json)) ++
  (if value.orchardFrontier.isEmpty then [] else [("orchardFrontier", Json.str (hexOfBytes value.orchardFrontier))]) ++
  (if value.ironwoodFrontier.isEmpty then [] else [("ironwoodFrontier", Json.str (hexOfBytes value.ironwoodFrontier))]))

def encodeJobs (jobs : List Job) : Json := .arr (jobs.toArray.map jobJson)

private def nativeCodeJson : NativeCode → String
  | .ok => "ok" | .equihash => "equihash" | .proofOfWork => "proof_of_work" | .merkle => "merkle" | .mutated => "mutated"
  | .script => "script" | .joinSplitSignature => "joinsplit_signature" | .phgr => "phgr" | .sproutGroth16 => "sprout_groth16"
  | .sapling => "sapling" | .coinbaseRecovery => "coinbase_recovery"
  | .sproutAnchor => "sprout_anchor" | .historyRoot => "history_root"
  | .orchard => "orchard" | .orchardProofLength => "orchard_proof_length"
  | .ironwood => "ironwood" | .ironwoodProofLength => "ironwood_proof_length"

private def traceJson (trace : AnchorTrace) : Json := Json.mkObj [("txIndex", trace.txIndex), ("joinSplitIndex", trace.joinSplitIndex),
  ("inputRoot", hashText trace.inputRoot), ("inputFrontier", hexOfBytes trace.inputFrontier), ("outputRoot", hashText trace.outputRoot), ("outputFrontier", hexOfBytes trace.outputFrontier)]

def sproutCompletionJson (completed : Completion) : Json := Json.mkObj [
  ("root", hashText completed.sprout.root), ("frontier", hexOfBytes completed.sprout.frontier),
  ("leafCount", toJson completed.sprout.leafCount), ("trace", .arr (completed.trace.toArray.map traceJson))]

def recoveredJson (output : RecoveredOutput) : Json := Json.mkObj [("outputIndex", output.outputIndex), ("recipient", hexOfBytes output.recipient), ("value", output.value), ("plaintextVersion", output.plaintextVersion)]
private def receiptJson (value : Receipt) : Json := Json.mkObj ([
  ("job", jobJson value.job), ("ok", value.ok), ("code", nativeCodeJson value.code), ("sigops", value.sigops),
  ("merkleRoot", optionalHashJson value.merkleRoot), ("mutated", value.mutated), ("sproutRoot", optionalHashJson value.sproutRoot),
  ("sproutFrontier", optionalHexJson value.sproutFrontier), ("saplingRoot", optionalHashJson value.saplingRoot),
  ("saplingFrontier", optionalHexJson value.saplingFrontier), ("anchorTrace", .arr (value.anchorTrace.toArray.map traceJson)),
  ("history", historyOptionJson value.history), ("recoveredOutputs", .arr (value.recoveredOutputs.toArray.map recoveredJson)),
  ("proofs", value.proofs), ("spendSignatures", value.spendSignatures), ("bindingSignatures", value.bindingSignatures)] ++
  optionalJsonField "orchardRoot" (Json.str ∘ hashText) value.orchardRoot ++
  optionalJsonField "orchardFrontier" (Json.str ∘ hexOfBytes) value.orchardFrontier ++
  optionalJsonField "ironwoodRoot" (Json.str ∘ hashText) value.ironwoodRoot ++
  optionalJsonField "ironwoodFrontier" (Json.str ∘ hexOfBytes) value.ironwoodFrontier ++
  optionalJsonField "blockCommitment" (Json.str ∘ hashText) value.blockCommitment)

private def stageName : Stage → String
  | .initialize => "initialize" | .prepare => "prepare" | .finalize => "finalize"
private def rejectName : RejectReason → String
  | .profile => "profile" | .blockShape => "block_shape" | .parent => "parent" | .headerVersion => "header_version"
  | .headerTime => "header_time" | .difficulty => "difficulty" | .pow => "pow" | .coinbase => "coinbase" | .bip34 => "bip34"
  | .founders => "founders" | .funding => "funding" | .transactionShape => "transaction_shape" | .transactionVersion => "transaction_version"
  | .timing => "timing" | .amount => "amount" | .duplicateInput => "duplicate_input" | .missingUtxo => "missing_utxo"
  | .immatureCoinbase => "immature_coinbase" | .bip30 => "bip30" | .unknownAnchor => "unknown_anchor" | .duplicateNullifier => "duplicate_nullifier"
  | .shieldedBudget => "shielded_budget"
  | .conservation => "conservation" | .subsidy => "subsidy" | .sigops => "sigops" | .commitment => "commitment"
  | .orchardRestricted => "orchard_restricted" | .orchardProofLength => "orchard_proof_length"
  | .ironwoodProofLength => "ironwood_proof_length"
  | .history => "history" | .receipt => "receipt" | .nativeInvalid => "native_invalid"
private def unsupportedName : Unsupported → String
  | .nu7 => "nu7" | .nu8 => "nu8" | .invalidActivationPlan => "invalid_activation_plan"
  | .unresolvedCandidate => "unresolved_candidate"

private def responseJson (response : WorkerResponse) (historyStage : Option Json) : Json :=
  match response with
  | .initialized height blockHash => Json.mkObj [("schemaVersion", workerSchemaVersion), ("outcome", "initialized"), ("height", height), ("blockHash", hashText blockHash)]
  | .prepared jobs => Json.mkObj [("schemaVersion", workerSchemaVersion), ("outcome", "prepared"), ("jobs", encodeJobs jobs)]
  | .accepted height blockHash => Json.mkObj ([
      ("schemaVersion", toJson workerSchemaVersion), ("outcome", .str "accepted"),
      ("height", toJson height), ("blockHash", .str (hashText blockHash))] ++
      optionalJsonField "historyStage" id historyStage)
  | .rejected stage reason => Json.mkObj [("schemaVersion", workerSchemaVersion), ("outcome", "rejected"), ("stage", stageName stage), ("reasonCode", rejectName reason)]
  | .unsupported reason => Json.mkObj [("schemaVersion", workerSchemaVersion), ("outcome", "unsupported"), ("stage", "capability"), ("reasonCode", unsupportedName reason)]
  | .operational reason => Json.mkObj [("schemaVersion", workerSchemaVersion), ("outcome", "operational"), ("reason", reason)]
  | .snapshotBegin _ => Json.mkObj [("schemaVersion", workerSchemaVersion), ("outcome", "operational"), ("reason", "snapshot dispatch required")]
  | .closed => Json.mkObj [("schemaVersion", workerSchemaVersion), ("outcome", "closed")]

private def eraName (state : State) : String :=
  match eraAt state.profile.consensus state.height with
  | some .sprout => "sprout" | some .overwinter => "overwinter" | some .sapling => "sapling" | some .blossom => "blossom"
  | some .heartwood => "heartwood" | some .canopy => "canopy" | some .nu5 => "nu5" | some .nu6 => "nu6"
  | some .nu6_1 => "nu6_1" | some .nu6_2 => "nu6_2" | some .nu6_3 => "nu6_3"
  | some .nu7 => "nu7"
  | some .unsupportedNu7 | none => "unsupported"

private def snapshotMeta (state : State) : Json := Json.mkObj (([
  ("profileId", state.profile.profileId), ("profileSha256", state.profile.profileSha256), ("height", state.height), ("tip", hashText state.tip),
  ("era", eraName state), ("chainWork", toString state.chainWork), ("sproutRoot", hashText state.sprout.current.root),
  ("sproutFrontier", hexOfBytes state.sprout.current.frontier), ("sproutLeafCount", state.sprout.current.leafCount),
  ("sproutValueBalance", state.sprout.valueBalance), ("saplingRoot", hashText state.sapling.current.root),
  ("saplingFrontier", hexOfBytes state.sapling.current.frontier), ("saplingLeafCount", state.sapling.current.leafCount),
  ("saplingValueBalance", state.sapling.valueBalance), ("transparentValueBalance", state.transparentValueBalance),
  ("deferredValueBalance", state.deferredValueBalance), ("nsmValueBalance", state.logicalNsmValueBalance),
  ("history", historyMetaOptionJson state.history),
  ("inactiveComponents", .arr (if state.ironwood.active then #[]
    else if state.orchard.active then #["ironwood"] else #["orchard", "ironwood"]))] : List (String × Json)) ++
  (if state.orchard.active then [
    ("orchardRoot", Json.str (hashText state.orchard.current.root)),
    ("orchardFrontier", Json.str (hexOfBytes state.orchard.current.frontier)),
    ("orchardLeafCount", toJson state.orchard.current.leafCount),
    ("orchardValueBalance", toJson state.orchard.valueBalance)] else []) ++
  (if state.ironwood.active then [
    ("ironwoodRoot", Json.str (hashText state.ironwood.current.root)),
    ("ironwoodFrontier", Json.str (hexOfBytes state.ironwood.current.frontier)),
    ("ironwoodLeafCount", toJson state.ironwood.current.leafCount),
    ("ironwoodValueBalance", toJson state.ironwood.valueBalance)] else []))

private def snapshotPage (component : String) (ordinal : Nat) (entries : Array Json) : Json :=
  Json.mkObj [("schemaVersion", workerSchemaVersion), ("outcome", "snapshot_page"), ("component", component), ("ordinal", ordinal), ("entries", .arr entries)]

inductive SnapshotComponent where
  | headers | utxos | sproutAnchors | sproutNullifiers
  | saplingAnchors | saplingNullifiers | historyPeaks | «prefix»
  | orchardAnchors | orchardNullifiers
  | ironwoodAnchors | ironwoodNullifiers
  deriving Repr, DecidableEq

private def componentName : SnapshotComponent → String
  | .headers => "headers" | .utxos => "utxos" | .sproutAnchors => "sproutAnchors"
  | .sproutNullifiers => "sproutNullifiers" | .saplingAnchors => "saplingAnchors"
  | .saplingNullifiers => "saplingNullifiers" | .historyPeaks => "historyPeaks" | .prefix => "prefix"
  | .orchardAnchors => "orchardAnchors" | .orchardNullifiers => "orchardNullifiers"
  | .ironwoodAnchors => "ironwoodAnchors" | .ironwoodNullifiers => "ironwoodNullifiers"

private def componentCount (state : State) : SnapshotComponent → Nat
  | .headers => state.headers.size
  | .utxos => state.utxos.size
  | .sproutAnchors => state.sprout.anchors.size
  | .sproutNullifiers => state.sprout.nullifiers.size
  | .saplingAnchors => state.sapling.anchors.size
  | .saplingNullifiers => state.sapling.nullifiers.size
  | .historyPeaks => match state.history with | none => 0 | some history => history.peaks.size
  | .prefix => state.prefix.size
  | .orchardAnchors => if state.orchard.active then state.orchard.anchors.size else 0
  | .orchardNullifiers => if state.orchard.active then state.orchard.nullifiers.size else 0
  | .ironwoodAnchors => if state.ironwood.active then state.ironwood.anchors.size else 0
  | .ironwoodNullifiers => if state.ironwood.active then state.ironwood.nullifiers.size else 0

private def indexedPage (offset count : Nat) (entry : Nat → Option Json) : Array Json :=
  let rec collect (index remaining : Nat) (entries : Array Json) : Array Json :=
    match remaining with
    | 0 => entries
    | remaining + 1 =>
      match entry index with
      | none => entries
      | some json => collect (index + 1) remaining (entries.push json)
  collect offset (min snapshotPageEntries (count - offset)) #[]

private def hashEntryJson (entry : Hash32 × Hash32) : Json :=
  Json.mkObj [("key", hashText entry.1), ("value", hashText entry.2)]

/-- Read both modern pools from one immutable state, even while dormant.
This probe view does not change the historical worker snapshot protocol. -/
def modernSnapshot (state : State) : Json := Id.run do
  let poolJson := fun (pool : NotePoolState) => Json.mkObj [
    ("active", toJson pool.active), ("root", toJson (hashText pool.current.root)),
    ("frontier", toJson (hexOfBytes pool.current.frontier)), ("leafCount", toJson pool.current.leafCount),
    ("valueBalance", toJson pool.valueBalance)]
  let maps : List (SnapshotComponent × HashSet) := [
    (.orchardAnchors, state.orchard.anchors), (.orchardNullifiers, state.orchard.nullifiers),
    (.ironwoodAnchors, state.ironwood.anchors), (.ironwoodNullifiers, state.ironwood.nullifiers)]
  let mut pages := #[]
  for (component, table) in maps do
    for ordinal in [:(table.size + snapshotPageEntries - 1) / snapshotPageEntries] do
      let entries := indexedPage (ordinal * snapshotPageEntries) table.size fun index =>
        table.entryAtIdx? index |>.map hashEntryJson
      pages := pages.push (snapshotPage (componentName component) ordinal entries)
  return Json.mkObj [
    ("schemaVersion", toJson workerSchemaVersion), ("height", toJson state.height),
    ("tip", toJson (hashText state.tip)), ("profileSha256", toJson state.profile.profileSha256),
    ("pools", Json.mkObj [("orchard", poolJson state.orchard), ("ironwood", poolJson state.ironwood)]),
    ("counts", Json.mkObj (maps.map fun (component, table) => (componentName component, toJson table.size))),
    ("pages", .arr pages)]

private def componentEntries (state : State) (component : SnapshotComponent) (offset : Nat) : Array Json :=
  match component with
  | .headers =>
    state.headers.extract offset (min state.headers.size (offset + snapshotPageEntries)) |>.map fun header =>
      Json.mkObj [("hash", hashText header.hash), ("time", header.time), ("nBits", header.nBits)]
  | .utxos => indexedPage offset state.utxos.size fun index =>
    match state.utxos.entryAtIdx? index with
    | none => none
    | some (_, utxo) => some <| Json.mkObj [
      ("hash", hashText utxo.point.hash), ("index", utxo.point.index.toNat), ("value", utxo.output.value),
      ("scriptPubKey", hexOfBytes utxo.output.scriptPubKey), ("originHeight", utxo.originHeight),
      ("coinbase", utxo.coinbase), ("originVersion", utxo.originVersion)]
  | .sproutAnchors => indexedPage offset state.sprout.anchors.size fun index =>
    match state.sprout.anchors.entryAtIdx? index with
    | none => none
    | some (_, tree) => some <| Json.mkObj [("root", hashText tree.root), ("frontier", hexOfBytes tree.frontier),
      ("leafCount", tree.leafCount)]
  | .sproutNullifiers => indexedPage offset state.sprout.nullifiers.size fun index =>
    match state.sprout.nullifiers.entryAtIdx? index with
    | none => none
    | some (hash, _) => some (hashText hash)
  | .saplingAnchors => indexedPage offset state.sapling.anchors.size fun index =>
    match state.sapling.anchors.entryAtIdx? index with
    | none => none
    | some (hash, _) => some (hashText hash)
  | .saplingNullifiers => indexedPage offset state.sapling.nullifiers.size fun index =>
    match state.sapling.nullifiers.entryAtIdx? index with
    | none => none
    | some (hash, _) => some (hashText hash)
  | .historyPeaks => match state.history with
    | none => #[]
    | some history =>
      history.peaks.extract offset (min history.peaks.size (offset + snapshotPageEntries)) |>.map historyPeakJson
  | .prefix =>
    indexedPage offset state.prefix.size fun index =>
      state.prefix[index]? |>.map fun entry =>
        Json.mkObj [("height", entry.height), ("blockHash", hashText entry.blockHash), ("rawSha256", hashText entry.rawSha256)]
  | .orchardAnchors => indexedPage offset (componentCount state .orchardAnchors) fun index =>
    state.orchard.anchors.entryAtIdx? index |>.map hashEntryJson
  | .orchardNullifiers => indexedPage offset (componentCount state .orchardNullifiers) fun index =>
    state.orchard.nullifiers.entryAtIdx? index |>.map hashEntryJson
  | .ironwoodAnchors => indexedPage offset (componentCount state .ironwoodAnchors) fun index =>
    state.ironwood.anchors.entryAtIdx? index |>.map hashEntryJson
  | .ironwoodNullifiers => indexedPage offset (componentCount state .ironwoodNullifiers) fun index =>
    state.ironwood.nullifiers.entryAtIdx? index |>.map hashEntryJson

inductive SnapshotPhase where
  | starting
  | component (component : SnapshotComponent) (offset ordinal : Nat)
  | ending
  | done

private def fromIronwoodNullifiers (state : State) : SnapshotPhase :=
  if componentCount state .ironwoodNullifiers = 0 then .ending else .component .ironwoodNullifiers 0 0
private def fromIronwoodAnchors (state : State) : SnapshotPhase :=
  if componentCount state .ironwoodAnchors = 0 then fromIronwoodNullifiers state else .component .ironwoodAnchors 0 0
private def fromOrchardNullifiers (state : State) : SnapshotPhase :=
  if componentCount state .orchardNullifiers = 0 then fromIronwoodAnchors state else .component .orchardNullifiers 0 0
private def fromOrchardAnchors (state : State) : SnapshotPhase :=
  if componentCount state .orchardAnchors = 0 then fromOrchardNullifiers state else .component .orchardAnchors 0 0
private def fromPrefix (state : State) : SnapshotPhase :=
  if componentCount state .prefix = 0 then fromOrchardAnchors state else .component .prefix 0 0
private def fromHistoryPeaks (state : State) : SnapshotPhase :=
  if componentCount state .historyPeaks = 0 then fromPrefix state else .component .historyPeaks 0 0
private def fromSaplingNullifiers (state : State) : SnapshotPhase :=
  if componentCount state .saplingNullifiers = 0 then fromHistoryPeaks state else .component .saplingNullifiers 0 0
private def fromSaplingAnchors (state : State) : SnapshotPhase :=
  if componentCount state .saplingAnchors = 0 then fromSaplingNullifiers state else .component .saplingAnchors 0 0
private def fromSproutNullifiers (state : State) : SnapshotPhase :=
  if componentCount state .sproutNullifiers = 0 then fromSaplingAnchors state else .component .sproutNullifiers 0 0
private def fromSproutAnchors (state : State) : SnapshotPhase :=
  if componentCount state .sproutAnchors = 0 then fromSproutNullifiers state else .component .sproutAnchors 0 0
private def fromUtxos (state : State) : SnapshotPhase :=
  if componentCount state .utxos = 0 then fromSproutAnchors state else .component .utxos 0 0
private def fromHeaders (state : State) : SnapshotPhase :=
  if componentCount state .headers = 0 then fromUtxos state else .component .headers 0 0

private def afterComponent (state : State) : SnapshotComponent → SnapshotPhase
  | .headers => fromUtxos state
  | .utxos => fromSproutAnchors state
  | .sproutAnchors => fromSproutNullifiers state
  | .sproutNullifiers => fromSaplingAnchors state
  | .saplingAnchors => fromSaplingNullifiers state
  | .saplingNullifiers => fromHistoryPeaks state
  | .orchardAnchors => fromOrchardNullifiers state
  | .orchardNullifiers => fromIronwoodAnchors state
  | .ironwoodAnchors => fromIronwoodNullifiers state
  | .ironwoodNullifiers => .ending
  | .historyPeaks => fromPrefix state
  | .prefix => fromOrchardAnchors state

structure SnapshotCursor where
  state : State
  phase : SnapshotPhase

def snapshotCursor (state : State) : SnapshotCursor := { state, phase := .starting }

private def snapshotEnd (state : State) : Json := Json.mkObj [
  ("schemaVersion", workerSchemaVersion), ("outcome", "snapshot_end"), ("counts", Json.mkObj (([
    ("headers", componentCount state .headers), ("utxos", componentCount state .utxos),
    ("sproutAnchors", componentCount state .sproutAnchors), ("sproutNullifiers", componentCount state .sproutNullifiers),
    ("saplingAnchors", componentCount state .saplingAnchors), ("saplingNullifiers", componentCount state .saplingNullifiers),
    ("historyPeaks", componentCount state .historyPeaks), ("prefix", componentCount state .prefix)] : List (String × Json)) ++
    (if state.orchard.active then [("orchardAnchors", toJson (componentCount state .orchardAnchors)),
      ("orchardNullifiers", toJson (componentCount state .orchardNullifiers))] else []) ++
    (if state.ironwood.active then [("ironwoodAnchors", toJson (componentCount state .ironwoodAnchors)),
      ("ironwoodNullifiers", toJson (componentCount state .ironwoodNullifiers))] else [])))]

/-- Produces one bounded frame at a time. Its cursor retains only the immutable
state and component offset, so no whole snapshot JSON is materialized. -/
def nextSnapshotFrame (cursor : SnapshotCursor) : Option (Json × SnapshotCursor) :=
  match cursor.phase with
  | .done => none
  | .starting =>
    some (Json.mkObj [("schemaVersion", workerSchemaVersion), ("outcome", "snapshot_begin"),
        ("state", snapshotMeta cursor.state), ("storedNsmValueBalance", cursor.state.nsmValueBalance)],
      { cursor with phase := fromHeaders cursor.state })
  | .ending => some (snapshotEnd cursor.state, { cursor with phase := .done })
  | .component component offset ordinal =>
    let entries := componentEntries cursor.state component offset
    let nextOffset := offset + entries.size
    let nextPhase := if nextOffset < componentCount cursor.state component then
      .component component nextOffset (ordinal + 1)
    else afterComponent cursor.state component
    some (snapshotPage (componentName component) ordinal entries, { cursor with phase := nextPhase })

inductive FrameOutput where
  | single (frame : Json)
  | snapshot (cursor : SnapshotCursor)

def frameResponse (action : Worker × WorkerResponse × Option Json) : Worker × FrameOutput :=
  (action.1, match action.2.1 with
    | .snapshotBegin state => .snapshot (snapshotCursor state)
    | other => .single (responseJson other action.2.2))

/-- The worker can supply an IO-backed finalizer without changing how requests
are decoded, dispatched, or rendered. Only an accepted checked finalization
adds its separate history evidence. -/
def processLineWith [Monad m]
    (finalize : Worker → List Receipt → m (Worker × WorkerResponse × Option Json))
    (worker : Worker) (line : String) : m (Worker × FrameOutput) :=
  match decodeLine worker line with
  | .error (.malformed reason) => pure (frameResponse (worker, .operational reason, none))
  | .ok request => do
    let dispatch := fun (action : Worker × WorkerResponse) => pure (action.1, action.2, none)
    let response ← match request with
      | .finalize receipts => finalize worker receipts
      | .initialize profile block receipt => dispatch (workerInitialize worker profile block receipt)
      | .prepare block receivedAt => dispatch (workerPrepare worker block receivedAt)
      | .unsupportedNu8 => dispatch (worker, .unsupported .nu8)
      | .snapshot => dispatch (workerSnapshot worker)
      | .close => dispatch (workerClose worker)
    pure (frameResponse response)

/-- Reuse the bounded initialization decoder when admission also needs the
original raw genesis block. -/
def decodeGenesisLine (line : String) : Decode (Profile × Block × Receipt) := do
  let .initialize profile block receipt ← decodeLine .cold line
    | fail "expected initialization"
  pure (profile, block, receipt)

/-- A request result is either one ordinary frame or a cursor consumed by the
IO worker, preserving bounded snapshot memory. -/
def processLine (worker : Worker) (line : String) : Worker × FrameOutput :=
  Id.run <| processLineWith (fun worker receipts =>
    let action := workerFinalize worker receipts
    pure (action.1, action.2, none)) worker line

end Zcash.Runtime.Historical.Protocol
