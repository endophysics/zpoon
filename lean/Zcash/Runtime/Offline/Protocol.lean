import Lean.Data.Json
import Zcash.Types
import Zcash.Validation.Offline.Finalize

namespace Zcash.Runtime.Offline.Protocol

open Lean
open Zcash.Pools.Transparent Zcash.Types
open Zcash.Primitives.Offline
open Zcash.Validation.Offline

/-- Operational transport limit for one LF-free JSON body, never a consensus object. -/
def maxFrameBytes : Nat := 268_435_456

/-- Worker transport schema. Schema 2 makes completed Lean rejection causes
machine-readable rather than asking consumers to classify diagnostic text. -/
def workerSchemaVersion : Nat := 2

def FrameBodyWithinLimit (bodyBytes : Nat) : Prop := bodyBytes ≤ maxFrameBytes

instance (bodyBytes : Nat) : Decidable (FrameBodyWithinLimit bodyBytes) :=
  inferInstanceAs (Decidable (bodyBytes ≤ maxFrameBytes))

/-- Boundary obligations use lengths only, so they do not allocate near-cap bodies. -/
theorem frameBody_capMinusOne_withinLimit :
    FrameBodyWithinLimit (maxFrameBytes - 1) := by
  unfold FrameBodyWithinLimit
  omega

theorem frameBody_cap_withinLimit :
    FrameBodyWithinLimit maxFrameBytes := by
  exact Nat.le_refl _

theorem frameBody_capPlusOne_exceedsLimit :
    ¬ FrameBodyWithinLimit (maxFrameBytes + 1) := by
  unfold FrameBodyWithinLimit
  omega

private def maxArrayItems : Nat := maxFrameBytes
private def maxU8 : Nat := 255
private def maxU32 : Nat := 4_294_967_295
private def maxU64 : Nat := 18_446_744_073_709_551_615
private def minI64 : Int := -9_223_372_036_854_775_808
private def maxI64 : Int := 9_223_372_036_854_775_807

inductive DecodeFailure where
  | adapter (reason : String)
  | unsupported (reason : String)
  | context (reason : String)
  deriving Inhabited

abbrev Decode := Except DecodeFailure
abbrev JObject := Std.TreeMap.Raw String Json compare
abbrev Hash32 := Zcash.Types.Hash32

/-- Finite wire vocabulary for completed Lean consensus rejections. Each case
is derived from a concrete executable error constructor, never a diagnostic
string or a backend/provider result. -/
inductive RejectReasonCode where
  | blockShape
  | amountRange
  | headerShape
  | headerArithmetic
  | headerWork
  | headerPow
  | snapshotMissingUtxo
  | snapshotInvalidInput
  | snapshotDuplicateSpend
  | snapshotInvalidOrigin
  | snapshotEarlySpend
  | snapshotAmountRange
  | snapshotOutputIndex
  | snapshotNegativeFee
  | stateShape
  | stateCoinbase
  | stateOrdinaryInput
  | stateTiming
  | stateUnknownAnchor
  | stateDuplicateNullifier
  | stateAmountRange
  | stateTransparentMissingUtxo
  | stateTransparentInvalidInput
  | stateTransparentDuplicateSpend
  | stateTransparentInvalidOrigin
  | stateTransparentEarlySpend
  | stateTransparentAmountRange
  | stateTransparentOutputIndex
  | stateTransparentNegativeFee
  | invalidCommitment
  | sigopsLimit
  deriving Repr, DecidableEq, BEq

def RejectReasonCode.jsonName : RejectReasonCode → String
  | .blockShape => "block_shape"
  | .amountRange => "amount_range"
  | .headerShape => "header_shape"
  | .headerArithmetic => "header_arithmetic"
  | .headerWork => "header_work"
  | .headerPow => "header_pow"
  | .snapshotMissingUtxo => "snapshot_missing_utxo"
  | .snapshotInvalidInput => "snapshot_invalid_input"
  | .snapshotDuplicateSpend => "snapshot_duplicate_spend"
  | .snapshotInvalidOrigin => "snapshot_invalid_origin"
  | .snapshotEarlySpend => "snapshot_early_spend"
  | .snapshotAmountRange => "snapshot_amount_range"
  | .snapshotOutputIndex => "snapshot_output_index"
  | .snapshotNegativeFee => "snapshot_negative_fee"
  | .stateShape => "state_shape"
  | .stateCoinbase => "state_coinbase"
  | .stateOrdinaryInput => "state_ordinary_input"
  | .stateTiming => "state_timing"
  | .stateUnknownAnchor => "state_unknown_anchor"
  | .stateDuplicateNullifier => "state_duplicate_nullifier"
  | .stateAmountRange => "state_amount_range"
  | .stateTransparentMissingUtxo => "state_transparent_missing_utxo"
  | .stateTransparentInvalidInput => "state_transparent_invalid_input"
  | .stateTransparentDuplicateSpend => "state_transparent_duplicate_spend"
  | .stateTransparentInvalidOrigin => "state_transparent_invalid_origin"
  | .stateTransparentEarlySpend => "state_transparent_early_spend"
  | .stateTransparentAmountRange => "state_transparent_amount_range"
  | .stateTransparentOutputIndex => "state_transparent_output_index"
  | .stateTransparentNegativeFee => "state_transparent_negative_fee"
  | .invalidCommitment => "invalid_commitment"
  | .sigopsLimit => "sigops_limit"

private def adapter (reason : String) : Decode α := .error (.adapter reason)
private def unsupported (reason : String) : Decode α := .error (.unsupported reason)
private def context (reason : String) : Decode α := .error (.context reason)

private def exactObject (fields : List String) (json : Json) : Decode JObject := do
  let object ← json.getObj?.mapError (fun _ => .adapter "object expected")
  let count := object.foldl (init := 0) (fun count _ _ => count + 1)
  let known := object.foldl (init := true) (fun known key _ => known && fields.contains key)
  if count != fields.length || !known then
    adapter "unexpected or missing object field"
  pure object

private def required (object : JObject) (name : String) : Decode Json :=
  match object.get? name with
  | some value => .ok value
  | none => adapter s!"missing field {name}"

private def string (json : Json) : Decode String :=
  json.getStr?.mapError (fun _ => .adapter "string expected")

private def boolean (json : Json) : Decode Bool :=
  json.getBool?.mapError (fun _ => .adapter "boolean expected")

private def natural (json : Json) : Decode Nat :=
  json.getNat?.mapError (fun _ => .adapter "unsigned integer expected")

private def integer (json : Json) : Decode Int :=
  json.getInt?.mapError (fun _ => .adapter "integer expected")

private def u8 (json : Json) : Decode UInt8 := do
  let value ← natural json
  if maxU8 < value then adapter "u8 out of range"
  pure (UInt8.ofNat value)

private def u32 (json : Json) : Decode UInt32 := do
  let value ← natural json
  if maxU32 < value then adapter "u32 out of range"
  pure (UInt32.ofNat value)

private def u64Nat (json : Json) : Decode Nat := do
  let value ← natural json
  if maxU64 < value then adapter "u64 out of range"
  pure value

private def i64 (json : Json) : Decode Int := do
  let value ← integer json
  if value < minI64 || maxI64 < value then adapter "i64 out of range"
  pure value

/-- Supported canonical numeric fields decode successfully without word truncation. -/
theorem canonical_u8_converse (value : Nat) (bounded : value ≤ maxU8) :
    u8 (value : Json) = .ok (UInt8.ofNat value) ∧ (UInt8.ofNat value).toNat = value := by
  have range : ¬ maxU8 < value := by omega
  constructor
  · change (if maxU8 < value then Except.error (DecodeFailure.adapter "u8 out of range")
      else Except.ok (UInt8.ofNat value)) = Except.ok (UInt8.ofNat value)
    simp [range]
  · change value % 256 = value
    apply Nat.mod_eq_of_lt
    unfold maxU8 at bounded
    omega

theorem canonical_u32_converse (value : Nat) (bounded : value ≤ maxU32) :
    u32 (value : Json) = .ok (UInt32.ofNat value) ∧ (UInt32.ofNat value).toNat = value := by
  have range : ¬ maxU32 < value := by omega
  constructor
  · change (if maxU32 < value then Except.error (DecodeFailure.adapter "u32 out of range")
      else Except.ok (UInt32.ofNat value)) = Except.ok (UInt32.ofNat value)
    simp [range]
  · change value % 4294967296 = value
    apply Nat.mod_eq_of_lt
    unfold maxU32 at bounded
    omega

theorem canonical_u64_converse (value : Nat) (bounded : value ≤ maxU64) :
    u64Nat (value : Json) = .ok value := by
  have range : ¬ maxU64 < value := by omega
  change (if maxU64 < value then Except.error (DecodeFailure.adapter "u64 out of range")
    else Except.ok value) = Except.ok value
  simp [range]

theorem canonical_i64_converse (value : Int)
    (lower : minI64 ≤ value) (upper : value ≤ maxI64) :
    i64 (value : Json) = .ok value := by
  have low : ¬ value < minI64 := by omega
  have high : ¬ maxI64 < value := by omega
  change (if value < minI64 || maxI64 < value then Except.error (DecodeFailure.adapter "i64 out of range")
    else Except.ok value) = Except.ok value
  simp [low, high]

private def optional (decode : Json → Decode α) : Json → Decode (Option α)
  | .null => .ok none
  | value => some <$> decode value

private def values (decode : Json → Decode α) (json : Json) : Decode (List α) := do
  let array ← json.getArr?.mapError (fun _ => .adapter "array expected")
  if maxArrayItems < array.size then adapter "array exceeds operational limit"
  let reverse ← array.foldlM (init := []) fun reverse item => do
    let value ← decode item
    pure (value :: reverse)
  pure reverse.reverse

private def bytes (json : Json) : Decode ByteArray := do
  let array ← json.getArr?.mapError (fun _ => .adapter "byte array expected")
  if maxArrayItems < array.size then adapter "byte array exceeds operational limit"
  array.foldlM (init := ByteArray.emptyWithCapacity array.size) fun result item => do
    let value ← natural item
    if maxU8 < value then adapter "byte out of range"
    pure (result.push (UInt8.ofNat value))

/-- Validate an opaque byte field without allocating a second copy of it. -/
private def checkedByteCount (json : Json) : Decode Nat := do
  let array ← json.getArr?.mapError (fun _ => .adapter "byte array expected")
  if maxArrayItems < array.size then adapter "byte array exceeds operational limit"
  let _ ← array.foldlM (init := ()) fun _ item => do
    if maxU8 < (← natural item) then adapter "byte out of range"
    pure ()
  pure array.size

private def checkedDigest (json : Json) : Decode Unit := do
  if (← checkedByteCount json) != 32 then adapter "Hash32 must contain exactly 32 bytes"
  pure ()

private def digest (json : Json) : Decode Hash32 := do
  let value ← bytes json
  match Zcash.Types.Hash32.ofWireBytes value with
  | none => adapter "Hash32 must contain exactly 32 bytes"
  | some hash => pure hash

private def byteList (value : ByteArray) : List Nat := value.toList.map UInt8.toNat

private def bytesJson (value : ByteArray) : Json :=
  .arr (value.data.map (fun byte => (byte.toNat : Json)))

private theorem canonical_byte_fold (data : Array UInt8) (initial : ByteArray) :
    (data.map (fun byte => (byte.toNat : Json))).foldlM (fun result item => do
      let value ← natural item
      if maxU8 < value then adapter "byte out of range"
      pure (result.push (UInt8.ofNat value))) initial =
      .ok ⟨initial.data ++ data⟩ := by
  have step (result : ByteArray) (byte : UInt8) :
      (do
        let value ← natural (byte.toNat : Json)
        if maxU8 < value then adapter "byte out of range"
        pure (result.push (UInt8.ofNat value))) = (.ok (result.push byte) : Decode ByteArray) := by
    have range : ¬ maxU8 < byte.toNat := by
      have limit := byte.toNat_lt
      unfold maxU8
      omega
    change (if maxU8 < byte.toNat then Except.error (DecodeFailure.adapter "byte out of range")
      else Except.ok (result.push (UInt8.ofNat byte.toNat))) = Except.ok (result.push byte)
    simp [range]
  rw [← Array.foldlM_toList, Array.toList_map]
  cases data with
  | mk items =>
      induction items generalizing initial with
      | nil => rfl
      | cons byte items inductionHypothesis =>
          simp only [List.map_cons, List.foldlM_cons, step]
          change List.foldlM _ (initial.push byte) (items.map (fun byte => (byte.toNat : Json))) =
            Except.ok ⟨initial.data ++ (byte :: items).toArray⟩
          rw [inductionHypothesis]
          apply congrArg Except.ok
          apply ByteArray.ext
          apply Array.ext'
          simp [ByteArray.push]

/-- Every supported canonical byte-array encoding decodes to exactly its original bytes. -/
theorem canonical_bytes_converse (value : ByteArray) (bounded : value.size ≤ maxFrameBytes) :
    bytes (bytesJson value) = .ok value := by
  have range : ¬ maxArrayItems < (value.data.map (fun byte => (byte.toNat : Json))).size := by
    simpa [maxArrayItems] using Nat.not_lt.mpr bounded
  change (if maxArrayItems < (value.data.map (fun byte => (byte.toNat : Json))).size then
    Except.error (DecodeFailure.adapter "byte array exceeds operational limit")
    else (value.data.map (fun byte => (byte.toNat : Json))).foldlM (fun result item => do
      let number ← natural item
      if maxU8 < number then adapter "byte out of range"
      pure (result.push (UInt8.ofNat number)))
      (ByteArray.emptyWithCapacity (value.data.map (fun byte => (byte.toNat : Json))).size)) =
    Except.ok value
  rw [ite_eq_right range, canonical_byte_fold]
  change Except.ok ⟨#[] ++ value.data⟩ = (Except.ok value : Decode ByteArray)
  simp

private def digestJson (value : Hash32) : Json :=
  bytesJson (Zcash.Types.Hash32.toWireBytes value)

private def optionJson (encode : α → Json) : Option α → Json
  | none => .null
  | some value => encode value

private def listJson (encode : α → Json) (values : List α) : Json :=
  .arr (values.map encode).toArray

private structure Profile where
  id : String
  digest : Hash32

private def decodeProfile (json : Json) : Decode Profile := do
  let object ← exactObject ["profile_id", "profile_digest"] json
  pure { id := ← string (← required object "profile_id"), digest := ← digest (← required object "profile_digest") }

private def profileJson (profileId : String) (profileDigest : Hash32) : Json :=
  Json.mkObj [("profile_id", profileId), ("profile_digest", digestJson profileDigest)]

private structure Projection where
  profile : Profile
  rawSha : Hash32
  rawLength : Nat

private def decodeProjection (json : Json) : Decode Projection := do
  let object ← exactObject ["profile", "raw_sha256", "canonical_sha256", "raw_len", "canonical_len",
    "canonical_roundtrip"] json
  let profile ← decodeProfile (← required object "profile")
  let rawSha ← digest (← required object "raw_sha256")
  let canonicalSha ← digest (← required object "canonical_sha256")
  let rawLength ← u32 (← required object "raw_len")
  let canonicalLength ← u32 (← required object "canonical_len")
  let canonicalRoundtrip ← boolean (← required object "canonical_roundtrip")
  if !canonicalRoundtrip || canonicalSha != rawSha || canonicalLength != rawLength then
    adapter "non-canonical projection receipt"
  pure { profile, rawSha, rawLength := rawLength.toNat }

private def decodeOutPoint (json : Json) : Decode OutPoint := do
  let object ← exactObject ["txid", "index"] json
  pure { hash := ← digest (← required object "txid"), index := ← u32 (← required object "index") }

private def outPointJson (point : OutPoint) : Json :=
  Json.mkObj [("txid", digestJson point.hash), ("index", point.index.toNat)]

private def decodeOutput (json : Json) : Decode Output := do
  let object ← exactObject ["value_zat", "script_pubkey"] json
  let value ← u64Nat (← required object "value_zat")
  pure { value := Int.ofNat value, script := ← bytes (← required object "script_pubkey") }

private def outputJson (output : Output) : Json :=
  Json.mkObj [("value_zat", output.value), ("script_pubkey", bytesJson output.script)]

private def decodeInput (json : Json) : Decode TxInput := do
  let object ← exactObject ["previous_output", "script_sig", "sequence", "coinbase_height", "coinbase_data"] json
  let previous ← optional decodeOutPoint (← required object "previous_output")
  let script ← bytes (← required object "script_sig")
  let sequence ← u32 (← required object "sequence")
  let coinbaseHeight ← optional u32 (← required object "coinbase_height")
  let _ ← optional checkedByteCount (← required object "coinbase_data")
  match previous with
  | some point => pure { point, script, sequence, coinbaseHeight }
  | none => pure { point := { hash := 0, index := 0xffffffff }, script, sequence, coinbaseHeight }

private def decodeSaplingSpend (json : Json) : Decode Zcash.Pools.Sapling.Spend := do
  let object ← exactObject ["cv", "anchor", "nullifier", "rk", "proof", "spend_auth_signature"] json
  let _ ← checkedDigest (← required object "cv")
  let anchor ← digest (← required object "anchor")
  let nullifier ← digest (← required object "nullifier")
  let _ ← checkedDigest (← required object "rk")
  let _ ← checkedByteCount (← required object "proof")
  let _ ← checkedByteCount (← required object "spend_auth_signature")
  pure { anchor, nullifier }

private def decodeSaplingOutput (json : Json) : Decode Hash32 := do
  let object ← exactObject ["cv", "cmu", "ephemeral_key", "enc_ciphertext", "out_ciphertext", "proof"] json
  let _ ← checkedDigest (← required object "cv")
  let cmu ← digest (← required object "cmu")
  let _ ← checkedDigest (← required object "ephemeral_key")
  let _ ← checkedByteCount (← required object "enc_ciphertext")
  let _ ← checkedByteCount (← required object "out_ciphertext")
  let _ ← checkedByteCount (← required object "proof")
  pure cmu

private def decodeSapling (json : Json) : Decode Zcash.Pools.Sapling.Bundle := do
  let object ← exactObject ["value_balance_zat", "spends", "outputs", "binding_signature"] json
  let _ ← checkedByteCount (← required object "binding_signature")
  pure {
    balance := ← i64 (← required object "value_balance_zat")
    spends := ← values decodeSaplingSpend (← required object "spends")
    commitments := ← values decodeSaplingOutput (← required object "outputs")
  }

private def decodeAction (json : Json) : Decode (Hash32 × Hash32) := do
  let object ← exactObject ["cv", "nullifier", "rk", "cmx", "ephemeral_key", "enc_ciphertext",
    "out_ciphertext", "spend_auth_signature"] json
  let _ ← checkedDigest (← required object "cv")
  let nullifier ← digest (← required object "nullifier")
  let _ ← checkedDigest (← required object "rk")
  let commitment ← digest (← required object "cmx")
  let _ ← checkedDigest (← required object "ephemeral_key")
  let _ ← checkedByteCount (← required object "enc_ciphertext")
  let _ ← checkedByteCount (← required object "out_ciphertext")
  let _ ← checkedByteCount (← required object "spend_auth_signature")
  pure (nullifier, commitment)

private def decodeActionBundle (json : Json) : Decode Zcash.Pools.Actions.Bundle := do
  let object ← exactObject ["flags", "value_balance_zat", "anchor", "actions", "proof", "binding_signature"] json
  let actions ← values decodeAction (← required object "actions")
  let proofBytes ← checkedByteCount (← required object "proof")
  let _ ← checkedByteCount (← required object "binding_signature")
  pure {
    flags := ← u8 (← required object "flags")
    balance := ← i64 (← required object "value_balance_zat")
    anchor := ← digest (← required object "anchor")
    nullifiers := actions.map Prod.fst
    commitments := actions.map Prod.snd
    proofBytes
  }

private def count32 (values : List α) : Decode UInt32 :=
  if maxU32 < values.length then adapter "collection length does not fit u32" else .ok (UInt32.ofNat values.length)

private structure TransactionDecoded where
  transaction : Zcash.Pools.Offline.Transaction
  rawSha : Hash32
  auth : Option Hash32

private def decodeTransaction (expectedProfile : Profile) (json : Json) : Decode TransactionDecoded := do
  let object ← exactObject ["projection", "raw_transaction", "txid", "auth_digest", "version",
    "version_group_id", "consensus_branch_id", "lock_time", "expiry_height", "transparent", "sapling",
    "orchard", "ironwood"] json
  let projection ← decodeProjection (← required object "projection")
  if projection.profile.id != expectedProfile.id || projection.profile.digest != expectedProfile.digest then
    context "transaction projection profile differs from block profile"
  let raw ← bytes (← required object "raw_transaction")
  if raw.size != projection.rawLength then adapter "transaction raw length disagrees with projection"
  let id ← digest (← required object "txid")
  let auth ← optional digest (← required object "auth_digest")
  let versionWord ← u32 (← required object "version")
  if maxU8 < versionWord.toNat then adapter "transaction version does not fit its modeled word"
  let _ ← optional u32 (← required object "version_group_id")
  let branch ← match ← optional u32 (← required object "consensus_branch_id") with
    | some branch => pure branch
    | none =>
        if versionWord.toNat < 5 then pure 0
        else adapter "modern transaction is missing its serialized consensus branch"
  let lockTime ← u32 (← required object "lock_time")
  let expiry ← match ← optional u32 (← required object "expiry_height") with
    | some expiry => pure expiry
    | none =>
        if versionWord.toNat < 3 then pure 0
        else adapter "Overwinter-or-later transaction is missing its expiry height"
  let transparentObject ← exactObject ["inputs", "outputs"] (← required object "transparent")
  let inputs ← values decodeInput (← required transparentObject "inputs")
  let outputs ← values decodeOutput (← required transparentObject "outputs")
  let sapling ← optional decodeSapling (← required object "sapling")
  let orchard ← optional decodeActionBundle (← required object "orchard")
  let ironwood ← optional decodeActionBundle (← required object "ironwood")
  pure {
    transaction := {
      core := {
        id, raw, version := UInt8.ofNat versionWord.toNat, branch, lockTime, expiry,
        sproutCount := 0,
        saplingSpendCount := ← count32 ((sapling.map Zcash.Pools.Sapling.Bundle.spends).getD []),
        saplingOutputCount := ← count32 ((sapling.map Zcash.Pools.Sapling.Bundle.commitments).getD []),
        orchardActionCount := ← count32 ((orchard.map Zcash.Pools.Actions.Bundle.nullifiers).getD []),
        ironwoodActionCount := ← count32 ((ironwood.map Zcash.Pools.Actions.Bundle.nullifiers).getD []),
        saplingBalance := (sapling.map Zcash.Pools.Sapling.Bundle.balance).getD 0,
        orchardBalance := (orchard.map Zcash.Pools.Actions.Bundle.balance).getD 0,
        ironwoodBalance := (ironwood.map Zcash.Pools.Actions.Bundle.balance).getD 0,
        inputs, outputs
      }
      sapling, orchard, ironwood
    }
    rawSha := projection.rawSha
    auth
  }

private def decodeHeader (json : Json) : Decode Zcash.Header.Offline.Header := do
  let object ← exactObject ["raw_header", "version", "previous_block_hash", "merkle_root", "commitment_bytes",
    "time", "difficulty_bits", "nonce", "equihash_solution"] json
  let rawHeader ← bytes (← required object "raw_header")
  let version ← u32 (← required object "version")
  let previous ← bytes (← required object "previous_block_hash")
  let merkle ← bytes (← required object "merkle_root")
  let commitment ← bytes (← required object "commitment_bytes")
  let time ← u32 (← required object "time")
  let bits ← u32 (← required object "difficulty_bits")
  let nonce ← bytes (← required object "nonce")
  let solution ← bytes (← required object "equihash_solution")
  if rawHeader.size != 143 + Zcash.Network.Offline.equihashSolutionBytes || previous.size != 32 || merkle.size != 32 || commitment.size != 32 then
    adapter "header byte width is invalid"
  pure {
    version := version.toNat
    previousHash := byteList previous
    merkleRoot := byteList merkle
    commitment := byteList commitment
    time := time.toNat
    bits := bits.toNat
    nonce := byteList nonce
    solution := byteList solution
  }

private def decodePoolName (json : Json) : Decode Zcash.Primitives.Offline.Pool := do
  match ← string json with
  | "transparent" => pure .transparent
  | "sapling" => pure .sapling
  | "orchard" => pure .orchard
  | "ironwood" => pure .ironwood
  | "header" => pure .header
  | "history" => pure .history
  | "auth_data" => pure .authData
  | _ => adapter "unknown offline pool"

private def poolJson : Zcash.Primitives.Offline.Pool → Json
  | .transparent => "transparent"
  | .sapling => "sapling"
  | .orchard => "orchard"
  | .ironwood => "ironwood"
  | .header => "header"
  | .history => "history"
  | .authData => "auth_data"

private def decodeShieldedPool (json : Json) : Decode Zcash.Primitives.Offline.Pool := do
  let pool ← decodePoolName json
  match pool with
  | .sapling | .orchard | .ironwood => pure pool
  | _ => adapter "shielded pool expected"

private structure ParentDecoded where
  parent : Zcash.Primitives.Offline.Parent

private def decodeParent (json : Json) : Decode ParentDecoded := do
  let object ← exactObject ["block_hash", "height", "time", "sapling_root", "orchard_root", "ironwood_root",
    "history_root"] json
  let historyRoot ← optional digest (← required object "history_root")
  let historyRoot ← match historyRoot with
    | some root => pure root
    | none => context "missing NU7 history root"
  pure { parent := {
    id := ← digest (← required object "block_hash")
    height := ← u32 (← required object "height")
    time := ← u32 (← required object "time")
    saplingRoot := ← digest (← required object "sapling_root")
    orchardRoot := ← digest (← required object "orchard_root")
    ironwoodRoot := ← digest (← required object "ironwood_root")
    historyRoot
  } }

private def parentJson (parent : Zcash.Primitives.Offline.Parent) : Json :=
  Json.mkObj [
    ("block_hash", digestJson parent.id), ("height", parent.height.toNat), ("time", parent.time.toNat),
    ("sapling_root", digestJson parent.saplingRoot), ("orchard_root", digestJson parent.orchardRoot),
    ("ironwood_root", digestJson parent.ironwoodRoot), ("history_root", digestJson parent.historyRoot)
  ]

private def decodeParentHeader (json : Json) : Decode Zcash.Header.Offline.ParentHeader := do
  let object ← exactObject ["height", "time", "difficulty_bits", "block_hash", "previous_block_hash",
    "nsm_value_balance_zat"] json
  let nsm ← i64 (← required object "nsm_value_balance_zat")
  if nsm < 0 then context "negative parent NSM balance"
  let hash ← bytes (← required object "block_hash")
  let previous ← bytes (← required object "previous_block_hash")
  if hash.size != 32 || previous.size != 32 then adapter "parent header digest width is not 32"
  pure {
    height := (← u32 (← required object "height")).toNat
    time := (← u32 (← required object "time")).toNat
    bits := (← u32 (← required object "difficulty_bits")).toNat
    hash := byteList hash
    previousHash := byteList previous
    nsmValueBalance := nsm.toNat
  }

private def parentHeaderJson (header : Zcash.Header.Offline.ParentHeader) : Json :=
  Json.mkObj [
    ("height", header.height), ("time", header.time), ("difficulty_bits", header.bits),
    ("block_hash", bytesJson (header.hash.foldl (fun bytes value => bytes.push (UInt8.ofNat value))
      ByteArray.empty)),
    ("previous_block_hash", bytesJson (header.previousHash.foldl
      (fun bytes value => bytes.push (UInt8.ofNat value)) ByteArray.empty)),
    ("nsm_value_balance_zat", header.nsmValueBalance)
  ]

private structure PoolDecoded where
  seed : Zcash.Primitives.Offline.NoteSeed
  anchors : List Hash32
  nullifiers : List Hash32
  value : Int

private def decodePool (json : Json) : Decode PoolDecoded := do
  let object ← exactObject ["note_tree", "anchors", "nullifiers", "value_balance_zat"] json
  let note ← exactObject ["format", "frontier", "leaf_count", "root"] (← required object "note_tree")
  let format ← string (← required note "format")
  if format != Zcash.Primitives.Offline.noteFormat then context "unexpected note-tree frontier format"
  let frontier ← bytes (← required note "frontier")
  if frontier.isEmpty then context "empty note-tree frontier"
  pure {
    seed := {
      frontier
      leafCount := ← u64Nat (← required note "leaf_count")
      root := ← digest (← required note "root")
    }
    anchors := ← values digest (← required object "anchors")
    nullifiers := ← values digest (← required object "nullifiers")
    value := ← i64 (← required object "value_balance_zat")
  }

private def digestSet (values : List Hash32) : Std.TreeMap Nat Unit :=
  values.foldl (fun set value => set.insert value.toNat ()) ∅

private def indicesOf (sapling orchard ironwood : PoolDecoded) : Zcash.Pools.Offline.Indices := {
  sapling := { anchors := digestSet sapling.anchors, nullifiers := digestSet sapling.nullifiers }
  orchard := { anchors := digestSet orchard.anchors, nullifiers := digestSet orchard.nullifiers }
  ironwood := { anchors := digestSet ironwood.anchors, nullifiers := digestSet ironwood.nullifiers }
}

private structure StateDecoded where
  parent : Zcash.Primitives.Offline.Parent
  headers : List Zcash.Header.Offline.ParentHeader
  rows : List ReadEntry
  sapling : PoolDecoded
  orchard : PoolDecoded
  ironwood : PoolDecoded
  pools : Zcash.Pools.Offline.Pools
  history : Zcash.Primitives.Offline.HistorySeed

private def decodeSeedUtxo (json : Json) : Decode ReadEntry := do
  let object ← exactObject ["outpoint", "output", "height", "from_coinbase"] json
  pure {
    point := ← decodeOutPoint (← required object "outpoint")
    value := some {
      output := ← decodeOutput (← required object "output")
      height := ← u32 (← required object "height")
      coinbase := ← boolean (← required object "from_coinbase")
    }
  }

private def decodeState (json : Json) : Decode StateDecoded := do
  let object ← exactObject ["parent", "header_context", "utxos", "sapling", "orchard", "ironwood",
    "chain_value_pools", "nsm", "history"] json
  let parent := (← decodeParent (← required object "parent")).parent
  let headerContext ← exactObject ["parents"] (← required object "header_context")
  let headers ← values decodeParentHeader (← required headerContext "parents")
  let sapling ← decodePool (← required object "sapling")
  let orchard ← decodePool (← required object "orchard")
  let ironwood ← decodePool (← required object "ironwood")
  let pools ← exactObject ["transparent_zat", "sprout_zat", "sapling_zat", "orchard_zat", "ironwood_zat",
    "deferred_zat"] (← required object "chain_value_pools")
  let nsm ← exactObject ["value_balance_zat", "reissuance_deployment_height"] (← required object "nsm")
  let history ← exactObject ["format", "cache", "size", "current_height", "root"] (← required object "history")
  let historyFormat ← string (← required history "format")
  if historyFormat != Zcash.Primitives.Offline.historyFormat then context "unexpected history cache format"
  let historyHeight ← match ← optional u32 (← required history "current_height") with
    | some height => pure height
    | none => context "missing history current height"
  let historyRoot ← match ← optional digest (← required history "root") with
    | some root => pure root
    | none => context "missing history root"
  let nsmValue ← i64 (← required nsm "value_balance_zat")
  let reissuance ← u32 (← required nsm "reissuance_deployment_height")
  if reissuance.toNat != Zcash.Accounting.Offline.nsmReissuanceHeight then context "unexpected NSM deployment height"
  let result : StateDecoded := {
    parent
    headers
    rows := ← values decodeSeedUtxo (← required object "utxos")
    sapling
    orchard
    ironwood
    pools := {
      transparent := ← i64 (← required pools "transparent_zat")
      sprout := ← i64 (← required pools "sprout_zat")
      sapling := ← i64 (← required pools "sapling_zat")
      orchard := ← i64 (← required pools "orchard_zat")
      deferred := ← i64 (← required pools "deferred_zat")
      ironwood := ← i64 (← required pools "ironwood_zat")
      nsm := nsmValue
    }
    history := {
      cache := ← bytes (← required history "cache")
      size := (← u32 (← required history "size")).toNat
      height := historyHeight
      root := historyRoot
    }
  }
  if result.sapling.value != result.pools.sapling || result.orchard.value != result.pools.orchard ||
      result.ironwood.value != result.pools.ironwood then
    context "pool state values do not bind chain value pools"
  pure result


private def decodeProvenance (json : Json) : Decode Unit := do
  let object ← exactObject ["source", "declared_trusted", "authenticated", "raw_snapshot_sha256"] json
  let _ ← string (← required object "source")
  let declaredTrusted ← boolean (← required object "declared_trusted")
  let authenticated ← boolean (← required object "authenticated")
  if !declaredTrusted || authenticated then context "seed provenance is not the declared unauthenticated trust boundary"
  let _ ← digest (← required object "raw_snapshot_sha256")
  pure ()

private def decodePrimitiveInput (json : Json) (receivedAt : Nat) : Decode Zcash.Primitives.Offline.Input := do
  let object ← exactObject ["block", "seed", "transparent_spends"] json
  let block ← exactObject ["projection", "raw_block", "block_hash", "header", "transactions"]
    (← required object "block")
  let blockProjection ← decodeProjection (← required block "projection")
  let rawBlock ← bytes (← required block "raw_block")
  if rawBlock.size != blockProjection.rawLength then adapter "block raw length disagrees with projection"
  let blockId ← digest (← required block "block_hash")
  let header ← decodeHeader (← required block "header")
  let transactions ← values (decodeTransaction blockProjection.profile) (← required block "transactions")
  let seed ← exactObject ["profile", "seed_id", "provenance", "raw_snapshot", "state"] (← required object "seed")
  let seedProfile ← decodeProfile (← required seed "profile")
  let seedId ← digest (← required seed "seed_id")
  let _ ← decodeProvenance (← required seed "provenance")
  let _ ← checkedByteCount (← required seed "raw_snapshot")
  let state ← decodeState (← required seed "state")
  let suppliedContexts ← values (fun json => do
    let context ← exactObject ["transaction_index", "previous_outputs"] json
    let _ ← u32 (← required context "transaction_index")
    let _ ← values (fun json => do
      let previous ← exactObject ["outpoint", "output", "height", "from_coinbase"] json
      let _ ← decodeOutPoint (← required previous "outpoint")
      let _ ← decodeOutput (← required previous "output")
      let _ ← u32 (← required previous "height")
      let _ ← boolean (← required previous "from_coinbase")
      pure ()) (← required context "previous_outputs")
    pure ()) (← required object "transparent_spends")
  if !suppliedContexts.isEmpty then adapter "prepare must not supply transparent spends"
  if seedProfile.id != Zcash.Network.Offline.profileId || blockProjection.profile.id != seedProfile.id then
    unsupported "unsupported_profile_or_era"
  if blockProjection.profile.digest != seedProfile.digest then context "block and seed profile digests differ"
  if state.parent.saplingRoot != state.sapling.seed.root || state.parent.orchardRoot != state.orchard.seed.root ||
      state.parent.ironwoodRoot != state.ironwood.seed.root || state.parent.historyRoot != state.history.root then
    context "parent roots do not bind seeded compact state"
  pure {
    profileId := seedProfile.id
    profileDigest := seedProfile.digest
    seedId
    rawBlock
    rawBlockSha := blockProjection.rawSha
    transactionRawShas := transactions.map TransactionDecoded.rawSha
    transactionAuthDigests := transactions.map TransactionDecoded.auth
    blockId
    header
    transactions := transactions.map TransactionDecoded.transaction
    parent := state.parent
    parentHeaders := state.headers
    snapshotRows := state.rows
    indices := indicesOf state.sapling state.orchard state.ironwood
    pools := state.pools
    sapling := state.sapling.seed
    orchard := state.orchard.seed
    ironwood := state.ironwood.seed
    history := state.history
    receivedAt
  }

private def bindingJson (binding : Zcash.Primitives.Offline.Binding) : Json :=
  Json.mkObj [
    ("profile", profileJson binding.profileId binding.profileDigest), ("seed_id", digestJson binding.seedId),
    ("parent", parentJson binding.parent),
    ("coordinate", Json.mkObj [
      ("block_hash", digestJson binding.blockId), ("height", binding.height.toNat),
      ("transaction_index", optionJson (fun value => (value.toNat : Json)) binding.transactionIndex),
      ("input_index", optionJson (fun value => (value.toNat : Json)) binding.inputIndex),
      ("pool", optionJson poolJson binding.pool)
    ]),
    ("raw_block_sha256", digestJson binding.rawBlockSha),
    ("raw_transaction_sha256", optionJson digestJson binding.rawTransactionSha)
  ]

private def kindJson : Zcash.Primitives.Offline.Kind → Json
  | .headerHash => Json.mkObj [("kind", "header_hash")]
  | .equihash => Json.mkObj [("kind", "equihash")]
  | .transactionDigests => Json.mkObj [("kind", "transaction_digests")]
  | .transactionMerkleRoot => Json.mkObj [("kind", "transaction_merkle_root")]
  | .transparent => Json.mkObj [("kind", "transparent_scripts_and_sigops")]
  | .sapling => Json.mkObj [("kind", "sapling_bundle")]
  | .orchard => Json.mkObj [("kind", "action_bundle"), ("data", Json.mkObj [("pool", "orchard")])]
  | .ironwood => Json.mkObj [("kind", "action_bundle"), ("data", Json.mkObj [("pool", "ironwood")])]
  | .coinbaseRecovery => Json.mkObj [("kind", "coinbase_recovery")]
  | .appendSapling => Json.mkObj [("kind", "note_commitment_append"), ("data", Json.mkObj [("pool", "sapling")])]
  | .appendOrchard => Json.mkObj [("kind", "note_commitment_append"), ("data", Json.mkObj [("pool", "orchard")])]
  | .appendIronwood => Json.mkObj [("kind", "note_commitment_append"), ("data", Json.mkObj [("pool", "ironwood")])]
  | .history => Json.mkObj [("kind", "history_append")]
  | .authData => Json.mkObj [("kind", "auth_data_root")]
  | .blockCommitment => Json.mkObj [("kind", "block_commitment")]

private def requestJson (input : Zcash.Primitives.Offline.Input) (job : Zcash.Primitives.Offline.Job) : Json :=
  Json.mkObj [("binding", bindingJson (Zcash.Primitives.Offline.jobBinding
    (Zcash.Primitives.Offline.primitiveContext input) job)), ("kind", kindJson job.kind)]

private def stage (name : String) : Decode Nat :=
  match name with
  | "header_hash" => pure 0 | "equihash" => pure 1 | "transaction_digests" => pure 2
  | "transaction_merkle_root" => pure 3 | "transparent_scripts" => pure 4
  | "transparent_sigops" => pure 5 | "sapling_proofs_and_signatures" => pure 6
  | "orchard_proof_and_signatures" => pure 7 | "ironwood_proof_and_signatures" => pure 8
  | "coinbase_recovery" => pure 9 | "note_commitment_append" => pure 10
  | "history_append" => pure 11 | "auth_data_root" => pure 12 | "block_commitment" => pure 13
  | _ => adapter "unknown primitive stage"

private def decodeBinding (json : Json) : Decode Zcash.Primitives.Offline.Binding := do
  let object ← exactObject ["profile", "seed_id", "parent", "coordinate", "raw_block_sha256",
    "raw_transaction_sha256"] json
  let profile ← decodeProfile (← required object "profile")
  let parent := (← decodeParent (← required object "parent")).parent
  let coordinate ← exactObject ["block_hash", "height", "transaction_index", "input_index", "pool"]
    (← required object "coordinate")
  pure {
    profileId := profile.id
    profileDigest := profile.digest
    seedId := ← digest (← required object "seed_id")
    parent
    blockId := ← digest (← required coordinate "block_hash")
    height := ← u32 (← required coordinate "height")
    transactionIndex := ← optional u32 (← required coordinate "transaction_index")
    inputIndex := ← optional u32 (← required coordinate "input_index")
    pool := ← optional decodePoolName (← required coordinate "pool")
    rawBlockSha := ← digest (← required object "raw_block_sha256")
    rawTransactionSha := ← optional digest (← required object "raw_transaction_sha256")
  }

private def decodeCoverage (json : Json) : Decode (List Nat × Nat × Nat × Option Zcash.Primitives.Offline.Pool × Option UInt32 × List UInt32) := do
  let object ← exactObject ["stages", "required", "completed", "pool", "transaction_index", "input_indices"] json
  let stages ← values (fun json => do stage (← string json)) (← required object "stages")
  pure (stages, (← u32 (← required object "required")).toNat, (← u32 (← required object "completed")).toNat,
    ← optional decodePoolName (← required object "pool"), ← optional u32 (← required object "transaction_index"),
    ← values u32 (← required object "input_indices"))

private def decodeOutputReceipt (json : Json) : Decode Zcash.Primitives.Offline.PrimitiveOutput := do
  let outer ← exactObject ["kind", "data"] json
  let name ← string (← required outer "kind")
  let data ← required outer "data"
  match name with
  | "header_hash" =>
      let object ← exactObject ["hash"] data
      pure (.headerHash (← digest (← required object "hash")))
  | "equihash" =>
      let object ← exactObject ["solution_len"] data
      pure (.equihash (← (u32 (← required object "solution_len")).map UInt32.toNat))
  | "transaction_digests" =>
      let object ← exactObject ["txid", "auth_digest"] data
      pure (.transactionDigests (← digest (← required object "txid")) (← optional digest (← required object "auth_digest")))
  | "transaction_merkle_root" =>
      let object ← exactObject ["root"] data
      pure (.transactionMerkleRoot (← digest (← required object "root")))
  | "transparent" =>
      let object ← exactObject ["legacy_sigops", "p2sh_sigops"] data
      pure (.transparent (← (u32 (← required object "legacy_sigops")).map UInt32.toNat)
        (← (u32 (← required object "p2sh_sigops")).map UInt32.toNat))
  | "shielded" =>
      let object ← exactObject ["pool", "proof_count", "spend_auth_signature_count", "binding_signature_count"] data
      pure (.shielded (← decodeShieldedPool (← required object "pool"))
        (← (u32 (← required object "proof_count")).map UInt32.toNat)
        (← (u32 (← required object "spend_auth_signature_count")).map UInt32.toNat)
        (← (u32 (← required object "binding_signature_count")).map UInt32.toNat))
  | "coinbase" =>
      let object ← exactObject ["coinbase_input_count", "height", "script_sig"] data
      pure (.coinbase (← (u32 (← required object "coinbase_input_count")).map UInt32.toNat)
        (← optional u32 (← required object "height")) (← optional bytes (← required object "script_sig")))
  | "note_commitment" =>
      let object ← exactObject ["pool", "format", "frontier", "leaf_count", "root", "appended"] data
      pure (.note (← decodeShieldedPool (← required object "pool")) {
        format := ← string (← required object "format")
        frontier := ← bytes (← required object "frontier")
        leafCount := ← u64Nat (← required object "leaf_count")
        root := ← digest (← required object "root")
        appended := (← u32 (← required object "appended")).toNat
      })
  | "history" =>
      let object ← exactObject ["format", "cache", "size", "current_height", "root"] data
      pure (.history {
        format := ← string (← required object "format")
        cache := ← bytes (← required object "cache")
        size := (← u32 (← required object "size")).toNat
        height := ← u32 (← required object "current_height")
        root := ← digest (← required object "root")
      })
  | "auth_data" =>
      let object ← exactObject ["root"] data
      pure (.authData (← digest (← required object "root")))
  | "block_commitment" =>
      let object ← exactObject ["commitment"] data
      pure (.blockCommitment (← digest (← required object "commitment")))
  | _ => adapter "unknown primitive output kind"

private def jobFor (binding : Zcash.Primitives.Offline.Binding) : Zcash.Primitives.Offline.PrimitiveOutput → Decode Zcash.Primitives.Offline.Job
  | .headerHash _ => pure ⟨.headerHash, none, some .header⟩
  | .equihash _ => pure ⟨.equihash, none, some .header⟩
  | .transactionDigests _ _ => pure ⟨.transactionDigests, binding.transactionIndex, none⟩
  | .transactionMerkleRoot _ => pure ⟨.transactionMerkleRoot, none, some .header⟩
  | .transparent _ _ => pure ⟨.transparent, binding.transactionIndex, some .transparent⟩
  | .shielded .sapling _ _ _ => pure ⟨.sapling, binding.transactionIndex, some .sapling⟩
  | .shielded .orchard _ _ _ => pure ⟨.orchard, binding.transactionIndex, some .orchard⟩
  | .shielded .ironwood _ _ _ => pure ⟨.ironwood, binding.transactionIndex, some .ironwood⟩
  | .shielded _ _ _ _ => adapter "non-shielded signature receipt pool"
  | .coinbase _ _ _ => pure ⟨.coinbaseRecovery, binding.transactionIndex, some .transparent⟩
  | .note .sapling _ => pure ⟨.appendSapling, none, some .sapling⟩
  | .note .orchard _ => pure ⟨.appendOrchard, none, some .orchard⟩
  | .note .ironwood _ => pure ⟨.appendIronwood, none, some .ironwood⟩
  | .note _ _ => adapter "non-shielded note receipt pool"
  | .history _ => pure ⟨.history, none, some .history⟩
  | .authData _ => pure ⟨.authData, none, some .authData⟩
  | .blockCommitment _ => pure ⟨.blockCommitment, none, some .header⟩

private def decodeResult (json : Json) : Decode Zcash.Primitives.Offline.Receipt := do
  let object ← exactObject ["binding", "coverage", "output"] json
  let binding ← decodeBinding (← required object "binding")
  let (stages, requiredCount, completed, pool, transactionIndex, inputIndices) ← decodeCoverage (← required object "coverage")
  let output ← decodeOutputReceipt (← required object "output")
  let job ← jobFor binding output
  pure { job, binding, stages, required := requiredCount, completed, pool, transactionIndex, inputIndices, output }

private def nextSpend : List Change → Decode (Change × List Change)
  | [] => adapter "prepared spend journal ended before its inputs"
  | change :: changes =>
      if change.after.isSome then nextSpend changes else pure (change, changes)

private def previousJson (input : TxInput) (utxo : Utxo) : Json :=
  Json.mkObj [
    ("outpoint", outPointJson input.point), ("output", outputJson utxo.output),
    ("height", utxo.height.toNat), ("from_coinbase", utxo.coinbase)
  ]

private def contextForInputs : List Change → List TxInput → Decode (List Json × List Change)
  | changes, [] => pure ([], changes)
  | changes, input :: inputs => do
      let (change, changes) ← nextSpend changes
      if change.point != input.point then adapter "prepared spend journal input order differs"
      let utxo ← match change.before with
        | some value => pure value
        | none => adapter "prepared spend journal lacks its prior output"
      let (later, changes) ← contextForInputs changes inputs
      pure (previousJson input utxo :: later, changes)

private def transparentContexts (prepared : Zcash.Validation.Offline.Prepared) :
    List Zcash.Pools.Offline.Transaction → Decode (List Json)
  | [] => adapter "prepared block lost its coinbase"
  | _coinbase :: transactions => go 1 transactions [] prepared.finalState.utxo.journalRev.reverse
where
  go : Nat → List Zcash.Pools.Offline.Transaction → List Json → List Change → Decode (List Json)
    | _index, [], reverse, changes =>
        if changes.all (fun change => change.after.isSome) then pure reverse.reverse
        else adapter "prepared spend journal has unexpected inputs"
    | index, transaction :: transactions, reverse, changes => do
        let (previous, changes) ← contextForInputs changes transaction.core.inputs
        let reverse := if transaction.core.inputs.isEmpty then reverse else
          Json.mkObj [("transaction_index", index), ("previous_outputs", .arr previous.toArray)] :: reverse
        go (index + 1) transactions reverse changes

private def preparedJson (input : Zcash.Primitives.Offline.Input)
    (certified : Zcash.Validation.Offline.PreparedCertificate input) : Decode Json := do
  let contexts ← transparentContexts certified.plan input.transactions
  pure (Json.mkObj [
    ("schema_version", workerSchemaVersion), ("phase", "prepared"),
    ("jobs", listJson (requestJson input) (Zcash.Validation.Offline.requiredJobs input)),
    ("transparent_spends", .arr contexts.toArray)
  ])

/-- Encode each certified finite-set member once. Native DTO canonicalization
orders sets by serialized bytes; order is not consensus state. -/
private def digestSetJson (set : Std.TreeMap Nat Unit) : Decode Json := do
  let values ← set.foldl (init := (.ok (#[] : Array Json) : Decode (Array Json)))
    fun previous key _ => do
      let previous ← previous
      if Zcash.Header.Offline.u256Bound ≤ key then adapter "certified digest set contains an out-of-range key"
      pure (previous.push (digestJson (BitVec.ofNat 256 key)))
  pure (.arr values)

private def unspentJson (rows : UtxoTable) : Json :=
  .arr (rows.foldl (init := #[]) fun values _ entry =>
    match entry.value with
    | none => values
    | some utxo => values.push (Json.mkObj [
        ("outpoint", outPointJson entry.point), ("output", outputJson utxo.output),
        ("height", utxo.height.toNat), ("from_coinbase", utxo.coinbase)
      ]))

private def nextHeaders (input : Zcash.Primitives.Offline.Input) (pools : Zcash.Pools.Offline.Pools) : List Zcash.Header.Offline.ParentHeader :=
  let nextHeight := input.parent.height.toNat + 2
  let retained := (Zcash.Header.Offline.requiredParentCount nextHeight - 1)
  {
    height := (Zcash.Validation.Offline.height input).toNat
    time := input.header.time
    bits := input.header.bits
    hash := Zcash.Header.Offline.littleEndian 32 input.blockId.toNat
    previousHash := input.header.previousHash
    nsmValueBalance := pools.nsm.toNat
  } :: input.parentHeaders.take retained

private def stateJson (input : Zcash.Primitives.Offline.Input) (accepted : Zcash.Validation.Offline.Accepted) : Decode Json := do
  let sapling ← match accepted.summary.sapling with
    | some value => pure value
    | none => adapter "accepted transition omitted Sapling receipt"
  let orchard ← match accepted.summary.orchard with
    | some value => pure value
    | none => adapter "accepted transition omitted Orchard receipt"
  let ironwood ← match accepted.summary.ironwood with
    | some value => pure value
    | none => adapter "accepted transition omitted Ironwood receipt"
  let history ← match accepted.summary.history with
    | some value => pure value
    | none => adapter "accepted transition omitted history receipt"
  let pools := accepted.prepared.childPools
  let poolJson (receipt : Zcash.Primitives.Offline.NoteReceipt) (index : Zcash.Pools.Offline.PoolIndex)
      (value : Int) : Decode Json := do
    let anchors ← digestSetJson (index.anchors.insert receipt.root.toNat ())
    let nullifiers ← digestSetJson index.nullifiers
    pure (Json.mkObj [
      ("note_tree", Json.mkObj [
        ("format", receipt.format), ("frontier", bytesJson receipt.frontier),
        ("leaf_count", receipt.leafCount), ("root", digestJson receipt.root)
      ]),
      ("anchors", anchors), ("nullifiers", nullifiers), ("value_balance_zat", value)
    ])
  let parent : Zcash.Primitives.Offline.Parent := {
    id := input.blockId
    height := Zcash.Validation.Offline.height input
    time := UInt32.ofNat input.header.time
    saplingRoot := sapling.root
    orchardRoot := orchard.root
    ironwoodRoot := ironwood.root
    historyRoot := history.root
  }
  pure (Json.mkObj [
    ("parent", parentJson parent),
    ("header_context", Json.mkObj [("parents", listJson parentHeaderJson (nextHeaders input pools))]),
    ("utxos", unspentJson accepted.prepared.finalState.utxo.rows),
    ("sapling", ← poolJson sapling accepted.prepared.finalState.indices.sapling pools.sapling),
    ("orchard", ← poolJson orchard accepted.prepared.finalState.indices.orchard pools.orchard),
    ("ironwood", ← poolJson ironwood accepted.prepared.finalState.indices.ironwood pools.ironwood),
    ("chain_value_pools", Json.mkObj [
      ("transparent_zat", pools.transparent), ("sprout_zat", pools.sprout), ("sapling_zat", pools.sapling),
      ("orchard_zat", pools.orchard), ("ironwood_zat", pools.ironwood), ("deferred_zat", pools.deferred)
    ]),
    ("nsm", Json.mkObj [
      ("value_balance_zat", pools.nsm), ("reissuance_deployment_height", Zcash.Accounting.Offline.nsmReissuanceHeight)
    ]),
    ("history", Json.mkObj [
      ("format", history.format), ("cache", bytesJson history.cache), ("size", history.size),
      ("current_height", history.height.toNat), ("root", digestJson history.root)
    ])
  ])

private def acceptedJson (input : Zcash.Primitives.Offline.Input) (accepted : Zcash.Validation.Offline.Accepted) : Decode Json := do
  pure (Json.mkObj [
    ("schema_version", workerSchemaVersion), ("phase", "accepted"), ("block_id", digestJson input.blockId),
    ("height", (Zcash.Validation.Offline.height input).toNat), ("state", ← stateJson input accepted)
  ])

private def prepareReason : Zcash.Validation.Offline.Error → String
  | .unsupported => "unsupported"
  | .invalidContext => "invalidContext"
  | .historySeedMetadata => "historySeedMetadata"
  | .blockShape => "blockShape"
  | .amountRange => "amountRange"
  | .header error =>
      match error with
      | .shape => "header.shape"
      | .parentMismatch => "header.parentMismatch"
      | .missingContext => "header.missingContext"
      | .arithmetic => "header.arithmetic"
      | .work => "header.work"
      | .pow => "header.pow"
  | .snapshot error =>
      match error with
      | .invalidSnapshot => "snapshot.invalidSnapshot"
      | .missingContext => "snapshot.missingContext"
      | .missingUtxo => "snapshot.missingUtxo"
      | .invalidInput => "snapshot.invalidInput"
      | .duplicateSpend => "snapshot.duplicateSpend"
      | .invalidOrigin => "snapshot.invalidOrigin"
      | .earlySpend => "snapshot.earlySpend"
      | .sourceDomain => "snapshot.sourceDomain"
      | .amountRange => "snapshot.amountRange"
      | .outputIndex => "snapshot.outputIndex"
      | .negativeFee => "snapshot.negativeFee"
  | .state error =>
      match error with
      | .shape => "state.shape"
      | .coinbase => "state.coinbase"
      | .ordinaryInput => "state.ordinaryInput"
      | .timing => "state.timing"
      | .unknownAnchor => "state.unknownAnchor"
      | .duplicateNullifier => "state.duplicateNullifier"
      | .amountRange => "state.amountRange"
      | .transparent error => "state.transparent." ++ prepareReason (.snapshot error)

private def prepareRejectCode : Zcash.Validation.Offline.Error → Option RejectReasonCode
  | .blockShape => some .blockShape
  | .amountRange => some .amountRange
  | .header .shape => some .headerShape
  | .header .arithmetic => some .headerArithmetic
  | .header .work => some .headerWork
  | .header .pow => some .headerPow
  | .snapshot .missingUtxo => some .snapshotMissingUtxo
  | .snapshot .invalidInput => some .snapshotInvalidInput
  | .snapshot .duplicateSpend => some .snapshotDuplicateSpend
  | .snapshot .invalidOrigin => some .snapshotInvalidOrigin
  | .snapshot .earlySpend => some .snapshotEarlySpend
  | .snapshot .amountRange => some .snapshotAmountRange
  | .snapshot .outputIndex => some .snapshotOutputIndex
  | .snapshot .negativeFee => some .snapshotNegativeFee
  | .state .shape => some .stateShape
  | .state .coinbase => some .stateCoinbase
  | .state .ordinaryInput => some .stateOrdinaryInput
  | .state .timing => some .stateTiming
  | .state .unknownAnchor => some .stateUnknownAnchor
  | .state .duplicateNullifier => some .stateDuplicateNullifier
  | .state .amountRange => some .stateAmountRange
  | .state (.transparent .missingUtxo) => some .stateTransparentMissingUtxo
  | .state (.transparent .invalidInput) => some .stateTransparentInvalidInput
  | .state (.transparent .duplicateSpend) => some .stateTransparentDuplicateSpend
  | .state (.transparent .invalidOrigin) => some .stateTransparentInvalidOrigin
  | .state (.transparent .earlySpend) => some .stateTransparentEarlySpend
  | .state (.transparent .amountRange) => some .stateTransparentAmountRange
  | .state (.transparent .outputIndex) => some .stateTransparentOutputIndex
  | .state (.transparent .negativeFee) => some .stateTransparentNegativeFee
  | _ => none

private def finalReason : Zcash.Validation.Offline.FinalError → String
  | .missingResult => "missingResult"
  | .unexpectedResult => "unexpectedResult"
  | .invalidResult => "invalidResult"
  | .invalidCommitment => "invalidCommitment"
  | .incompleteWork => "incompleteWork"
  | .sigopsLimit => "sigopsLimit"

private def finalRejectCode : Zcash.Validation.Offline.FinalError → Option RejectReasonCode
  | .invalidCommitment => some .invalidCommitment
  | .sigopsLimit => some .sigopsLimit
  | _ => none

private def response (phase : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("schema_version", workerSchemaVersion) :: ("phase", phase) :: fields)

private def rejectedJson (stage : String) (code : RejectReasonCode) : Json :=
  response "rejected" [("stage", stage), ("reason_code", code.jsonName)]

private def decodeFailureJson (failure : DecodeFailure) : Json :=
  match failure with
  | .adapter reason => response "adapter_failure" [("reason", reason)]
  | .unsupported reason => response "unsupported_profile_or_era" [("reason", reason)]
  | .context reason => response "incomplete_context" [("reason", reason)]

private def prepareFailureJson (error : Zcash.Validation.Offline.Error) : Json :=
  match prepareRejectCode error with
  | some code => rejectedJson "lean_prepare" code
  | none =>
      match error with
      | .unsupported => response "unsupported_profile_or_era" [("reason", prepareReason error)]
      | .invalidContext | .historySeedMetadata |
        .header .parentMismatch | .header .missingContext |
        .snapshot .missingContext | .snapshot .invalidSnapshot | .snapshot .sourceDomain |
        .state (.transparent .sourceDomain) | .state (.transparent .missingContext) |
        .state (.transparent .invalidSnapshot) =>
          response "incomplete_context" [("reason", prepareReason error)]
      | _ => response "adapter_failure" [("reason", prepareReason error)]

private def finalizeFailureJson (error : Zcash.Validation.Offline.FinalError) : Json :=
  match finalRejectCode error with
  | some code => rejectedJson "lean_finalize" code
  | none => response "adapter_failure" [("stage", "lean_finalize"), ("reason", finalReason error)]

private inductive Request where
  | prepare (input : Zcash.Primitives.Offline.Input)
  | finalize (results : List Zcash.Primitives.Offline.Receipt)

private def decodeRequest (json : Json) : Decode Request := do
  let object ← json.getObj?.mapError (fun _ => .adapter "request must be an object")
  let commandJson ← required object "command"
  let command ← string commandJson
  match command with
  | "prepare" =>
      let object ← exactObject ["schema_version", "command", "input", "received_at"] json
      let schema ← u32 (← required object "schema_version")
      if schema.toNat != workerSchemaVersion then adapter "unsupported transport schema"
      let receivedAt ← u64Nat (← required object "received_at")
      .prepare <$> decodePrimitiveInput (← required object "input") receivedAt
  | "finalize" =>
      let object ← exactObject ["schema_version", "command", "results"] json
      let schema ← u32 (← required object "schema_version")
      if schema.toNat != workerSchemaVersion then adapter "unsupported transport schema"
      .finalize <$> values decodeResult (← required object "results")
  | _ => adapter "unknown worker command"

structure Pending where
  input : Zcash.Primitives.Offline.Input
  certified : Zcash.Validation.Offline.PreparedCertificate input

/-- Decode one LF-free transport body. The worker removes and validates the
terminator before this pure boundary is entered. -/
private def decodeLine (body : String) : Decode Request := do
  if ¬ FrameBodyWithinLimit body.utf8ByteSize then adapter "frame exceeds operational limit"
  let json ← Json.parse body |>.mapError (fun _ => .adapter "malformed JSON")
  decodeRequest json

def adapterFailureJson (reason : String) : Json := decodeFailureJson (.adapter reason)

/-- The pending value retains the exact input and its already-computed semantic
certificate. No unproved plan supplied by the host enters finalization. -/
def prepareLine (line : String) : Except (Json × UInt8) (Pending × Json) := do
  let request ← (decodeLine line).mapError (fun failure => (decodeFailureJson failure, 2))
  match request with
  | .finalize _ => .error (adapterFailureJson "finalize arrived before prepare", 2)
  | .prepare input =>
      let certified ← (Zcash.Validation.Offline.prepareCertified input).mapError
        (fun error => (prepareFailureJson error, 0))
      let json ← (preparedJson input certified).mapError (fun failure => (decodeFailureJson failure, 2))
      pure ({ input, certified }, json)

def finalizeLine (pending : Pending) (line : String) : Json × UInt8 :=
  match decodeLine line with
  | .error failure => (decodeFailureJson failure, 2)
  | .ok (.prepare _) => (adapterFailureJson "second request is not finalize", 2)
  | .ok (.finalize results) =>
      match Zcash.Validation.Offline.finalize pending.input pending.certified results with
      | .error error =>
          let code : UInt8 := match error with
            | .missingResult | .unexpectedResult | .invalidResult | .incompleteWork => 2
            | _ => 0
          (finalizeFailureJson error, code)
      | .ok accepted =>
          match acceptedJson pending.input accepted with
          | .error failure => (decodeFailureJson failure, 2)
          | .ok json => (json, 0)

end Zcash.Runtime.Offline.Protocol
