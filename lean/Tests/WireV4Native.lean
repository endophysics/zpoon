module

import Tests.WireSproutNative
import Zcash.Validation.Historical.SupportedBlockProjectionExec
meta import Tests.WireSproutNative
meta import Zcash.Validation.Historical.SupportedBlockProjectionExec

namespace Tests.WireV4Native

open Lean Zcash.Types
open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Runtime.Historical.Protocol (decodeBlockProjection hexOfBytes)
open Zcash.Validation.Historical.BlockProjection (Digests)
open Zcash.Transaction.JoinSplitAuthorization (AuthorizationView)
open Tests.WireSproutNative

abbrev Block := Zcash.Primitives.Historical.Block
abbrev Transaction := Zcash.Validation.Historical.Transaction
abbrev SupportedBlockView := Zcash.Block.Supported.View
abbrev SupportedTransactionView := Zcash.Transaction.Supported.View
abbrev V4View := Zcash.Transaction.V4.View
abbrev SpendView := Zcash.Pools.Sapling.WireV4.Spend.View
abbrev OutputView := Zcash.Pools.Sapling.WireV4.Output.View
abbrev JoinSplitView := Zcash.Pools.Sprout.Groth16Wire.View

private def supportedFormat : Format SupportedBlockView SupportedTransactionView where
  decodeExact digests cursor :=
    (Zcash.Validation.Historical.SupportedBlockProjection.decodeExact digests cursor).mapError reprStr
  check digests cursor native :=
    (Zcash.Validation.Historical.SupportedBlockProjection.check digests cursor native).mapError fun
      | .nativeMismatch => .nativeMismatch
      | error => .parse (reprStr error)
  headerSpan view := view.header.span
  countSpan view := view.countSpan
  transactions view := view.transactions
  span := Zcash.Transaction.Supported.View.span
  version := Zcash.Transaction.Supported.View.version
  inputs := Zcash.Transaction.Supported.View.inputs
  outputs := Zcash.Transaction.Supported.View.outputs
  joinSplits _ := none
  authorization _ := none

private def field (json : Json) (name : String) : Except String Json := json.getObjVal? name

private def requireString (json : Json) : Except String Unit := do
  let _ ← json.getStr?
  pure ()

private def requireNat (json : Json) : Except String Unit := do
  let _ ← json.getNat?
  pure ()

private def requireInt (json : Json) : Except String Unit := do
  let _ ← json.getInt?
  pure ()

private def requireBool (json : Json) : Except String Unit := do
  let _ ← json.getBool?
  pure ()

private def spanJson (span : Span) : Json := toJson [span.start, span.stop]

private def hashObservation (bytes : ByteArray) (span : Span) (hash : Hash32) : Json :=
  Json.mkObj [
    ("wireHex", toJson (hexOfBytes (span.extract bytes))),
    ("bytes", toJson span.length),
    ("displayHex", toJson (Hash32.displayHex hash))]

private def bytesObservation (bytes : ByteArray) (span : Span) : Json :=
  Json.mkObj [("wireHex", toJson (hexOfBytes (span.extract bytes))), ("bytes", toJson span.length)]

private def wordObservation (bytes : ByteArray) (value : UInt32) (span : Span) : Json :=
  Json.mkObj [("value", toJson value.toNat), ("wireHex", toJson (hexOfBytes (span.extract bytes)))]

private def amountObservation (bytes : ByteArray) (span : Span) (word : UInt64) (native : Int) : Json :=
  Json.mkObj [
    ("wireHex", toJson (hexOfBytes (span.extract bytes))),
    ("bytes", toJson span.length),
    ("sourceUnsigned", toJson word.toNat),
    ("nativeCAmount", toJson native)]

private def spendJson (bytes : ByteArray) (index : Nat) (spend : SpendView) : Json :=
  let start := spend.span.start
  let span (left right : Nat) : Span := ⟨start + left, start + right⟩
  Json.mkObj [
    ("index", toJson index),
    ("wireHex", toJson (hexOfBytes (spend.span.extract bytes))),
    ("wireSize", toJson spend.span.length),
    ("cv", hashObservation bytes (span 0 32) spend.cv),
    ("anchor", hashObservation bytes (span 32 64) spend.anchor),
    ("nullifier", hashObservation bytes (span 64 96) spend.nullifier),
    ("rk", hashObservation bytes (span 96 128) spend.rk),
    ("proof", bytesObservation bytes spend.proofSpan),
    ("spendAuthSig", bytesObservation bytes spend.spendAuthSigSpan)]

private def outputJson (bytes : ByteArray) (index : Nat) (output : OutputView) : Json :=
  let start := output.span.start
  let span (left right : Nat) : Span := ⟨start + left, start + right⟩
  Json.mkObj [
    ("index", toJson index),
    ("wireHex", toJson (hexOfBytes (output.span.extract bytes))),
    ("wireSize", toJson output.span.length),
    ("cv", hashObservation bytes (span 0 32) output.cv),
    ("cmu", hashObservation bytes (span 32 64) output.cmu),
    ("ephemeralKey", hashObservation bytes (span 64 96) output.ephemeralKey),
    ("encryptedCiphertext", bytesObservation bytes output.encCiphertextSpan),
    ("outCiphertext", bytesObservation bytes output.outCiphertextSpan),
    ("proof", bytesObservation bytes output.proofSpan)]

private def joinSplitJson (bytes : ByteArray) (index : Nat) (joinSplit : JoinSplitView) : Json :=
  let start := joinSplit.span.start
  let span (left right : Nat) : Span := ⟨start + left, start + right⟩
  let native := Zcash.Pools.Sprout.Groth16Wire.nativeFields joinSplit
  Json.mkObj [
    ("index", toJson index),
    ("wireHex", toJson (hexOfBytes (joinSplit.span.extract bytes))),
    ("wireSize", toJson joinSplit.span.length),
    ("vpubOld", amountObservation bytes (span 0 8) joinSplit.vpubOld native.vpubOld),
    ("vpubNew", amountObservation bytes (span 8 16) joinSplit.vpubNew native.vpubNew),
    ("anchor", hashObservation bytes (span 16 48) joinSplit.anchor),
    ("nullifiers", toJson [hashObservation bytes (span 48 80) joinSplit.nullifiers.1,
      hashObservation bytes (span 80 112) joinSplit.nullifiers.2]),
    ("commitments", toJson [hashObservation bytes (span 112 144) joinSplit.commitments.1,
      hashObservation bytes (span 144 176) joinSplit.commitments.2]),
    ("ephemeralKey", hashObservation bytes (span 176 208) joinSplit.ephemeralKey),
    ("randomSeed", hashObservation bytes (span 208 240) joinSplit.randomSeed),
    ("macs", toJson [hashObservation bytes (span 240 272) joinSplit.macs.1,
      hashObservation bytes (span 272 304) joinSplit.macs.2]),
    ("proof", bytesObservation bytes joinSplit.proofSpan),
    ("ciphertexts", toJson [bytesObservation bytes joinSplit.firstCiphertextSpan,
      bytesObservation bytes joinSplit.secondCiphertextSpan])]

private def authorizationJson (bytes : ByteArray) (authorization : Option AuthorizationView) : Json :=
  match authorization with
  | none => Json.mkObj [("present", toJson false), ("publicKey", Json.null), ("signatureWireHex", Json.null)]
  | some authorization =>
    let key := authorization.publicKey.extract bytes
    let keyJson := match Hash32.ofWireBytes key with
      | some hash => hashObservation bytes authorization.publicKey hash
      | none => Json.null
    Json.mkObj [
      ("present", toJson true),
      ("publicKey", keyJson),
      ("signatureWireHex", toJson (hexOfBytes (authorization.signature.extract bytes)))]

private def spendJsons (bytes : ByteArray) : Nat → List SpendView → List Json
  | _, [] => []
  | index, spend :: spends => spendJson bytes index spend :: spendJsons bytes (index + 1) spends

private def outputJsons (bytes : ByteArray) : Nat → List OutputView → List Json
  | _, [] => []
  | index, output :: outputs => outputJson bytes index output :: outputJsons bytes (index + 1) outputs

private def joinSplitJsons (bytes : ByteArray) : Nat → List JoinSplitView → List Json
  | _, [] => []
  | index, joinSplit :: joinSplits =>
    joinSplitJson bytes index joinSplit :: joinSplitJsons bytes (index + 1) joinSplits

private def rawSaplingJson (bytes : ByteArray) (txIndex : Nat) (view : V4View)
    (transaction : Transaction) : Json :=
  let span := view.span
  let version := view.version
  let lockSpan : Span := ⟨view.expiryStart - 4, view.expiryStart⟩
  Json.mkObj [
    ("txIndex", toJson txIndex),
    ("version", Json.mkObj [
      ("rawWord", toJson version.original.toNat),
      ("rawWordWireHex", toJson (hexOfBytes (bytes.extract span.start (span.start + 4)))),
      ("unflaggedVersion", toJson version.raw),
      ("overwintered", toJson version.overwintered)]),
    ("groupId", wordObservation bytes view.groupId view.groupSpan),
    ("expiryHeight", wordObservation bytes view.expiryHeight view.expirySpan),
    ("lockTime", wordObservation bytes view.lockTime lockSpan),
    ("saplingBalance", toJson view.saplingBalance),
    ("balanceBytes", toJson (hexOfBytes (view.balanceSpan.extract bytes))),
    ("transparentInputsCount", toJson view.inputs.length),
    ("transparentOutputsCount", toJson view.outputs.length),
    ("spends", toJson (spendJsons bytes 0 view.spends)),
    ("outputs", toJson (outputJsons bytes 0 view.saplingOutputs)),
    ("joinSplits", toJson (joinSplitJsons bytes 0 view.joinSplits)),
    ("authorization", authorizationJson bytes view.authorization),
    ("bindingSig", toJson (view.bindingSig.map fun signature => hexOfBytes (signature.extract bytes))),
    ("serialized", Json.mkObj [
      ("rawHex", toJson (hexOfBytes (span.extract bytes))),
      ("rawSize", toJson span.length),
      ("transactionHashDisplay", toJson (Hash32.displayHex transaction.hash))]),
    ("rawSize", toJson span.length)]

private def rawSaplingEntries (bytes : ByteArray) (views : List SupportedTransactionView)
    (transactions : List Transaction) : Except String Json := do
  let rec go (index : Nat) (views : List SupportedTransactionView) (transactions : List Transaction)
      (reversed : List Json) : Except String (List Json) :=
    match views, transactions with
    | [], [] => pure reversed.reverse
    | .v4 view :: views, transaction :: transactions =>
      go (index + 1) views transactions (rawSaplingJson bytes index view transaction :: reversed)
    | _ :: views, _ :: transactions => go (index + 1) views transactions reversed
    | _, _ => throw "framing and projected transaction cardinalities differ"
  pure (Json.arr (← go 0 views transactions []).toArray)

private def checkHashObservation (json : Json) : Except String Unit := do
  requireString (← field json "wireHex")
  requireNat (← field json "bytes")
  requireString (← field json "displayHex")

private def checkBytesObservation (json : Json) : Except String Unit := do
  requireString (← field json "wireHex")
  requireNat (← field json "bytes")

private def checkAmountObservation (json : Json) : Except String Unit := do
  checkBytesObservation json
  requireNat (← field json "sourceUnsigned")
  requireInt (← field json "nativeCAmount")

private def checkPair (json : Json) (check : Json → Except String Unit) : Except String Unit := do
  let entries ← json.getArr?
  if entries.size != 2 then throw "expected exactly two fields"
  check entries[0]!
  check entries[1]!

private def checkSpend (json : Json) : Except String Unit := do
  requireNat (← field json "index")
  requireString (← field json "wireHex")
  requireNat (← field json "wireSize")
  for key in ["cv", "anchor", "nullifier", "rk"] do checkHashObservation (← field json key)
  checkBytesObservation (← field json "proof")
  checkBytesObservation (← field json "spendAuthSig")

private def checkOutput (json : Json) : Except String Unit := do
  requireNat (← field json "index")
  requireString (← field json "wireHex")
  requireNat (← field json "wireSize")
  for key in ["cv", "cmu", "ephemeralKey"] do checkHashObservation (← field json key)
  for key in ["encryptedCiphertext", "outCiphertext", "proof"] do checkBytesObservation (← field json key)

private def checkJoinSplit (json : Json) : Except String Unit := do
  requireNat (← field json "index")
  requireString (← field json "wireHex")
  requireNat (← field json "wireSize")
  checkAmountObservation (← field json "vpubOld")
  checkAmountObservation (← field json "vpubNew")
  checkHashObservation (← field json "anchor")
  checkPair (← field json "nullifiers") checkHashObservation
  checkPair (← field json "commitments") checkHashObservation
  checkHashObservation (← field json "ephemeralKey")
  checkHashObservation (← field json "randomSeed")
  checkPair (← field json "macs") checkHashObservation
  checkBytesObservation (← field json "proof")
  checkPair (← field json "ciphertexts") checkBytesObservation

private def checkAuthorization (json : Json) : Except String Unit := do
  requireBool (← field json "present")
  match ← field json "publicKey" with
  | .null => pure ()
  | key => checkHashObservation key
  match ← field json "signatureWireHex" with
  | .null => pure ()
  | signature => requireString signature

private def decodeRawSaplingTransactions (json : Json) : Except String Json := do
  let entries ← json.getArr?
  for entry in entries do
    requireNat (← field entry "txIndex")
    let version ← field entry "version"
    requireNat (← field version "rawWord")
    requireString (← field version "rawWordWireHex")
    requireNat (← field version "unflaggedVersion")
    requireBool (← field version "overwintered")
    for key in ["groupId", "expiryHeight", "lockTime"] do
      let word ← field entry key
      requireNat (← field word "value")
      requireString (← field word "wireHex")
    requireInt (← field entry "saplingBalance")
    requireString (← field entry "balanceBytes")
    requireNat (← field entry "transparentInputsCount")
    requireNat (← field entry "transparentOutputsCount")
    let spends ← (← field entry "spends").getArr?
    for item in spends do checkSpend item
    let outputs ← (← field entry "outputs").getArr?
    for item in outputs do checkOutput item
    let joinSplits ← (← field entry "joinSplits").getArr?
    for item in joinSplits do checkJoinSplit item
    checkAuthorization (← field entry "authorization")
    match ← field entry "bindingSig" with
    | .null => pure ()
    | binding => requireString binding
    let serialized ← field entry "serialized"
    requireString (← field serialized "rawHex")
    requireNat (← field serialized "rawSize")
    requireString (← field serialized "transactionHashDisplay")
    requireNat (← field entry "rawSize")
  pure (Json.arr entries)

private def blockPostCheck (view : SupportedBlockView) : Json :=
  Json.mkObj [
    ("headerSpan", spanJson view.header.span),
    ("countSpan", spanJson view.countSpan),
    ("transactionSpans", toJson (view.transactions.map fun tx => spanJson tx.span))]

private def spendPost (spend : SpendView) : Json :=
  let start := spend.span.start
  let span (left right : Nat) : Json := toJson [start + left, start + right]
  Json.mkObj [
    ("span", span 0 384),
    ("fields", Json.mkObj [
      ("cv", span 0 32), ("anchor", span 32 64), ("nullifier", span 64 96), ("rk", span 96 128),
      ("proof", span 128 320), ("spendAuthSig", span 320 384)])]

private def outputPost (output : OutputView) : Json :=
  let start := output.span.start
  let span (left right : Nat) : Json := toJson [start + left, start + right]
  Json.mkObj [
    ("span", span 0 948),
    ("fields", Json.mkObj [
      ("cv", span 0 32), ("cmu", span 32 64), ("ephemeralKey", span 64 96),
      ("encryptedCiphertext", span 96 676), ("outCiphertext", span 676 756), ("proof", span 756 948)])]

private def joinSplitPost (joinSplit : JoinSplitView) : Json :=
  let start := joinSplit.span.start
  let span (left right : Nat) : Json := toJson [start + left, start + right]
  Json.mkObj [
    ("span", span 0 1698),
    ("fields", Json.mkObj [
      ("vpubOld", span 0 8), ("vpubNew", span 8 16), ("anchor", span 16 48),
      ("nullifiers", toJson [span 48 80, span 80 112]),
      ("commitments", toJson [span 112 144, span 144 176]),
      ("ephemeralKey", span 176 208), ("randomSeed", span 208 240),
      ("macs", toJson [span 240 272, span 272 304]),
      ("proof", span 304 496), ("ciphertexts", toJson [span 496 1097, span 1097 1698])])]

private def transactionPostCheck (index : Nat) : SupportedTransactionView → Except String Json
  | .v4 view =>
    let authorization := view.authorization.map fun auth => spanJson ⟨auth.publicKey.start, auth.signature.stop⟩
    pure (Json.mkObj [
      ("index", toJson index),
      ("span", spanJson view.span),
      ("groupSpan", spanJson view.groupSpan),
      ("inputSpans", toJson (view.inputs.map fun input => spanJson input.scriptSig)),
      ("outputSpans", toJson (view.outputs.map fun output => spanJson output.scriptPubKey)),
      ("lockSpan", spanJson ⟨view.expiryStart - 4, view.expiryStart⟩),
      ("expirySpan", spanJson view.expirySpan),
      ("balanceSpan", spanJson view.balanceSpan),
      ("spendSpans", toJson (view.spends.map spendPost)),
      ("saplingOutputSpans", toJson (view.saplingOutputs.map outputPost)),
      ("joinSplitSpans", toJson (view.joinSplits.map joinSplitPost)),
      ("authorizationSpan", toJson authorization),
      ("bindingSigSpan", toJson (view.bindingSig.map spanJson))])
  | _ => throw "focused transaction is not V4"

private def checkSpans (view : SupportedBlockView) (postChecks : Json) : Except String Bool := do
  let block ← field postChecks "block"
  let transaction ← field postChecks "transaction"
  let index ← (← field transaction "index").getNat?
  let some actual := view.transactions[index]? | throw "focused transaction index is outside the frame"
  pure (block == blockPostCheck view && transaction == (← transactionPostCheck index actual))

private def expectFrame (bytes : ByteArray) (request : Json) (expected : Block) : Except String Unit := do
  let frame ← field request "frame"
  let expectedBytes ← (← field frame "bytes").getNat?
  unless expectedBytes == bytes.size do throw "FRAME size does not equal request.frame.bytes"
  let sha256 ← (← field frame "sha256").getStr?
  let some hash := Hash32.ofDisplayHex sha256 | throw "frame SHA-256 is not a display hash"
  unless hash == expected.rawSha256 do throw "frame SHA-256 differs from expected block raw digest"

private def confirmsDigestMismatch (cursor : Cursor) (expected : Block) (altered : DigestDomains)
    (identifier : String) : Except String String := do
  match supportedFormat.decodeExact (makeDigests altered) cursor with
  | .ok (derived, _) =>
    if derived == expected then throw s!"{identifier}: altered digest domain did not affect projection"
    else pure identifier
  | .error error => throw s!"{identifier}: digest callbacks prevented normative parsing: {error}"

private def checkNegative (cursor : Cursor) (view : SupportedBlockView) (expected : Block) (actualRaw : Json)
    (domains : DigestDomains) (item : Json) : Except String String := do
  let identifier ← (← field item "id").getStr?
  let kind ← (← field item "kind").getStr?
  let outcome ← (← field item "expectedOutcome").getStr?
  let record ← field item "record"
  match kind, outcome with
  | "full-projection-disagreement", "nativeMismatch" =>
    let supplied ← decodeBlockProjection record |>.mapError fun | .malformed why => s!"{identifier}: malformed typed record {why}"
    match supportedFormat.check (makeDigests domains) cursor supplied with
    | .error .nativeMismatch => pure identifier
    | .ok _ => throw s!"{identifier}: altered typed record was accepted"
    | .error error => throw s!"{identifier}: unexpected typed-record failure {reprStr error}"
  | "raw-observation-disagreement", "nativeMismatch" =>
    let supplied ← decodeRawSaplingTransactions record |>.mapError fun why => s!"{identifier}: malformed raw DTO: {why}"
    if actualRaw == supplied then throw s!"{identifier}: altered raw observation was accepted"
    else pure identifier
  | "digest-domain-transaction", "digestDomainMismatch" =>
    let entries ← record.getArr?
    let altered ← entries.toList.mapM decodeDigestExpectation
    if altered == domains.transactions then throw s!"{identifier}: digest domain was not altered"
    if (supportedFormat.transactions view).length == altered.length &&
        (((supportedFormat.transactions view).zip altered).all fun (tx, domain) =>
          digestMatches cursor.bytes (supportedFormat.span tx) domain) then
      throw s!"{identifier}: altered digest preimage still binds every framed transaction"
    confirmsDigestMismatch cursor expected { domains with transactions := altered } identifier
  | "digest-domain-block", "digestDomainMismatch"
  | "digest-domain-header", "digestDomainMismatch" =>
    let altered ← decodeDigestExpectation record
    let span := if kind == "digest-domain-block" then ⟨0, cursor.bytes.size⟩ else supportedFormat.headerSpan view
    if digestMatches cursor.bytes span altered then throw s!"{identifier}: preimage still matches the exact domain"
    let changed := if kind == "digest-domain-block" then { domains with rawBlock := altered }
      else { domains with header := altered }
    confirmsDigestMismatch cursor expected changed identifier
  | "post-check-transaction-extent", "postChecksMismatch" =>
    if ← checkSpans view record then throw s!"{identifier}: altered extent was accepted"
    else pure identifier
  | _, _ => throw s!"{identifier}: unrecognized negative-record stage"

private def compare (bytes : ByteArray) (request : Json) : Except String Json := do
  let caseInfo ← field request "case"
  let caseId ← (← field caseInfo "id").getStr?
  let expectedJson ← field request "expected"
  let expected ← decodeBlockProjection (← field expectedJson "block") |>.mapError fun
    | .malformed why => s!"expected projection DTO: {why}"
  expectFrame bytes request expected
  let cursor : Cursor := ⟨bytes, 0, bytes.size⟩
  let preliminary ← field request "postChecks"
  let domains ← decodeDigestDomains (← field preliminary "digestDomains")
  let (actual, view) ← supportedFormat.decodeExact (makeDigests domains) cursor
  unless ← checkSpans view preliminary do throw "framed source spans disagree"
  checkDigestDomains supportedFormat bytes view domains
  unless actual == expected do throw "Lean-derived block differs from independent typed expectation"
  let native ← field request "native"
  let observed ← decodeBlockProjection (← field native "block") |>.mapError fun
    | .malformed why => s!"native projection DTO: {why}"
  match supportedFormat.check (makeDigests domains) cursor observed with
  | .ok checked => unless checked == expected do throw "native check did not return the Lean-derived record"
  | .error .nativeMismatch => throw "native typed record differs from Lean projection"
  | .error error => throw s!"pinned native projection was refused: {reprStr error}"
  let actualRaw ← rawSaplingEntries bytes view.transactions actual.transactions
  let expectedRaw ← decodeRawSaplingTransactions (← field expectedJson "rawSaplingTransactions")
  let nativeRaw ← decodeRawSaplingTransactions (← field native "rawSaplingTransactions")
  unless actualRaw == expectedRaw do throw "Lean raw Sapling observation differs from independent DTO"
  unless nativeRaw == expectedRaw do throw "native raw Sapling observation differs from independent DTO"
  let negatives ← (← field request "negativeRecords").getArr?
  let refused ← negatives.toList.mapM (checkNegative cursor view expected actualRaw domains)
  pure (Json.mkObj [
    ("caseId", toJson caseId),
    ("blockAgreed", toJson true),
    ("rawSaplingAgreed", toJson true),
    ("postChecksAgreed", toJson true),
    ("negativeRecordsRefused", toJson refused)])

def run (args : List String) : IO UInt32 := do
  match args with
  | [raw, request] =>
    let bytes ← IO.FS.readBinFile raw
    let text ← IO.FS.readFile request
    match Json.parse text >>= compare bytes with
    | .ok receipt => IO.println receipt.compress; return 0
    | .error message => IO.eprintln message; return 1
  | _ => IO.eprintln "historical_v4_probe FRAME EXPECTATIONS"; return 2

end Tests.WireV4Native

public def main := Tests.WireV4Native.run
