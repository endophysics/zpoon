import Zcash.Block.Legacy.Exec
import Zcash.Runtime.Historical.Protocol
import Zcash.Validation.Historical.LegacyBlockProjectionExec

namespace Tests.WireEffectiveV2Native

open Lean Zcash.Types
open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Runtime.Historical.Protocol (decodeBlockProjection hexOfBytes)
open Zcash.Validation.Historical.BlockProjection
open Zcash.Validation.Historical.LegacyBlockProjection

private def decodeSpan (json : Json) : Except String (Nat × Nat) := do
  let values ← json.getArr?
  if values.size != 2 then throw "span must have two endpoints"
  pure (← values[0]!.getNat?, ← values[1]!.getNat?)

private def spanJson (span : Span) : Json := toJson [span.start, span.stop]

private def spanMatches (span : Span) (expected : Nat × Nat) : Bool :=
  span.start == expected.1 && span.stop == expected.2

private def hexDigit (char : Char) : Option Nat :=
  match char with
  | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3 | '4' => some 4
  | '5' => some 5 | '6' => some 6 | '7' => some 7 | '8' => some 8 | '9' => some 9
  | 'a' => some 10 | 'b' => some 11 | 'c' => some 12 | 'd' => some 13 | 'e' => some 14
  | 'f' => some 15 | _ => none

private def hexBytesGo : List Char → ByteArray → Except String ByteArray
  | [], out => pure out
  | high :: low :: rest, out =>
    match hexDigit high, hexDigit low with
    | some high, some low => hexBytesGo rest (out.push (UInt8.ofNat (16 * high + low)))
    | _, _ => throw "hex must be lowercase"
  | _, _ => throw "hex has odd length"

private def decodeHex (json : Json) : Except String ByteArray := do
  let text ← json.getStr?
  hexBytesGo text.toList ByteArray.empty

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

private def field (json : Json) (name : String) : Except String Json :=
  json.getObjVal? name

private def hashObservation (bytes : ByteArray) (span : Span) (hash : Hash32) : Json :=
  Json.mkObj [
    ("wireHex", toJson (hexOfBytes (span.extract bytes))),
    ("bytes", toJson span.length),
    ("displayHex", toJson (Hash32.displayHex hash))]

private def amountObservation (bytes : ByteArray) (span : Span) (word : UInt64) (native : Int) : Json :=
  Json.mkObj [
    ("wireHex", toJson (hexOfBytes (span.extract bytes))),
    ("bytes", toJson span.length),
    ("sourceUnsigned", toJson word.toNat),
    ("nativeCAmount", toJson native)]

private def joinSplitJson (bytes : ByteArray) (index : Nat) (joinSplit : Zcash.Pools.Sprout.Wire.View) : Json :=
  let start := joinSplit.span.start
  let span (startOffset stopOffset : Nat) : Span := ⟨start + startOffset, start + stopOffset⟩
  let native := Zcash.Pools.Sprout.Wire.nativeFields joinSplit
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
    ("proof", Json.mkObj [
      ("wireHex", toJson (hexOfBytes (joinSplit.proofSpan.extract bytes))),
      ("bytes", toJson joinSplit.proofSpan.length)]),
    ("ciphertexts", toJson [
      Json.mkObj [("wireHex", toJson (hexOfBytes (joinSplit.firstCiphertextSpan.extract bytes))),
        ("bytes", toJson joinSplit.firstCiphertextSpan.length)],
      Json.mkObj [("wireHex", toJson (hexOfBytes (joinSplit.secondCiphertextSpan.extract bytes))),
        ("bytes", toJson joinSplit.secondCiphertextSpan.length)]])]

private def joinSplitJsons (bytes : ByteArray) : Nat → List Zcash.Pools.Sprout.Wire.View → List Json
  | _, [] => []
  | index, joinSplit :: joinSplits => joinSplitJson bytes index joinSplit :: joinSplitJsons bytes (index + 1) joinSplits

private def authorizationJson (bytes : ByteArray)
    (authorization : Option Zcash.Transaction.JoinSplitAuthorization.AuthorizationView) : Json :=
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

private def rawSproutJson (bytes : ByteArray) (txIndex : Nat)
    (view : Zcash.Transaction.EffectiveV2.View) (transaction : Zcash.Validation.Historical.Transaction) : Json :=
  Json.mkObj [
    ("txIndex", toJson txIndex),
    ("version", Json.mkObj [
      ("rawWord", toJson view.version.original.toNat),
      ("rawWordWireHex", toJson (hexOfBytes (bytes.extract view.span.start (view.span.start + 4)))),
      ("unflaggedVersion", toJson view.version.raw),
      ("overwintered", toJson view.version.overwintered)]),
    ("nativeSerialized", Json.mkObj [
      ("rawHex", toJson (hexOfBytes (view.span.extract bytes))),
      ("rawSize", toJson view.span.length),
      ("transactionHashDisplay", toJson (Hash32.displayHex transaction.hash))]),
    ("joinSplits", toJson (joinSplitJsons bytes 0 view.joinSplits)),
    ("authorization", authorizationJson bytes view.authorization)]

private def rawSproutEntries (bytes : ByteArray) (views : List Zcash.Transaction.Legacy.View)
    (transactions : List Zcash.Validation.Historical.Transaction) : Except String (List Json) :=
  let rec go (index : Nat) (views : List Zcash.Transaction.Legacy.View)
      (transactions : List Zcash.Validation.Historical.Transaction) (reversed : List Json) :
      Except String (List Json) :=
    match views, transactions with
    | [], [] => pure reversed.reverse
    | .v1 _ :: views, _ :: transactions => go (index + 1) views transactions reversed
    | .effectiveV2 view :: views, transaction :: transactions =>
      go (index + 1) views transactions (rawSproutJson bytes index view transaction :: reversed)
    | _, _ => throw "framing and projected transaction cardinalities differ"
  go 0 views transactions []

private def checkHashObservation (json : Json) : Except String Unit := do
  requireString (← field json "wireHex")
  requireNat (← field json "bytes")
  requireString (← field json "displayHex")

private def checkAmountObservation (json : Json) : Except String Unit := do
  requireString (← field json "wireHex")
  requireNat (← field json "bytes")
  requireNat (← field json "sourceUnsigned")
  requireInt (← field json "nativeCAmount")

private def checkPair (json : Json) (check : Json → Except String Unit) : Except String Unit := do
  let entries ← json.getArr?
  if entries.size != 2 then throw "expected exactly two fields"
  check entries[0]!
  check entries[1]!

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
  let proof ← field json "proof"
  requireString (← field proof "wireHex")
  requireNat (← field proof "bytes")
  checkPair (← field json "ciphertexts") fun ciphertext => do
    requireString (← field ciphertext "wireHex")
    requireNat (← field ciphertext "bytes")

private def checkAuthorization (json : Json) : Except String Unit := do
  requireBool (← field json "present")
  match ← field json "publicKey" with
  | .null => pure ()
  | publicKey => checkHashObservation publicKey
  match ← field json "signatureWireHex" with
  | .null => pure ()
  | signature => requireString signature

private structure RawSproutTransactions where
  entries : List Json

private def decodeRawSproutTransactions (json : Json) : Except String RawSproutTransactions := do
  let entries ← json.getArr?
  let entries := entries.toList
  for entry in entries do
    requireNat (← field entry "txIndex")
    let version ← field entry "version"
    requireNat (← field version "rawWord")
    requireString (← field version "rawWordWireHex")
    requireNat (← field version "unflaggedVersion")
    requireBool (← field version "overwintered")
    let serialized ← field entry "nativeSerialized"
    requireString (← field serialized "rawHex")
    requireNat (← field serialized "rawSize")
    requireString (← field serialized "transactionHashDisplay")
    let joinSplits ← (← field entry "joinSplits").getArr?
    for joinSplit in joinSplits do checkJoinSplit joinSplit
    checkAuthorization (← field entry "authorization")
  pure ⟨entries⟩

private def rawSproutTransactionsJson (records : RawSproutTransactions) : Json :=
  Json.arr records.entries.toArray

private structure DigestExpectation where
  algorithm : String
  span : Nat × Nat
  digest : Hash32
  preimage : ByteArray
  deriving DecidableEq

private def decodeDigestExpectation (json : Json) : Except String DigestExpectation := do
  let algorithm ← (← field json "algorithm").getStr?
  if algorithm.isEmpty then throw "empty digest algorithm"
  let span ← decodeSpan (← field json "span")
  let text ← (← field json "digest").getStr?
  let some digest := Hash32.ofDisplayHex text | throw "invalid digest display hex"
  let preimage ← decodeHex (← field json "preimageHex")
  pure ⟨algorithm, span, digest, preimage⟩

private structure DigestDomains where
  rawBlock : DigestExpectation
  header : DigestExpectation
  transactions : List DigestExpectation
  deriving DecidableEq

private def decodeDigestDomains (json : Json) : Except String DigestDomains := do
  let transactions ← (← field json "transactions").getArr?
  pure {
    rawBlock := ← decodeDigestExpectation (← field json "rawBlock")
    header := ← decodeDigestExpectation (← field json "header")
    transactions := ← transactions.toList.mapM decodeDigestExpectation }

private def digestMatches (bytes : ByteArray) (expectation : DigestExpectation) : Bool :=
  expectation.preimage == bytes.extract expectation.span.1 expectation.span.2

private def transactionDomainsMatch (bytes : ByteArray) (domains : List DigestExpectation) : Bool :=
  domains.all (digestMatches bytes)

private def rawSentinel : Hash32 := BitVec.ofNat 256 1
private def headerSentinel : Hash32 := BitVec.ofNat 256 2
private def transactionSentinel : Hash32 := BitVec.ofNat 256 3

private def findDigest (fallback : Hash32) (domains : List DigestExpectation) (candidate : ByteArray) : Hash32 :=
  match domains.find? (fun expectation => expectation.preimage == candidate) with
  | some expectation => expectation.digest
  | none => fallback

private def makeDigests (domains : DigestDomains) : Zcash.Validation.Historical.BlockProjection.Digests := {
  rawSha256 := findDigest rawSentinel [domains.rawBlock]
  headerId := findDigest headerSentinel [domains.header]
  transactionId := findDigest transactionSentinel domains.transactions }

private def checkDigestDomains (bytes : ByteArray) (view : Zcash.Block.Legacy.View)
    (domains : DigestDomains) : Except String Unit := do
  if !digestMatches bytes domains.rawBlock then throw "raw-block digest preimage differs from the original frame"
  if !digestMatches bytes domains.header then throw "header digest preimage differs from the original header"
  if domains.transactions.length != view.transactions.length then throw "transaction digest inventory length differs"
  let transactionSpans := view.transactions.map Zcash.Transaction.Legacy.View.span
  unless transactionSpans.zip domains.transactions |>.all fun (span, domain) =>
      span.start == domain.span.1 && span.stop == domain.span.2 && digestMatches bytes domain do
    throw "transaction digest domain differs from framed transaction extents"
  let known := domains.rawBlock.digest :: domains.header.digest :: domains.transactions.map (·.digest)
  if known.contains rawSentinel || known.contains headerSentinel || known.contains transactionSentinel then
    throw "expected digest collides with a non-bound sentinel"

private def inputSpans (view : Zcash.Transaction.Legacy.View) : List Json :=
  view.inputs.map fun input => spanJson input.scriptSig

private def outputSpans (view : Zcash.Transaction.Legacy.View) : List Json :=
  view.outputs.map fun output => spanJson output.scriptPubKey

private def joinSplitSpanPost (joinSplit : Zcash.Pools.Sprout.Wire.View) : Json :=
  let start := joinSplit.span.start
  let span (startOffset stopOffset : Nat) : Json := toJson [start + startOffset, start + stopOffset]
  Json.mkObj [
    ("span", span 0 1802),
    ("fields", Json.mkObj [
      ("vpubOld", span 0 8), ("vpubNew", span 8 16), ("anchor", span 16 48),
      ("nullifiers", toJson [span 48 80, span 80 112]),
      ("commitments", toJson [span 112 144, span 144 176]),
      ("ephemeralKey", span 176 208), ("randomSeed", span 208 240),
      ("macs", toJson [span 240 272, span 272 304]),
      ("proof", span 304 600), ("ciphertexts", toJson [span 600 1201, span 1201 1802])])]

private def joinSplitSpans : Zcash.Transaction.Legacy.View → List Json
  | .v1 _ => []
  | .effectiveV2 view => view.joinSplits.map joinSplitSpanPost

private def authorizationSpan : Zcash.Transaction.Legacy.View → Json
  | .v1 _ => Json.null
  | .effectiveV2 view => match view.authorization with
    | none => Json.null
    | some authorization => spanJson ⟨authorization.publicKey.start, authorization.signature.stop⟩

private def transactionPostCheck (index : Nat) (view : Zcash.Transaction.Legacy.View) : Json :=
  Json.mkObj [
    ("index", toJson index),
    ("span", spanJson view.span),
    ("inputSpans", toJson (inputSpans view)),
    ("outputSpans", toJson (outputSpans view)),
    ("joinSplitSpans", toJson (joinSplitSpans view)),
    ("authorizationSpan", authorizationSpan view)]

private def blockPostCheck (view : Zcash.Block.Legacy.View) : Json :=
  Json.mkObj [
    ("headerSpan", spanJson view.header.span),
    ("countSpan", spanJson view.countSpan),
    ("transactionSpans", toJson (view.transactions.map fun transaction => spanJson transaction.span))]

private def checkPostChecks (bytes : ByteArray) (view : Zcash.Block.Legacy.View)
    (postChecks : Json) : Except String DigestDomains := do
  let expectedBlock ← field postChecks "block"
  unless expectedBlock == blockPostCheck view do throw "block post-check spans disagree"
  let expectedTransaction ← field postChecks "transaction"
  let index ← (← field expectedTransaction "index").getNat?
  let some actual := view.transactions[index]? | throw "focused transaction index is outside the mixed frame"
  unless expectedTransaction == transactionPostCheck index actual do
    throw "transaction post-check spans disagree"
  let domains ← decodeDigestDomains (← field postChecks "digestDomains")
  checkDigestDomains bytes view domains
  pure domains

private def expectFrame (bytes : ByteArray) (request : Json)
    (expected : Zcash.Primitives.Historical.Block) : Except String Unit := do
  let frame ← field request "frame"
  let expectedBytes ← (← field frame "bytes").getNat?
  unless expectedBytes == bytes.size do throw "FRAME size does not equal request.frame.bytes"
  let sha256 ← (← field frame "sha256").getStr?
  let some hash := Hash32.ofDisplayHex sha256 | throw "frame SHA-256 is not a display hash"
  unless hash == expected.rawSha256 do throw "frame SHA-256 differs from expected block raw digest"


private def rawSproutEqual (left right : RawSproutTransactions) : Bool :=
  rawSproutTransactionsJson left == rawSproutTransactionsJson right
private inductive Mismatch where
  | nativeMismatch
  | rawSproutMismatch
  | digestDomainMismatch
  deriving Repr

private def checkRawMismatch (actual supplied : RawSproutTransactions) : Except Mismatch Unit :=
  if rawSproutEqual supplied actual then pure () else throw .rawSproutMismatch

private def checkNegative (bytes : ByteArray) (cursor : Cursor) (expected : Zcash.Primitives.Historical.Block)
    (actualRaw : RawSproutTransactions) (domains : DigestDomains) (item : Json) : Except String String := do
  let identifier ← (← field item "id").getStr?
  let kind ← (← field item "kind").getStr?
  let outcome ← (← field item "expectedOutcome").getStr?
  let record ← field item "record"
  match kind, outcome with
  | "full-projection-disagreement", "nativeMismatch" =>
    let supplied ← decodeBlockProjection record |>.mapError fun
      | .malformed why => s!"{identifier}: malformed typed record {why}"
    match check (makeDigests domains) cursor supplied with
    | .error .nativeMismatch => pure identifier
    | .ok _ => throw s!"{identifier}: altered typed record was accepted"
    | .error error => throw s!"{identifier}: unexpected typed-record failure {reprStr error}"
  | "raw-observation-disagreement", "nativeMismatch" =>
    let supplied ← decodeRawSproutTransactions record |>.mapError fun why => s!"{identifier}: malformed raw DTO: {why}"
    match checkRawMismatch actualRaw supplied with
    | .error .rawSproutMismatch => pure identifier
    | .ok _ => throw s!"{identifier}: altered raw observation was accepted"
    | .error _ => throw s!"{identifier}: unexpected raw-observation failure"
  | "digest-domain-transaction", "digestDomainMismatch" =>
    let entries ← record.getArr?
    let altered ← entries.toList.mapM decodeDigestExpectation
    if altered == domains.transactions then throw s!"{identifier}: digest domain was not altered"
    if transactionDomainsMatch bytes altered then throw s!"{identifier}: altered digest preimage still binds every framed transaction"
    let alteredDomains := { domains with transactions := altered }
    match decodeExact (makeDigests alteredDomains) cursor with
    | .ok (derived, _) =>
      if derived == expected then throw s!"{identifier}: altered digest domain did not affect projection"
      else pure identifier
    | .error error => throw s!"{identifier}: digest callbacks prevented normative parsing: {reprStr error}"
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
  let preliminaryDomains ← decodeDigestDomains (← field preliminary "digestDomains")
  let (actual, view) ← decodeExact (makeDigests preliminaryDomains) cursor |>.mapError fun error =>
    s!"mixed framing projection: {reprStr error}"
  let domains ← checkPostChecks bytes view preliminary
  unless actual == expected do throw "Lean-derived block differs from independent typed expectation"
  let native ← field request "native"
  let observed ← decodeBlockProjection (← field native "block") |>.mapError fun
    | .malformed why => s!"native projection DTO: {why}"
  match check (makeDigests domains) cursor observed with
  | .ok checked => unless checked == expected do throw "native check did not return the Lean-derived record"
  | .error .nativeMismatch => throw "native typed record differs from Lean projection"
  | .error error => throw s!"pinned native projection was refused: {reprStr error}"
  let actualRaw ← rawSproutEntries bytes view.transactions actual.transactions
  let actualRaw : RawSproutTransactions := ⟨actualRaw⟩
  let expectedRaw ← decodeRawSproutTransactions (← field expectedJson "rawSproutTransactions")
  let nativeRaw ← decodeRawSproutTransactions (← field native "rawSproutTransactions")
  unless rawSproutEqual actualRaw expectedRaw do throw "Lean raw Sprout observation differs from independent DTO"
  unless rawSproutEqual nativeRaw expectedRaw do throw "native raw Sprout observation differs from independent DTO"
  let negatives ← (← field request "negativeRecords").getArr?
  let refused ← negatives.toList.mapM (checkNegative bytes cursor expected actualRaw domains)
  pure (Json.mkObj [
    ("caseId", toJson caseId),
    ("blockAgreed", toJson true),
    ("rawSproutAgreed", toJson true),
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
  | _ => IO.eprintln "historical_effective_v2_probe FRAME EXPECTATIONS"; return 2

end Tests.WireEffectiveV2Native

def main := Tests.WireEffectiveV2Native.run
