module

public import Zcash.Runtime.Historical.Protocol
public import Zcash.Validation.Historical.BlockProjectionSpec
public import Zcash.Pools.Sprout.Wire.Spec
public import Zcash.Transaction.JoinSplitAuthorization.Spec
public import Zcash.Transaction.Transparent.Wire.Spec
public import Zcash.Transaction.VersionWord.Spec

public section

namespace Tests.WireSproutNative

open Lean Zcash.Types
open Zcash.Encoding.Fields (Cursor Span)
open Zcash.Runtime.Historical.Protocol (decodeBlockProjection hexOfBytes)
open Zcash.Validation.Historical.BlockProjection (Digests)
open Zcash.Transaction.JoinSplitAuthorization (AuthorizationView)

abbrev Block := Zcash.Primitives.Historical.Block
abbrev Transaction := Zcash.Validation.Historical.Transaction
abbrev JoinSplitView := Zcash.Pools.Sprout.Wire.View

structure OverwinterFields where
  groupId : UInt32
  groupSpan : Span
  expiryHeight : UInt32
  expirySpan : Span

inductive CheckError where
  | nativeMismatch
  | parse (error : String)
  deriving Repr

/-- The two lanes use different exact decoders. This harness shares observation
and comparison only; it supplies no grammar or framing coordinates. -/
structure Format (BlockView TxView : Type) where
  decodeExact : Digests → Cursor → Except String (Block × BlockView)
  check : Digests → Cursor → Block → Except CheckError Block
  headerSpan : BlockView → Span
  countSpan : BlockView → Span
  transactions : BlockView → List TxView
  span : TxView → Span
  version : TxView → Zcash.Transaction.VersionWord.Word
  inputs : TxView → List Zcash.Transaction.Transparent.Wire.InputView
  outputs : TxView → List Zcash.Transaction.Transparent.Wire.OutputView
  /-- BCTV14-only JoinSplit observations. Non-BCTV14 union branches return `none`. -/
  joinSplits : TxView → Option (List JoinSplitView)
  authorization : TxView → Option AuthorizationView
  overwinterFields : TxView → Option OverwinterFields := fun _ => none
  includeOverwinterSpans : Bool := false

variable {BlockView TxView : Type}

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
    (authorization : Option AuthorizationView) : Json :=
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

private def rawWordJson (bytes : ByteArray) (value : UInt32) (span : Span) : Json :=
  Json.mkObj [("value", toJson value.toNat), ("wireHex", toJson (hexOfBytes (span.extract bytes)))]

private def rawSproutJson (format : Format BlockView TxView) (bytes : ByteArray) (txIndex : Nat)
    (view : TxView) (transaction : Transaction) (joinSplits : List JoinSplitView) : Json :=
  let span := format.span view
  let version := format.version view
  let base := [
    ("txIndex", toJson txIndex),
    ("version", Json.mkObj [
      ("rawWord", toJson version.original.toNat),
      ("rawWordWireHex", toJson (hexOfBytes (bytes.extract span.start (span.start + 4)))),
      ("unflaggedVersion", toJson version.raw),
      ("overwintered", toJson version.overwintered)]),
    ("nativeSerialized", Json.mkObj [
      ("rawHex", toJson (hexOfBytes (span.extract bytes))),
      ("rawSize", toJson span.length),
      ("transactionHashDisplay", toJson (Hash32.displayHex transaction.hash))]),
    ("joinSplits", toJson (joinSplitJsons bytes 0 joinSplits)),
    ("authorization", authorizationJson bytes (format.authorization view))]
  match format.overwinterFields view with
  | none => Json.mkObj base
  | some fields => Json.mkObj (base ++ [
      ("groupId", rawWordJson bytes fields.groupId fields.groupSpan),
      ("expiryHeight", rawWordJson bytes fields.expiryHeight fields.expirySpan)])

private def rawSproutEntries (format : Format BlockView TxView) (bytes : ByteArray) (views : List TxView)
    (transactions : List Transaction) : Except String (List Json) :=
  let rec go (index : Nat) (views : List TxView) (transactions : List Transaction) (reversed : List Json) :
      Except String (List Json) :=
    match views, transactions with
    | [], [] => pure reversed.reverse
    | view :: views, transaction :: transactions =>
      let reversed := match format.joinSplits view with
        | none => reversed
        | some joinSplits => rawSproutJson format bytes index view transaction joinSplits :: reversed
      go (index + 1) views transactions reversed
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
    for key in ["groupId", "expiryHeight"] do
      if let .ok word := field entry key then
        requireNat (← field word "value")
        requireString (← field word "wireHex")
  pure ⟨entries⟩

private def rawSproutTransactionsJson (records : RawSproutTransactions) : Json :=
  Json.arr records.entries.toArray

structure DigestExpectation where
  algorithm : String
  span : Nat × Nat
  digest : Hash32
  preimage : ByteArray
  deriving DecidableEq

def decodeDigestExpectation (json : Json) : Except String DigestExpectation := do
  let algorithm ← (← field json "algorithm").getStr?
  if algorithm.isEmpty then throw "empty digest algorithm"
  let span ← decodeSpan (← field json "span")
  let text ← (← field json "digest").getStr?
  let some digest := Hash32.ofDisplayHex text | throw "invalid digest display hex"
  let preimage ← decodeHex (← field json "preimageHex")
  pure ⟨algorithm, span, digest, preimage⟩

structure DigestDomains where
  rawBlock : DigestExpectation
  header : DigestExpectation
  transactions : List DigestExpectation
  deriving DecidableEq

def decodeDigestDomains (json : Json) : Except String DigestDomains := do
  let transactions ← (← field json "transactions").getArr?
  pure {
    rawBlock := ← decodeDigestExpectation (← field json "rawBlock")
    header := ← decodeDigestExpectation (← field json "header")
    transactions := ← transactions.toList.mapM decodeDigestExpectation }

def digestMatches (bytes : ByteArray) (span : Span) (expectation : DigestExpectation) : Bool :=
  spanMatches span expectation.span && expectation.preimage == span.extract bytes

private def transactionDomainsMatch (format : Format BlockView TxView) (bytes : ByteArray)
    (view : BlockView) (domains : List DigestExpectation) : Bool :=
  let transactions := format.transactions view
  transactions.length == domains.length &&
    (transactions.zip domains).all fun (tx, domain) => digestMatches bytes (format.span tx) domain

private def rawSentinel : Hash32 := BitVec.ofNat 256 1
private def headerSentinel : Hash32 := BitVec.ofNat 256 2
private def transactionSentinel : Hash32 := BitVec.ofNat 256 3

private def findDigest (fallback : Hash32) (domains : List DigestExpectation) (candidate : ByteArray) : Hash32 :=
  match domains.find? (fun expectation => expectation.preimage == candidate) with
  | some expectation => expectation.digest
  | none => fallback

def makeDigests (domains : DigestDomains) : Zcash.Validation.Historical.BlockProjection.Digests := {
  rawSha256 := findDigest rawSentinel [domains.rawBlock]
  headerId := findDigest headerSentinel [domains.header]
  transactionId := findDigest transactionSentinel domains.transactions }

def checkDigestDomains (format : Format BlockView TxView) (bytes : ByteArray) (view : BlockView)
    (domains : DigestDomains) : Except String Unit := do
  unless digestMatches bytes ⟨0, bytes.size⟩ domains.rawBlock do
    throw "raw-block digest preimage differs from the original frame"
  unless digestMatches bytes (format.headerSpan view) domains.header do
    throw "header digest preimage differs from the original header"
  unless transactionDomainsMatch format bytes view domains.transactions do
    throw "transaction digest domain differs from framed transaction extents"
  let known := domains.rawBlock.digest :: domains.header.digest :: domains.transactions.map (·.digest)
  if known.contains rawSentinel || known.contains headerSentinel || known.contains transactionSentinel then
    throw "expected digest collides with a non-bound sentinel"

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

private def transactionPostCheck (format : Format BlockView TxView) (index : Nat) (view : TxView) : Json :=
  let authorization := match format.authorization view with
    | none => Json.null
    | some auth => spanJson ⟨auth.publicKey.start, auth.signature.stop⟩
  let base := [
    ("index", toJson index),
    ("span", spanJson (format.span view)),
    ("inputSpans", toJson ((format.inputs view).map fun input => spanJson input.scriptSig)),
    ("outputSpans", toJson ((format.outputs view).map fun output => spanJson output.scriptPubKey)),
    ("joinSplitSpans", toJson (((format.joinSplits view).getD []).map joinSplitSpanPost)),
    ("authorizationSpan", authorization)]
  if format.includeOverwinterSpans then
    let fields := format.overwinterFields view
    Json.mkObj (base ++ [
      ("groupSpan", ((fields.map fun value => spanJson value.groupSpan).getD Json.null)),
      ("expirySpan", ((fields.map fun value => spanJson value.expirySpan).getD Json.null))])
  else Json.mkObj base

private def blockPostCheck (format : Format BlockView TxView) (view : BlockView) : Json :=
  Json.mkObj [
    ("headerSpan", spanJson (format.headerSpan view)),
    ("countSpan", spanJson (format.countSpan view)),
    ("transactionSpans", toJson ((format.transactions view).map fun tx => spanJson (format.span tx)))]

private def checkSpans (format : Format BlockView TxView) (view : BlockView)
    (postChecks : Json) : Except String Bool := do
  let block ← field postChecks "block"
  let transaction ← field postChecks "transaction"
  let index ← (← field transaction "index").getNat?
  let some actual := (format.transactions view)[index]? | throw "focused transaction index is outside the frame"
  pure (block == blockPostCheck format view && transaction == transactionPostCheck format index actual)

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

private def confirmsDigestMismatch (format : Format BlockView TxView) (cursor : Cursor)
    (expected : Block) (altered : DigestDomains) (identifier : String) : Except String String := do
  match format.decodeExact (makeDigests altered) cursor with
  | .ok (derived, _) =>
    if derived == expected then throw s!"{identifier}: altered digest domain did not affect projection"
    else pure identifier
  | .error error => throw s!"{identifier}: digest callbacks prevented normative parsing: {error}"

private def checkNegative (format : Format BlockView TxView) (cursor : Cursor) (view : BlockView)
    (expected : Block) (actualRaw : RawSproutTransactions) (domains : DigestDomains)
    (item : Json) : Except String String := do
  let identifier ← (← field item "id").getStr?
  let kind ← (← field item "kind").getStr?
  let outcome ← (← field item "expectedOutcome").getStr?
  let record ← field item "record"
  match kind, outcome with
  | "full-projection-disagreement", "nativeMismatch" =>
    let supplied ← decodeBlockProjection record |>.mapError fun
      | .malformed why => s!"{identifier}: malformed typed record {why}"
    match format.check (makeDigests domains) cursor supplied with
    | .error .nativeMismatch => pure identifier
    | .ok _ => throw s!"{identifier}: altered typed record was accepted"
    | .error error => throw s!"{identifier}: unexpected typed-record failure {reprStr error}"
  | "raw-observation-disagreement", "nativeMismatch" =>
    let supplied ← decodeRawSproutTransactions record |>.mapError fun why => s!"{identifier}: malformed raw DTO: {why}"
    if rawSproutEqual actualRaw supplied then throw s!"{identifier}: altered raw observation was accepted"
    pure identifier
  | "digest-domain-transaction", "digestDomainMismatch" =>
    let entries ← record.getArr?
    let altered ← entries.toList.mapM decodeDigestExpectation
    if altered == domains.transactions then throw s!"{identifier}: digest domain was not altered"
    if transactionDomainsMatch format cursor.bytes view altered then
      throw s!"{identifier}: altered digest preimage still binds every framed transaction"
    confirmsDigestMismatch format cursor expected { domains with transactions := altered } identifier
  | "digest-domain-block", "digestDomainMismatch"
  | "digest-domain-header", "digestDomainMismatch" =>
    let altered ← decodeDigestExpectation record
    let span := if kind == "digest-domain-block" then ⟨0, cursor.bytes.size⟩ else format.headerSpan view
    if digestMatches cursor.bytes span altered then throw s!"{identifier}: preimage still matches the exact domain"
    let changed := if kind == "digest-domain-block" then { domains with rawBlock := altered }
      else { domains with header := altered }
    confirmsDigestMismatch format cursor expected changed identifier
  | "post-check-transaction-extent", "postChecksMismatch" =>
    if ← checkSpans format view record then throw s!"{identifier}: altered extent was accepted"
    pure identifier
  | _, _ => throw s!"{identifier}: unrecognized negative-record stage"

private def compare (format : Format BlockView TxView) (bytes : ByteArray) (request : Json) : Except String Json := do
  let caseInfo ← field request "case"
  let caseId ← (← field caseInfo "id").getStr?
  let expectedJson ← field request "expected"
  let expected ← decodeBlockProjection (← field expectedJson "block") |>.mapError fun
    | .malformed why => s!"expected projection DTO: {why}"
  expectFrame bytes request expected
  let cursor : Cursor := ⟨bytes, 0, bytes.size⟩
  let preliminary ← field request "postChecks"
  let preliminaryDomains ← decodeDigestDomains (← field preliminary "digestDomains")
  let (actual, view) ← format.decodeExact (makeDigests preliminaryDomains) cursor
  unless ← checkSpans format view preliminary do throw "framed source spans disagree"
  let domains := preliminaryDomains
  checkDigestDomains format bytes view domains
  unless actual == expected do throw "Lean-derived block differs from independent typed expectation"
  let native ← field request "native"
  let observed ← decodeBlockProjection (← field native "block") |>.mapError fun
    | .malformed why => s!"native projection DTO: {why}"
  match format.check (makeDigests domains) cursor observed with
  | .ok checked => unless checked == expected do throw "native check did not return the Lean-derived record"
  | .error .nativeMismatch => throw "native typed record differs from Lean projection"
  | .error error => throw s!"pinned native projection was refused: {reprStr error}"
  let actualRaw ← rawSproutEntries format bytes (format.transactions view) actual.transactions
  let actualRaw : RawSproutTransactions := ⟨actualRaw⟩
  let expectedRaw ← decodeRawSproutTransactions (← field expectedJson "rawSproutTransactions")
  let nativeRaw ← decodeRawSproutTransactions (← field native "rawSproutTransactions")
  unless rawSproutEqual actualRaw expectedRaw do throw "Lean raw Sprout observation differs from independent DTO"
  unless rawSproutEqual nativeRaw expectedRaw do throw "native raw Sprout observation differs from independent DTO"
  let negatives ← (← field request "negativeRecords").getArr?
  let refused ← negatives.toList.mapM (checkNegative format cursor view expected actualRaw domains)
  pure (Json.mkObj [
    ("caseId", toJson caseId),
    ("blockAgreed", toJson true),
    ("rawSproutAgreed", toJson true),
    ("postChecksAgreed", toJson true),
    ("negativeRecordsRefused", toJson refused)])

def run (format : Format BlockView TxView) (command : String) (args : List String) : IO UInt32 := do
  match args with
  | [raw, request] =>
    let bytes ← IO.FS.readBinFile raw
    let text ← IO.FS.readFile request
    match Json.parse text >>= compare format bytes with
    | .ok receipt => IO.println receipt.compress; return 0
    | .error message => IO.eprintln message; return 1
  | _ => IO.eprintln s!"{command} FRAME EXPECTATIONS"; return 2


end Tests.WireSproutNative
