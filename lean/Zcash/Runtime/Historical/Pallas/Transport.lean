module

import all Zcash.Runtime.Historical.Protocol
public import Zcash.Validation.Historical.Pallas.Plan
import Zcash.Runtime.Historical.Frames
import Zcash.Runtime.LegacyIdentity.Sha256

namespace Zcash.Runtime.Historical.Pallas.Transport

open Zcash.Validation.Historical.Pallas
open Lean Zcash.Types Zcash.Encoding.Fields Zcash.Upgrades.Historical
open Zcash.Primitives.Historical
open Zcash.Validation.Historical.ActionAuthorization (Pool)
open Zcash.Pools.Orchard.Historical (CircuitRevision)
open Zcash.Runtime.LegacyIdentity (decodeHex encodeHex)

private abbrev Failure := String × String
private abbrev Decode := Except Failure

private def failure (code detail : String) : Json := Json.mkObj
  [("outcome", "integration_error"), ("code", toJson code), ("detail", toJson detail)]

private def lift (code : String) (value : Except String α) : Decode α :=
  value.mapError ((code, ·))

private def exactFields (code : String) (value : Json) (required : List String)
    (optional : List String := []) : Decode Unit := do
  let object ← lift code value.getObj?
  let known := object.foldl (init := true) (fun seen key _ => seen && (required.contains key || optional.contains key))
  unless known && required.all (fun key => (object.get? key).isSome) do
    throw (code, "missing or unexpected fields")

private def get (code : String) (value : Json) (key : String) : Decode Json :=
  lift code (value.getObjVal? key)

private def width (value : Json) (count : Nat) : Except String {bytes : ByteArray // bytes.size = count} := do
  let bytes ← decodeHex value
  if size : bytes.size = count then pure ⟨bytes, size⟩
  else throw s!"expected {count} bytes"

private def readWord (value : Json) : Except String Hash32 := do
  let bytes ← width value 32
  pure (Hash32.ofWireBytes32 bytes.val bytes.property)

private def word (value : Hash32) : Json := toJson (encodeHex value.toWireBytes)
private def hex (value : ByteArray) : Json := toJson (encodeHex value)

private def era (value : Json) : Except String Era := do
  match ← value.getStr? with
  | "nu5" => pure .nu5
  | "nu6" => pure .nu6
  | "nu6_1" => pure .nu6_1
  | "nu6_2" => pure .nu6_2
  | "nu6_3" => pure .nu6_3
  | "nu7" => pure .nu7
  | _ => throw "unknown or unsupported historical era"

private def poolName : Pool → String
  | .orchard => "orchard"
  | .ironwood => "ironwood"

private def revisionName : CircuitRevision → String
  | .insecurePreNu62 => "insecurePreNu62"
  | .fixedPostNu62 => "fixedPostNu62"
  | .postNu63 => "postNu63"

private def sdkSource := "zebra-halo2-item-input"

private def readAction (value : Json) : Decode ActionCall := do
  exactFields "receiptAction" value ["ordinal", "cv", "nullifier", "rk", "cmx", "ephemeralKey", "signature", "instance"]
  let ordinal ← lift "receiptRows" ((← get "receiptRows" value "ordinal").getNat?)
  let instanceWords ← lift "receiptRows" do
    let fields ← (← value.getObjVal? "instance").getArr?
    pure (← fields.mapM readWord).toList
  lift "receiptAction" do
    let cv ← readWord (← value.getObjVal? "cv")
    let nf ← readWord (← value.getObjVal? "nullifier")
    let rk ← readWord (← value.getObjVal? "rk")
    let cmx ← readWord (← value.getObjVal? "cmx")
    let epk ← readWord (← value.getObjVal? "ephemeralKey")
    let signature ← width (← value.getObjVal? "signature") 64
    return ⟨ordinal, cv, nf, rk, cmx, epk, signature.val, instanceWords⟩

private def readSdk (value : Json) : Decode SdkInputs := do
  exactFields "receiptObservation" value ["source", "pool", "format", "revision", "flags", "balance", "anchor",
    "sighash", "proof", "bindingKey", "bindingSignature", "actions"]
  let (pool, format, revision, flags, balance, anchor) ← lift "receiptSource" do
    unless (← (← value.getObjVal? "source").getStr?) == sdkSource do throw "unexpected SDK observation source"
    let pool ← match ← (← value.getObjVal? "pool").getStr? with
      | "orchard" => pure Pool.orchard
      | "ironwood" => pure Pool.ironwood
      | _ => throw "unknown SDK pool"
    let revision ← match ← (← value.getObjVal? "revision").getStr? with
      | "insecurePreNu62" => pure CircuitRevision.insecurePreNu62
      | "fixedPostNu62" => pure CircuitRevision.fixedPostNu62
      | "postNu63" => pure CircuitRevision.postNu63
      | _ => throw "unknown SDK circuit revision"
    pure (pool, ← (← value.getObjVal? "format").getNat?, revision, ← (← value.getObjVal? "flags").getNat?,
      ← (← value.getObjVal? "balance").getInt?, ← readWord (← value.getObjVal? "anchor"))
  let digest ← lift "receiptDigest" (width (← get "receiptDigest" value "sighash") 32)
  let proof ← lift "receiptProof" (decodeHex (← get "receiptProof" value "proof"))
  let key ← lift "receiptBindingKey" (readWord (← get "receiptBindingKey" value "bindingKey"))
  let signature ← lift "receiptBindingSignature" (width (← get "receiptBindingSignature" value "bindingSignature") 64)
  let actions ← lift "receiptRows" ((← get "receiptRows" value "actions").getArr?)
  pure ⟨pool, format, revision, flags, balance, anchor, digest, proof, key, signature.val, (← actions.mapM readAction).toList⟩

private def actionJson (action : ActionCall) : Json := Json.mkObj [
  ("ordinal", toJson action.ordinal), ("cv", word action.cv), ("nullifier", word action.nullifier),
  ("rk", word action.rk), ("cmx", word action.cmx), ("ephemeralKey", word action.ephemeralKey),
  ("signature", hex action.signature), ("instance", toJson (action.instanceWords.map word))]

private def sdkJson (inputs : SdkInputs) (localSignatures : Bool := false) : Json :=
  let fields := [("source", toJson (if localSignatures then "lean-source-signatures" else sdkSource)),
    ("pool", toJson (poolName inputs.pool)), ("format", toJson inputs.format),
    ("revision", toJson (revisionName inputs.revision)), ("flags", toJson inputs.flags), ("balance", toJson inputs.balance),
    ("anchor", word inputs.anchor), ("sighash", hex inputs.sighash.val),
    ("bindingKey", word inputs.bindingKey), ("bindingSignature", hex inputs.bindingSignature),
    ("actions", toJson (inputs.actions.map actionJson))]
  Json.mkObj (if localSignatures then fields else ("proof", hex inputs.proof) :: fields)

private def spanJson (span : Span) : Json := Json.mkObj [("start", toJson span.start), ("end", toJson span.stop)]

private def readSpan (value : Json) : Decode Span := do
  exactFields "sourceSpan" value ["start", "end"]
  lift "sourceSpan" do pure ⟨← (← value.getObjVal? "start").getNat?, ← (← value.getObjVal? "end").getNat?⟩

private def errorFields : Error → Failure
  | .sourceWire => ("sourceWire", "original supported block parsing failed")
  | .sourceIdentity => ("sourceIdentity", "raw SHA-256, header identity or parent does not match job")
  | .sourceJob => ("sourceJob", "expected a dedicated Orchard or Ironwood verification job")
  | .sourceHeight => ("sourceHeight", "candidate height does not match the coinbase script")
  | .sourceOccurrence => ("sourceOccurrence", "no such transaction or present Action pool")
  | .sourceSpan => ("sourceSpan", "selector span does not match the original transaction")
  | .sourceEra => ("sourceEra", "wire transaction format or branch does not match selected era")
  | .sourceFlags => ("sourceFlags", "original Action flags exceed the pool's mask")
  | .sourceProofLength => ("sourceProofLength", "selected revision requires the canonical proof length")
  | .sourcePrevious => ("sourcePrevious", "wrong number of original previous outputs")
  | .plan err => ("plan", reprStr err)
  | .receiptJob => ("receiptJob", "native verifier job differs from the original occurrence")
  | .receiptSource => ("receiptSource", "native pool, format, revision, flags, balance or anchor differs")
  | .receiptProof => ("receiptProof", "native proof differs from the original proof")
  | .receiptDigest => ("receiptDigest", "native message differs from the local original-byte digest")
  | .receiptBindingKey => ("receiptBindingKey", "native key differs from the local signed commitment fold")
  | .receiptBindingSignature => ("receiptBindingSignature", "native binding signature differs from the original")
  | .receiptRows => ("receiptRows", "native logical instances or Action ordinals differ")
  | .receiptAction => ("receiptAction", "native Action encoding or spend signature differs")

private def checkShape (receipt : Receipt) (inputs : SdkInputs) : Decode Unit := do
  unless receipt.sigops == 0 && receipt.merkleRoot.isNone && !receipt.mutated &&
      receipt.sproutRoot.isNone && receipt.sproutFrontier.isNone && receipt.saplingRoot.isNone &&
      receipt.saplingFrontier.isNone && receipt.anchorTrace.isEmpty && receipt.history.isNone &&
      receipt.recoveredOutputs.isEmpty && receipt.orchardRoot.isNone && receipt.orchardFrontier.isNone &&
      receipt.blockCommitment.isNone && receipt.ironwoodRoot.isNone && receipt.ironwoodFrontier.isNone do
    throw ("receiptShape", "native verification receipt carried foreign results")
  let count := if receipt.ok then 1 else 0
  let spends := if receipt.ok then inputs.actions.length else 0
  unless receipt.proofs == count && receipt.spendSignatures == spends && receipt.bindingSignatures == count do
    throw ("receiptCounts", "receipt does not own exactly one proof, all ordered spends, and one binding call on success")
  let code := if receipt.ok then NativeCode.ok else
    match inputs.pool with | .orchard => .orchard | .ironwood => .ironwood
  unless receipt.code == code do throw ("receiptVerdict", "native verification code and result disagree")

private def decodeFailure : Zcash.Runtime.Historical.Protocol.DecodeFailure → String
  | .malformed reason => reason

public abbrev Preflight (R : Realization) (hash : Zcash.Primitives.Blake2b256.Interpretation) :=
  (raw : ByteArray) → (era : Era) → (job : Job) → Option Span → Except Error (BundleReadback R hash raw era job)

private def evaluate {hash : Zcash.Primitives.Blake2b256.Interpretation}
    (preflight : Preflight R hash) (request : Json) : Decode Json := do
  exactFields "request" request ["rawBlock", "era", "job"] ["transactionSpan", "receipt"]
  let rawHex ← get "request" request "rawBlock"
  let rawText ← lift "request" rawHex.getStr?
  if rawText.utf8ByteSize > 4_000_000 then throw ("sourceSize", "raw block exceeds the native request limit")
  let raw ← lift "request" (decodeHex rawHex)
  let selectedEra ← lift "sourceEra" (era (← get "request" request "era"))
  let jobJson ← get "request" request "job"
  let job ← lift "sourceJob" ((Zcash.Runtime.Historical.Protocol.job jobJson).mapError decodeFailure)
  let span ← (request.getObjVal? "transactionSpan").toOption.mapM readSpan
  let result ← (preflight raw selectedEra job span).mapError errorFields
  let source := result.selection.source
  let inputFields := fun () => [("job", jobJson), ("transactionSpan", spanJson source.transaction.span),
    ("componentSpan", spanJson source.component.span), ("actionAuthorization", sdkJson result.inputs)]
  match request.getObjVal? "receipt" with
  | .error _ => return Json.mkObj ([("outcome", .str "ok"), ("stage", .str "preflight")] ++ inputFields ())
  | .ok native =>
    let nativeJob ← get "receiptJob" native "job"
    unless nativeJob == jobJson do throw ("receiptJob", "native job envelope differs from the requested original job")
    let inputs ← readSdk (← get "receiptObservation" native "actionAuthorization")
    let _ ← (result.plan.confirm ⟨job, inputs⟩).mapError errorFields
    let receipt ← lift "receiptVerdict" ((Zcash.Runtime.Historical.Protocol.receipt native).mapError decodeFailure)
    checkShape receipt inputs
    if receipt.ok then
      return Json.mkObj ([("outcome", .str "ok"), ("stage", .str "checked")] ++ inputFields ())
    else
      return Json.mkObj ([("outcome", .str "native_rejected"), ("stage", .str "checked"),
        ("code", toJson (poolName inputs.pool))] ++ inputFields ())

public def serve {hash : Zcash.Primitives.Blake2b256.Interpretation} (preflight : Preflight R hash) : IO Unit := do
  let reader ← Zcash.Runtime.Historical.Frames.Reader.ofStream (← IO.getStdin) 16_000_000
  let output ← IO.getStdout
  repeat
    let reply ← match ← reader.readFrame with
      | .ok none => break
      | .error detail => pure (failure "request" detail)
      | .ok (some line) =>
        pure <| match (lift "request" (Json.parse line) >>= evaluate preflight) with
        | .ok response => response
        | .error (code, detail) => failure code detail
    output.putStrLn reply.compress
    output.flush

end Zcash.Runtime.Historical.Pallas.Transport
