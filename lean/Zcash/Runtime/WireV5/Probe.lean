import Lean.Data.Json
import Zcash.Block.Supported.Exec
import Zcash.Runtime.LegacyIdentity.Sha256
import Zcash.Validation.Historical.V5ProjectionExec

namespace Zcash.Runtime.WireV5

open Lean Zcash.Encoding.Fields Zcash.Pools Zcash.Transaction Zcash.Types
open Zcash.Runtime.LegacyIdentity (decodeHex encodeHex)

private def location (span : Span) : Json := toJson #[span.start, span.stop]
private def sliceFields (bytes : ByteArray) (span : Span) : List (String × Json) :=
  [("location", location span), ("wireHex", toJson (encodeHex (span.extract bytes)))]
private def slice (bytes : ByteArray) (span : Span) : Json := Json.mkObj (sliceFields bytes span)
private def scalar [ToJson α] (bytes : ByteArray) (span : Span) (value : α) : Json :=
  Json.mkObj (("value", toJson value) :: sliceFields bytes span)
private def countSpan (start value : Nat) : Span := ⟨start, start + compactSizeWidth value⟩
private def count (bytes : ByteArray) (start value : Nat) : Json :=
  scalar bytes (countSpan start value) value
private def hash (value : Hash32) : String := encodeHex value.toWireBytes
private def hashSlice (start : Nat) (value : Hash32) : Json :=
  Json.mkObj [("location", location ⟨start, start + 32⟩), ("wireHex", toJson (hash value))]
private def indexed (bytes : ByteArray) (index : Nat) (span : Span) : Json :=
  Json.mkObj (("index", toJson index) :: sliceFields bytes span)
private def indexedFields (bytes : ByteArray) (index : Nat) (span : Span)
    (fields : List (String × Json)) : Json :=
  Json.mkObj (("index", toJson index) :: sliceFields bytes span ++ fields)
private def optional (f : α → Json) (value : Option α) : Json := value.elim Json.null f

/-- Report effect and authorization occurrences in lockstep. Checked
serialization reports the whole writer result separately. -/
private def withAuth (effects : List α) (proofs signatures : List Span)
    (render : α → Nat → Option Span → Option Span → Json) : List Json :=
  go effects proofs signatures 0 []
where
  go : List α → List Span → List Span → Nat → List Json → List Json
    | [], _, _, _, reversed => reversed.reverse
    | effect :: rest, proofs, signatures, index, reversed =>
        go rest (proofs.drop 1) (signatures.drop 1) (index + 1)
          (render effect index proofs.head? signatures.head? :: reversed)

private def inputStart (view : Transparent.Wire.InputView) : Nat :=
  view.scriptSig.start - compactSizeWidth view.scriptSig.length - 36
private def inputSpan (view : Transparent.Wire.InputView) : Span :=
  ⟨inputStart view, view.scriptSig.stop + 4⟩
private def outputStart (view : Transparent.Wire.OutputView) : Nat :=
  view.scriptPubKey.start - compactSizeWidth view.scriptPubKey.length - 8

private def transparent (bytes : ByteArray) (inputCountStart : Nat)
    (inputs : List Transparent.Wire.InputView) (outputs : List Transparent.Wire.OutputView) : Json :=
  let outputCountStart := inputs.getLast?.elim (countSpan inputCountStart inputs.length).stop
    (fun input => input.scriptSig.stop + 4)
  Json.mkObj [
    ("inputCount", count bytes inputCountStart inputs.length),
    ("inputs", toJson (inputs.mapIdx fun index view =>
      let span := inputSpan view
      indexedFields bytes index span [
        ("previousHash", hashSlice span.start view.previousOutput.hash),
        ("previousIndex", scalar bytes ⟨span.start + 32, span.start + 36⟩ view.previousOutput.index.toNat),
        ("scriptSigLength", count bytes (span.start + 36) view.scriptSig.length),
        ("scriptSig", slice bytes view.scriptSig),
        ("sequence", scalar bytes ⟨view.scriptSig.stop, span.stop⟩ view.sequence.toNat)])),
    ("outputCount", count bytes outputCountStart outputs.length),
    ("outputs", toJson (outputs.mapIdx fun index view =>
      let start := outputStart view
      indexedFields bytes index ⟨start, view.scriptPubKey.stop⟩ [
        ("value", scalar bytes ⟨start, start + 8⟩ view.value),
        ("scriptPubKeyLength", count bytes (start + 8) view.scriptPubKey.length),
        ("scriptPubKey", slice bytes view.scriptPubKey)]))]

private def sapling (bytes : ByteArray) (view : Sapling.WireV5.View) : Json :=
  let outputCountStart := view.spends.getLast?.elim (countSpan view.span.start view.spends.length).stop
    (·.span.stop)
  let spends := withAuth view.spends view.spendProofs view.spendAuthSigs fun spend index proof signature =>
    let start := spend.span.start
    indexedFields bytes index spend.span [
      ("cv", hashSlice start spend.cv), ("nullifier", hashSlice (start + 32) spend.nullifier),
      ("rk", hashSlice (start + 64) spend.rk),
      ("proof", optional (indexed bytes index) proof),
      ("spendAuthSig", optional (indexed bytes index) signature)]
  let outputs := withAuth view.outputs view.outputProofs [] fun output index proof _ =>
    let start := output.span.start
    indexedFields bytes index output.span [
      ("cv", hashSlice start output.cv), ("cmu", hashSlice (start + 32) output.cmu),
      ("ephemeralKey", hashSlice (start + 64) output.ephemeralKey),
      ("encryptedCiphertext", slice bytes output.encCiphertextSpan),
      ("outCiphertext", slice bytes output.outCiphertextSpan),
      ("proof", optional (indexed bytes index) proof)]
  Json.mkObj [
    ("spendCount", count bytes view.span.start view.spends.length), ("spends", toJson spends),
    ("outputCount", count bytes outputCountStart view.outputs.length), ("outputs", toJson outputs),
    ("valueBalance", optional (fun (value, span) => scalar bytes span value) view.balance),
    ("sharedAnchor", optional (fun (anchor, span) => hashSlice span.start anchor) view.anchor),
    ("bindingSig", optional (slice bytes) view.bindingSig)]

private def orchard (bytes : ByteArray) (view : Orchard.WireV5.View) : Json :=
  let signatures := view.tail.elim [] (·.actionSigs)
  let actions := withAuth view.actions [] signatures fun action index _ signature =>
    let start := action.span.start
    indexedFields bytes index action.span [
      ("cv", hashSlice start action.cv), ("nullifier", hashSlice (start + 32) action.nullifier),
      ("rk", hashSlice (start + 64) action.rk), ("cmx", hashSlice (start + 96) action.cmx),
      ("ephemeralKey", hashSlice (start + 128) action.ephemeralKey),
      ("encryptedCiphertext", slice bytes action.encCiphertext),
      ("outCiphertext", slice bytes action.outCiphertext),
      ("spendAuthSig", optional (indexed bytes index) signature)]
  Json.mkObj [
    ("actionCount", count bytes view.span.start view.actions.length), ("actions", toJson actions),
    ("flags", optional (fun tail => scalar bytes tail.flagsSpan tail.flags.toNat) view.tail),
    ("valueBalance", optional (fun tail => scalar bytes tail.balanceSpan tail.balance) view.tail),
    ("anchor", optional (fun tail => hashSlice tail.anchorSpan.start tail.anchor) view.tail),
    ("proofLength", optional (fun tail => scalar bytes tail.proofLengthSpan tail.proof.length) view.tail),
    ("proof", optional (fun tail => slice bytes tail.proof) view.tail),
    ("bindingSig", optional (fun tail => slice bytes tail.bindingSig) view.tail)]

private def projection (view : V5.View) : Json :=
  let body := Zcash.Validation.Historical.V5Projection.fields view
  Json.mkObj [
    ("versionWord", toJson body.version.original.toNat), ("groupId", toJson body.groupId.toNat),
    ("branchId", toJson body.branchId.toNat), ("lockTime", toJson body.lockTime.toNat),
    ("expiryHeight", toJson body.expiryHeight.toNat),
    ("inputs", toJson (body.transparentInputs.map fun input =>
      encodeHex (Transparent.Wire.appendInput ByteArray.empty
        ⟨input.point, input.scriptSig, UInt32.ofNat input.sequence⟩))),
    ("outputs", toJson (body.transparentOutputs.map fun output =>
      Json.mkObj [("value", toJson output.value), ("scriptPubKey", toJson (encodeHex output.scriptPubKey))])),
    ("sapling", if body.sapling.balance.isNone then Json.null else Json.mkObj [
      ("valueBalance", toJson body.saplingBalance),
      ("spends", toJson ((body.saplingSpends.getD []).map fun spend =>
        Json.mkObj [("nullifier", toJson (hash spend.nullifier)), ("anchor", toJson (hash spend.anchor))])),
      ("outputs", toJson (body.saplingCommitments.map hash))]),
    ("orchard", optional (fun bundle => Json.mkObj [
      ("flags", optional (toJson ∘ UInt8.toNat) body.orchardFlags),
      ("valueBalance", toJson bundle.valueBalance),
      ("anchor", toJson (hash bundle.anchor)), ("proofLength", toJson bundle.proofLength),
      ("actions", toJson (bundle.actions.map fun act =>
        Json.mkObj [("nullifier", toJson (hash act.nullifier)), ("cmx", toJson (hash act.commitment))]))]) body.orchardBundle)]

private def transaction (view : V5.View) : Json :=
  let bytes := view.bytes
  let limit := view.cursor.limit
  Json.mkObj [
    ("start", toJson view.span.start), ("limit", toJson limit), ("stop", toJson view.span.stop),
    ("classification", toJson (if view.span.stop = limit then "exact" else "prefix")),
    ("source", slice bytes view.span), ("trailing", slice bytes ⟨view.span.stop, limit⟩),
    ("versionWord", scalar bytes view.versionSpan view.version.original.toNat),
    ("groupId", scalar bytes view.groupSpan view.groupId.toNat),
    ("branchId", scalar bytes view.branchSpan view.branchId.toNat),
    ("lockTime", scalar bytes view.lockSpan view.lockTime.toNat),
    ("expiryHeight", scalar bytes view.expirySpan view.expiryHeight.toNat),
    ("transparent", transparent bytes view.expirySpan.stop view.inputs view.outputs),
    ("sapling", sapling bytes view.sapling), ("orchard", orchard bytes view.orchard),
    ("nativeProjection", projection view)]

private def classification : Supported.View → String
  | .legacy (.v1 _) => "v1"
  | .legacy (.effectiveV2 _) => "effective-v2"
  | .v3 _ => "v3"
  | .v4 _ => "v4"
  | .v5 _ => "v5"

private def occurrence (view : Supported.View) (index : Nat) : Json :=
  indexedFields view.cursor.bytes index view.span [
    ("classification", toJson (classification view)),
    ("v5", match view with
      | .v5 v5 => transaction (v5.replaceSource { v5.cursor with limit := v5.span.stop })
      | _ => Json.null)]

private abbrev Failure := String × String
private def fieldFailure : DecodeError → Failure
  | .truncated => ("wire", "truncated")
  | .nonCanonical => ("wire", "nonCanonical")
  | .outOfRange => ("wire", "outOfRange")
  | .invalidCursor => ("wire", "invalidCursor")
  | .trailingBytes => ("wire", "trailing")
  | .resourceRefused => ("resource", "budget")
private def envelopeFailure : Envelope.Error → Failure
  | .version .truncated => ("wire", "versionTruncated")
  | .group .truncated => ("wire", "groupTruncated")
  | .version error | .group error => fieldFailure error
  | .trailingBytes => ("wire", "trailing")
private def v5Failure : V5.Error → Failure
  | .envelope error => envelopeFailure error
  | .unsupported _ => ("wire", "unsupported")
  | .malformed error => fieldFailure error
  | .resourceRefused => ("resource", "budget")
private def supportedFailure : Supported.Error → Failure
  | .envelope error => envelopeFailure error
  | .unsupported _ => ("wire", "unsupported")
  | .trailingBytes => ("wire", "trailing")
  | .v5 error => v5Failure error
  | .v1 .resourceRefused | .effectiveV2 .resourceRefused | .v3 .resourceRefused |
    .v4 .resourceRefused => ("resource", "budget")
  | _ => ("wire", "malformed")

private structure Request where
  id : String
  mode : String
  cursor : Cursor
  budget : Option V5.Budget

private def parse (json : Json) : Except String Request := do
  let id ← (← json.getObjVal? "id").getStr?
  let mode ← (← json.getObjVal? "mode").getStr?
  let bytes ← decodeHex (← json.getObjVal? "bytes")
  let number (obj : Json) (key : String) := obj.getObjVal? key >>= Json.getNat?
  let start ← number json "start"
  let limit ← number json "limit"
  let budget ← match json.getObjVal? "budget" with
    | .error _ => pure none
    | .ok obj => do
      pure (some ⟨← number obj "inputs", ← number obj "outputs", ← number obj "spends",
        ← number obj "saplingOutputs", ← number obj "actions", ← number obj "orchardProofBytes"⟩)
  pure ⟨id, mode, ⟨bytes, start, limit⟩, budget⟩

private def response (req : Request) (status : String) (fields : List (String × Json)) : Json :=
  Json.mkObj ([("id", toJson req.id), ("status", toJson status), ("start", toJson req.cursor.position),
    ("limit", toJson req.cursor.limit)] ++ fields)
private def refuse (req : Request) (reason : Failure) (index : Option Nat := none) : Json :=
  response req "refused" ([("kind", toJson reason.1), ("code", toJson reason.2)] ++
    (index.toList.map fun i => ("index", toJson i)))
private def success (req : Request) (stop : Nat) (serialized : Option ByteArray) (view : Json) : Json :=
  response req "ok" [("stop", toJson stop), ("serialized", optional (toJson ∘ encodeHex) serialized), ("view", view)]

private def evaluate (req : Request) : Json :=
  if !decide req.cursor.Valid then refuse req ("wire", "invalidCursor") else
  match req.mode with
  | "block" =>
    match Zcash.Block.Supported.decodeExact req.cursor with
    | .ok view => success req view.span.stop (Zcash.Block.Supported.encode view.materialize)
      (Json.mkObj [("transactions", toJson (view.transactions.mapIdx fun i tx => occurrence tx i))])
    | .error (.malformed error) => refuse req (fieldFailure error)
    | .error (.transaction index error) => refuse req (supportedFailure error) (some index)
    | .error .resourceRefused => refuse req ("resource", "budget")
  | "dispatch" =>
    match Supported.decodeExact req.cursor with
    | .ok view => success req view.span.stop (Supported.encode view.materialize)
      (occurrence view 0)
    | .error error => refuse req (supportedFailure error)
  | "exact" | "prefix" =>
    let result := if req.mode = "exact" then
      (req.budget.elim V5.decodeExact V5.decodeExactWithBudget req.cursor).map fun view => (view, view.next)
      else req.budget.elim V5.decodePrefix V5.decodePrefixWithBudget req.cursor
    match result with
    | .ok (view, next) => success req next.position (V5.encode view.materialize) (transaction view)
    | .error error => refuse req (v5Failure error)
  | _ => refuse req ("protocol", "mode")

end Zcash.Runtime.WireV5

/-- A batch of bounded original intervals; no expected result or native digest is input. -/
def main : IO Unit := do
  let raw ← (← IO.getStdin).readToEnd
  match Lean.Json.parse raw >>= Lean.Json.getArr? >>= fun rows => rows.mapM Zcash.Runtime.WireV5.parse with
  | .error error => throw (IO.userError error)
  | .ok rows => IO.println (Lean.toJson (rows.map Zcash.Runtime.WireV5.evaluate)).compress
