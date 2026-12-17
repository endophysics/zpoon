module

import Zcash.Runtime.Wire.Observation
import Zcash.Block.Supported.Exec
import Zcash.Runtime.LegacyIdentity.Sha256
import Zcash.Validation.Historical.V5ProjectionExec

namespace Zcash.Runtime.WireV5

open Lean Zcash.Encoding.Fields Zcash.Pools Zcash.Transaction Zcash.Types
open Zcash.Runtime.LegacyIdentity (decodeHex encodeHex)
open Zcash.Runtime.Wire.Observation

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
        Json.mkObj [("nullifier", toJson (wireHash spend.nullifier)), ("anchor", toJson (wireHash spend.anchor))])),
      ("outputs", toJson (body.saplingCommitments.map wireHash))]),
    ("orchard", optional (fun bundle => Json.mkObj [
      ("flags", optional (toJson ∘ UInt8.toNat) body.orchardFlags),
      ("valueBalance", toJson bundle.valueBalance),
      ("anchor", toJson (wireHash bundle.anchor)), ("proofLength", toJson bundle.proofLength),
      ("actions", toJson (bundle.actions.map fun act =>
        Json.mkObj [("nullifier", toJson (wireHash act.nullifier)), ("cmx", toJson (wireHash act.commitment))]))]) body.orchardBundle)]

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
    ("sapling", sapling bytes view.sapling), ("orchard", Json.mkObj (actionBundleFields bytes view.orchard)),
    ("nativeProjection", projection view)]

private def occurrence (view : Supported.View) (index : Nat) : Json :=
  indexedFields view.cursor.bytes index view.span [
    ("classification", toJson (classification view)),
    ("v5", match view with
      | .v5 v5 => transaction (v5.replaceSource { v5.cursor with limit := v5.span.stop })
      | _ => Json.null)]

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
public def main : IO Unit := do
  let raw ← (← IO.getStdin).readToEnd
  match Lean.Json.parse raw >>= Lean.Json.getArr? >>= fun rows => rows.mapM Zcash.Runtime.WireV5.parse with
  | .error error => throw (IO.userError error)
  | .ok rows => IO.println (Lean.toJson (rows.map Zcash.Runtime.WireV5.evaluate)).compress
