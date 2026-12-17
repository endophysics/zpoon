module

import Zcash.Block.Supported.Exec
import Zcash.Runtime.Wire.Observation
import Zcash.Validation.Historical.Exec
import Zcash.Validation.Historical.V6ProjectionExec

namespace Zcash.Runtime.WireV6

open Lean Zcash.Encoding.Fields Zcash.Pools Zcash.Transaction Zcash.Types
open Zcash.Runtime.LegacyIdentity (decodeHex encodeHex)
open Zcash.Runtime.Wire.Observation
open Zcash.Validation.Historical

private def encodedItems (appendValue : ByteArray → α → ByteArray) (rows : List α) : Json :=
  toJson (rows.map fun value => encodeHex (appendValue ByteArray.empty value))

private def materializedSapling (value : Sapling.WireV5.Value) : Json := Json.mkObj [
  ("spends", encodedItems Sapling.WireV5.Spend.append value.spends),
  ("outputs", encodedItems Sapling.WireV5.Output.append value.outputs),
  ("valueBalance", optional toJson value.balance), ("anchor", optional (toJson ∘ wireHash) value.anchor),
  ("spendProofs", toJson (value.spendProofs.map encodeHex)),
  ("spendAuthSigs", toJson (value.spendAuthSigs.map encodeHex)),
  ("outputProofs", toJson (value.outputProofs.map encodeHex)),
  ("bindingSig", optional (toJson ∘ encodeHex) value.bindingSig)]

private def materializedActions (value : Orchard.WireV5.Value) : Json := Json.mkObj [
  ("actions", encodedItems Orchard.WireV5.Action.append value.actions),
  ("tail", optional (fun tail => Json.mkObj [
    ("flags", toJson tail.flags.toNat), ("valueBalance", toJson tail.balance),
    ("anchor", toJson (wireHash tail.anchor)), ("proof", toJson (encodeHex tail.proof)),
    ("spendAuthSigs", toJson (tail.actionSigs.map encodeHex)),
    ("bindingSig", toJson (encodeHex tail.bindingSig))]) value.tail)]

private def materialized (value : V6.Value) : Json :=
  let common := value.common
  Json.mkObj [
    ("versionWord", toJson common.version.original.toNat), ("groupId", toJson common.groupId.toNat),
    ("branchId", toJson common.branchId.toNat), ("lockTime", toJson common.lockTime.toNat),
    ("expiryHeight", toJson common.expiryHeight.toNat),
    ("inputs", encodedItems Transparent.Wire.appendInput common.inputs),
    ("outputs", encodedItems Transparent.Wire.appendOutput common.outputs),
    ("sapling", materializedSapling common.sapling), ("orchard", materializedActions common.orchard),
    ("ironwood", materializedActions value.ironwood)]

private def actionFields (action : Orchard.Historical.Action) : Json :=
  Json.mkObj [("nullifier", toJson (wireHash action.nullifier)),
    ("cmx", toJson (wireHash action.commitment))]

private def outputFields (output : Zcash.Validation.Historical.Output) : Json :=
  Json.mkObj [("value", toJson output.value), ("scriptPubKey", toJson (encodeHex output.scriptPubKey))]

private def saplingSpendFields (spend : Sapling.Spend) : Json :=
  Json.mkObj [("nullifier", toJson (wireHash spend.nullifier)), ("anchor", toJson (wireHash spend.anchor))]

private def actionProjection (flags : Option UInt8) (bundle : Option Orchard.Historical.Bundle) : Json :=
  optional (fun pool => Json.mkObj [
    ("flags", optional (toJson ∘ UInt8.toNat) flags),
    ("valueBalance", toJson pool.valueBalance), ("anchor", toJson (wireHash pool.anchor)),
    ("proofLength", toJson pool.proofLength),
    ("actions", toJson (pool.actions.map actionFields))]) bundle

/-- The narrow typed comparison derives its fields from the actual pure
projection, not the native response or the checked writer. -/
private def projection (body : V6Projection.Body) : Json :=
  let view := body.view
  Json.mkObj [
    ("versionWord", toJson view.version.original.toNat), ("groupId", toJson view.groupId.toNat),
    ("branchId", toJson view.branchId.toNat), ("lockTime", toJson view.lockTime.toNat),
    ("expiryHeight", toJson view.expiryHeight.toNat),
    ("inputs", toJson (body.transparentInputs.map fun input =>
      encodeHex (Transparent.Wire.appendInput ByteArray.empty
        ⟨input.point, input.scriptSig, UInt32.ofNat input.sequence⟩))),
    ("outputs", toJson (body.transparentOutputs.map outputFields)),
    ("sapling", if view.sapling.balance.isNone then Json.null else Json.mkObj [
      ("valueBalance", toJson body.saplingBalance),
      ("spends", toJson ((body.saplingSpends.getD []).map saplingSpendFields)),
      ("outputs", toJson (body.saplingCommitments.map wireHash))]),
    ("orchard", actionProjection body.orchardFlags body.orchardBundle),
    ("ironwood", actionProjection body.ironwoodFlags body.ironwoodBundle)]

/-- A diagnostic stamp, not a transaction ID or authorization algorithm. Each
role receives a distinct tag and stamps exactly the bytes passed to it. -/
private def stamp (tag index : Nat) (bytes : ByteArray) : Hash32 :=
  let initial := (tag + 17 * index + bytes.size).toUInt64
  let checksum := bytes.data.foldl (fun (acc : UInt64) byte => acc * 257 + byte.toUInt64) initial
  BitVec.ofNat 256 (checksum.toNat + tag * 2 ^ 64 + index * 2 ^ 72)

private def roles : V6Projection.Roles :=
  ⟨stamp 1, stamp 2⟩

private def guardCode : V6Projection.GuardError → String
  | .outputsBounded => "output-ordinal"
  | .saplingAnchor => "sapling-anchor"
  | .orchardFlags => "orchard-flags"
  | .ironwoodFlags => "ironwood-flags"

private def inputFields (input : TxInput) : Json :=
  Json.mkObj [("previousHash", toJson (wireHash input.point.hash)),
    ("previousIndex", toJson input.point.index.toNat),
    ("sequence", toJson input.sequence), ("scriptSig", toJson (encodeHex input.scriptSig))]

private def joinSplitFields (joinSplit : Sprout.JoinSplit) : Json :=
  Json.mkObj [("vpubOld", toJson joinSplit.vpubOld), ("vpubNew", toJson joinSplit.vpubNew),
    ("anchor", toJson (wireHash joinSplit.anchor)),
    ("nullifiers", toJson [wireHash joinSplit.nullifiers.1, wireHash joinSplit.nullifiers.2]),
    ("commitments", toJson [wireHash joinSplit.commitments.1, wireHash joinSplit.commitments.2])]

private def assembledPool (pool : Option Orchard.Historical.Bundle) : Json :=
  optional (fun bundle => Json.mkObj [
    ("enableSpends", toJson bundle.enableSpends), ("enableOutputs", toJson bundle.enableOutputs),
    ("enableCrossAddress", toJson bundle.enableCrossAddress),
    ("valueBalance", toJson bundle.valueBalance), ("anchor", toJson (wireHash bundle.anchor)),
    ("actions", toJson (bundle.actions.map actionFields)), ("proofLength", toJson bundle.proofLength)]) pool

private def assembly (result : Except V6Projection.AssembleError Zcash.Validation.Historical.Transaction) :
    Json :=
  match result with
  | .error error => Json.mkObj [
      ("status", toJson "refused"), ("code", toJson (match error with
        | .notV6Occurrence => "not-v6-occurrence"
        | .guard guard => guardCode guard))]
  | .ok record => Json.mkObj [
      ("status", toJson "ok"), ("rawSize", toJson record.rawSize),
      ("version", toJson record.version), ("overwintered", toJson record.overwintered),
      ("groupId", toJson record.versionGroupId), ("branchId", optional toJson record.consensusBranchId),
      ("lockTime", toJson record.lockTime), ("expiryHeight", toJson record.expiryHeight),
      ("transactionIdRole", toJson (wireHash record.hash)),
      ("authorizationRole", optional (toJson ∘ wireHash) record.authDigest),
      ("inputs", toJson (record.inputs.map inputFields)), ("outputs", toJson (record.outputs.map outputFields)),
      ("joinSplits", toJson (record.joinSplits.map joinSplitFields)),
      ("saplingBalance", toJson record.saplingBalance),
      ("saplingSpends", toJson (record.saplingSpends.map saplingSpendFields)),
      ("saplingCommitments", toJson (record.saplingCommitments.map wireHash)),
      ("orchard", assembledPool record.orchard), ("ironwood", assembledPool record.ironwood),
      ("orchardContextualFlags", toJson (orchardCrossAddressCheck record).isOk),
      ("orchardCanonicalProofLength", toJson (Orchard.Historical.canonicalProofLengthValid record.orchard)),
      ("ironwoodCanonicalProofLength", toJson (Orchard.Historical.canonicalProofLengthValid record.ironwood))]

private def standaloneAssembly (body : V6Projection.Body) :
    Except V6Projection.AssembleError Zcash.Validation.Historical.Transaction := do
  let admitted ← (V6Projection.checkAdmission body).mapError V6Projection.AssembleError.guard
  return V6Projection.assemble roles (V6Projection.Scope.ofView 0 body.view) body admitted.down
    ⟨rfl, rfl, rfl⟩


private def actionRegion (bytes : ByteArray) (view : Orchard.WireV5.View) : Json :=
  Json.mkObj (("location", location view.span) :: actionBundleFields bytes view)

private def transaction (body : V6Projection.Body) (value : V6.Value)
    (record : Except V6Projection.AssembleError Zcash.Validation.Historical.Transaction) : Json :=
  let view := body.view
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
    ("sapling", sapling bytes view.sapling),
    ("orchard", actionRegion bytes view.orchard), ("ironwood", actionRegion bytes view.ironwood),
    ("nativeProjection", projection body), ("materialized", materialized value),
    ("recordConversion", assembly record)]

private def occurrence (view : Supported.View) (value : Supported.Value) (index : Nat)
    (body : Option V6Projection.Body)
    (record : Except V6Projection.AssembleError Zcash.Validation.Historical.Transaction) : Json :=
  indexedFields view.cursor.bytes index view.span [
    ("classification", toJson (classification view)),
    ("v6", match value, body with
      | .v6 fields, some original => transaction original fields record
      | _, _ => Json.null)]

private def blockOccurrences (block : Zcash.Block.Supported.View) :
    List Supported.View → Nat → List Supported.Value → List Json → List Supported.Value × List Json
  | [], _, values, observations => (values.reverse, observations.reverse)
  | view :: rest, index, values, observations =>
      let value := view.materialize
      let body := match view with
        | .v6 _ => (V6Projection.bodyAt block index).map Prod.snd
        | _ => none
      let record := match view with
        | .v6 _ => V6Projection.assembleAt roles block index
        | _ => .error .notV6Occurrence
      blockOccurrences block rest (index + 1) (value :: values)
        (occurrence view value index body record :: observations)

/- Qualification-only transforms of ordinary `Value`s. A missing seed field
is a fixture failure, never an apparent checked-write refusal. -/
private def editHead (edit : α → α) : List α → Except String (List α)
  | first :: rest => pure (edit first :: rest)
  | [] => throw "writer seed lacks its first element"

private def editTail (pool : Orchard.WireV5.Value)
    (edit : Orchard.WireV5.Tail.Value → Orchard.WireV5.Tail.Value) :
    Except String Orchard.WireV5.Value := do
  let some tail := pool.tail | throw "writer seed lacks its pool tail"
  return { pool with tail := some (edit tail) }

private def writerValue (edit : String) (value : V6.Value) : Except String V6.Value := do
  let common := value.common
  let sapling := common.sapling
  match edit with
  | "unchanged" => pure value
  | "output-max" | "output-overflow" =>
      let amount : Int := if edit == "output-max" then 2 ^ 63 - 1 else 2 ^ 63
      let outputs ← editHead (fun output => { output with value := amount }) common.outputs
      pure { value with common := { common with outputs } }
  | "orchard-balance" =>
      let orchard ← editTail common.orchard (fun tail => { tail with balance := -73 })
      pure { value with common := { common with orchard } }
  | "ironwood-min" | "ironwood-underflow" =>
      let amount : Int := if edit == "ironwood-min" then -(2 ^ 63) else -(2 ^ 63) - 1
      let ironwood ← editTail value.ironwood (fun tail => { tail with balance := amount })
      pure { value with ironwood }
  | "ironwood-proof" =>
      let ironwood ← editTail value.ironwood (fun tail => { tail with proof := ⟨#[0x6a, 0x5b, 0xac, 0x09]⟩ })
      pure { value with ironwood }
  | "sapling-absent" =>
      pure { value with common := { common with sapling := ⟨[], [], none, none, [], [], [], none⟩ } }
  | "orchard-short-ciphertext" =>
      let actions ← editHead (fun action =>
        { action with encCiphertext := action.encCiphertext.extract 0 (action.encCiphertext.size - 1) })
        common.orchard.actions
      pure { value with common := { common with orchard := { common.orchard with actions } } }
  | "sapling-short-binding" =>
      let some binding := sapling.bindingSig | throw "writer seed lacks a Sapling binding signature"
      pure { value with common := { common with sapling :=
        { sapling with bindingSig := some (binding.extract 0 (binding.size - 1)) } } }
  | "orchard-missing-tail" =>
      pure { value with common := { common with orchard := { common.orchard with tail := none } } }
  | "ironwood-unexpected-tail" =>
      let ironwood ← editTail value.ironwood (fun tail => { tail with actionSigs := [] })
      pure { value with ironwood := { ironwood with actions := [] } }
  | "sapling-unexpected-anchor" =>
      pure { value with common := { common with sapling := { sapling with anchor := some Hash32.zero } } }
  | "ironwood-missing-action-signature" =>
      let ironwood ← editTail value.ironwood (fun tail => { tail with actionSigs := [] })
      pure { value with ironwood }
  | "sapling-missing-output-proof" =>
      pure { value with common := { common with sapling := { sapling with outputProofs := [] } } }
  | "wrong-group" =>
      pure { value with common := { common with groupId := V5.nu5GroupId } }
  | _ => throw "unknown checked writer edit"

private structure Request where
  id : String
  mode : String
  cursor : Cursor
  budget : Option V6.Budget
  writerEdit : Option String

private def number (json : Json) (name : String) : Except String Nat :=
  json.getObjVal? name >>= Json.getNat?

private def checkKeys (json : Json) (keys : List String) : Except String Unit := do
  let object ← json.getObj?
  if !object.foldl (init := true) (fun ok key _ => ok && keys.contains key) then
    throw "unexpected request field"

private def parseBudget (json : Json) : Except String V6.Budget := do
  checkKeys json ["inputs", "outputs", "spends", "saplingOutputs", "actions", "orchardProofBytes",
    "ironwoodActions", "ironwoodProofBytes"]
  pure ⟨← number json "inputs", ← number json "outputs", ← number json "spends",
    ← number json "saplingOutputs", ← number json "actions", ← number json "orchardProofBytes",
    ← number json "ironwoodActions", ← number json "ironwoodProofBytes"⟩

private def parse (json : Json) : Except String Request := do
  checkKeys json ["id", "bytes", "start", "limit", "mode", "budget", "edit"]
  let id ← (← json.getObjVal? "id").getStr?
  if id.isEmpty || id.utf8ByteSize > 4096 then throw "invalid request ID"
  let mode ← (← json.getObjVal? "mode").getStr?
  unless ["prefix", "exact", "dispatch", "block", "writer"].contains mode do throw "invalid observation mode"
  let edit ← match json.getObjVal? "edit" with
    | .error _ => if mode == "writer" then throw "missing checked writer edit" else pure none
    | .ok value =>
        unless mode == "writer" do throw "value edits require checked writer mode"
        some <$> value.getStr?
  let source ← json.getObjVal? "bytes"
  let hex ← source.getStr?
  if hex.utf8ByteSize > 2 * 2_100_000 then throw "backing source exceeds observation limit"
  let bytes ← decodeHex source
  let start ← number json "start"
  let limit ← number json "limit"
  let budget ← match json.getObjVal? "budget" with
    | .error _ => pure none
    | .ok value => do
      unless mode == "prefix" || mode == "exact" do throw "explicit budgets require a V6 transaction mode"
      some <$> parseBudget value
  pure ⟨id, mode, ⟨bytes, start, limit⟩, budget, edit⟩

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
  | "writer" =>
      match V6.decodeExact req.cursor with
      | .error error => refuse req (v6Failure error)
      | .ok view =>
          match writerValue (req.writerEdit.getD "") view.materialize with
          | .error _ => refuse req ("observer", "writer-fixture")
          | .ok candidate =>
              match V6.encode candidate with
              | none => refuse req ("writer", "not-representable")
              | some bytes => response req "ok" [("serialized", toJson (encodeHex bytes))]
  | "block" =>
      match Zcash.Block.Supported.decodeExact req.cursor with
      | .ok block =>
          let (values, rows) := blockOccurrences block block.transactions 0 [] []
          success req block.span.stop (Zcash.Block.Supported.encode ⟨block.header.materialize, values⟩)
            (Json.mkObj [("header", slice block.cursor.bytes block.header.span),
              ("count", scalar block.cursor.bytes block.countSpan block.transactions.length),
              ("transactions", toJson rows)])
      | .error (.malformed error) => refuse req (fieldFailure error)
      | .error (.transaction index error) => refuse req (supportedFailure error) (some index)
      | .error .resourceRefused => refuse req ("resource", "budget")
  | "dispatch" =>
      match Supported.decodeExact req.cursor with
      | .ok view =>
          let value := view.materialize
          let body := match view with
            | .v6 tx => some (V6Projection.fields tx)
            | _ => none
          let record := body.elim (.error .notV6Occurrence) standaloneAssembly
          success req view.span.stop (Supported.encode value) (occurrence view value 0 body record)
      | .error error => refuse req (supportedFailure error)
  | _ =>
      let budget := req.budget.getD (V6.Budget.forCursor req.cursor)
      let result := if req.mode == "exact" then
        (V6.decodeExactWithBudget budget req.cursor).map fun view => (view, view.next)
      else V6.decodePrefixWithBudget budget req.cursor
      match result with
      | .ok (view, next) =>
          let value := view.materialize
          let body := V6Projection.fields view
          success req next.position (V6.encode value) (transaction body value (standaloneAssembly body))
      | .error error => refuse req (v6Failure error)

private def maxBatchBytes : Nat := 16 * 1024 * 1024

private def readBatch (stream : IO.FS.Stream) : Nat → ByteArray → IO ByteArray
  | 0, _ => throw (IO.userError "request batch exceeds observation limit")
  | fuel + 1, bytes => do
      let part ← stream.read (min 65_536 (maxBatchBytes + 1 - bytes.size)).toUSize
      if part.isEmpty then return bytes
      let total := bytes.fastAppend part
      if total.size > maxBatchBytes then throw (IO.userError "request batch exceeds observation limit")
      readBatch stream fuel total

def run : IO Unit := do
  let bytes ← readBatch (← IO.getStdin) (maxBatchBytes / 65_536 + 2) ByteArray.empty
  let some raw := String.fromUTF8? bytes | throw (IO.userError "non-UTF-8 request batch")
  match Json.parse raw >>= Json.getArr? >>= fun rows => rows.mapM parse with
  | .error error => throw (IO.userError error)
  | .ok rows => IO.println (toJson (rows.map evaluate)).compress

end Zcash.Runtime.WireV6

public def main : IO Unit := Zcash.Runtime.WireV6.run
