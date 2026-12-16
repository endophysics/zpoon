import Zcash.Runtime.WireV7.Transport
import Zcash.Transaction.Digest.V7.Exec
import Zcash.Transaction.Digest.V7.Reconstruction

/-! Experimental transaction construction only. Supplied output data, epoch
and actual legacy demands are not authenticated by this transport. -/
namespace Zcash.Runtime.WireV7.DigestProbe
open Lean Zcash.Types Zcash.Encoding.Fields Zcash.Transaction.Digest.V7
open Zcash.Primitives.Blake2b256 Zcash.Runtime.WireV7.Transport

private def number (j : Json) (name : String) := j.getObjVal? name >>= Json.getNat?
private def bytes (j : Json) (name : String) := j.getObjVal? name >>= decodeHex
private def hex (b : ByteArray) := toJson (encodeHex b)

private def wire (j : Json) (name : String) : Except String Hash32 := do
  let some word := Hash32.ofWireBytes (← bytes j name) | throw "expected 32 wire bytes"
  return word

private def point (j : Json) : Except String OutPoint := do
  let i ← number j "index"
  unless i < 2^32 do throw "outpoint index exceeds uint32"
  return ⟨← wire j "hash", i.toUInt32⟩

private def byte (j : Json) (name : String) : Except String UInt8 := do
  let n ← number j name
  unless n < 256 do throw "expected byte"
  return n.toUInt8

private def coins (j : Json) : Except String Coins := do
  let legacy ← (← (← j.getObjVal? "legacy").getArr?).mapM fun x => do
    let value ← (← x.getObjVal? "value").getInt?
    return LegacySpentCoin.mk (← point x) ⟨value, ← bytes x "script"⟩
  let pq ← (← (← j.getObjVal? "pq").getArr?).mapM fun x => do
    let value ← (← x.getObjVal? "value").getInt?
    return PQSpentCoin.mk (← point x) ⟨value, ← byte x "format", ← byte x "scheme", ← wire x "commitment"⟩
  return ⟨← number j "occurrence", legacy.toList, pq.toList⟩

private def kindName : Kind → String
  | .legacy => "legacy" | .pq => "pq" | .spend => "spend" | .action => "action" | .binding => "binding"

private def siteId (j : Json) : Except String SiteId := do
  let name ← j.getObjValAs? String "kind"
  let some kind := [Kind.legacy, .pq, .spend, .action, .binding].find? (kindName · == name)
    | throw "unknown signing-site kind"
  return ⟨⟨← number j "type", ← number j "variant"⟩, kind, ← j.getObjValAs? (Option Nat) "index"⟩

private def siteFields (s : Site) :=
  [("type", toJson s.id.key.typeId), ("variant", toJson s.id.key.variant),
   ("kind", toJson (kindName s.id.kind)), ("index", toJson s.id.index), ("info", hex s.info)]

private def roles := #["header", "deltas", "prevouts", "sequence", "outputs", "pqEffects", "transparent",
  "coinbase", "spendCompact", "spendNoncompact", "spends", "outputCompact", "outputMemos",
  "outputNoncompact", "saplingOutputs", "sapling", "orchardCompact", "orchardMemos", "orchardNoncompact",
  "orchard", "ironwoodCompact", "ironwoodMemos", "ironwoodNoncompact", "ironwood", "effects", "txid",
  "pqAuth", "transparentAuth", "saplingAuth", "orchardAuth", "ironwoodAuth", "auths", "auth", "amounts",
  "scripts", "pqSpent", "signature"]

private def observation (o : Observation) : Except String Json := do
  let r := o.request
  let some name := roles[r.index]? | throw "unknown digest role"
  unless r.stage = .primitive ∧ r.index = Staged.roleIndex o.role do throw "incorrect primitive role"
  return Json.mkObj [("role", toJson name), ("person", hex r.personalization.val),
    ("job", toJson r.job), ("occurrence", toJson r.occurrence), ("version", toJson r.version),
    ("signingRequest", toJson r.signingRequest), ("input", hex r.input), ("digest", hex o.digest.val)]

private def success (id route : String) (out : Computed) : Except String Json := do
  let q := out.query
  let rows := out.work.elim [] Prod.snd
  unless rows.length = out.result.signatures.length do throw "wrong signing cardinality"
  let signatures := rows.zipWith (fun s d => Json.mkObj (siteFields s.site ++
    [("context", hex s.context), ("digest", hex d.val)])) out.result.signatures
  let trace ← out.result.trace.mapM observation
  return Json.mkObj [("id", toJson id), ("status", toJson "ok"), ("route", toJson route),
    ("job", toJson q.scope.job), ("occurrence", toJson q.scope.occurrence),
    ("start", toJson q.cursor.position), ("limit", toJson q.cursor.limit),
    ("branch", toJson out.view.envelope.header.branch), ("contextual", toJson q.branch.isSome),
    ("reconstructed", hex (fields out.view).reassemble), ("txid", hex out.result.txid.val),
    ("auth", hex out.result.auth.val), ("sites", toJson ((inventory out.view).map (Json.mkObj ∘ siteFields))),
    ("signatures", toJson signatures), ("trace", toJson trace)]

private def failure (id : String) (err : Zcash.Transaction.Digest.V7.Error) : Json :=
  let reason := match err with
    | .source .envelope => "envelope" | .source (.unsupported _) => "unsupported"
    | .source .payload => "payload" | .source .budget | .provider .budget => "budget"
    | .branch => "branch" | .signing .coins => "coins" | .signing .site => "site"
    | .signing .metadata => "metadata" | .signing .overflow => "overflow" | .signing .suffix => "suffix"
    | .provider .transport => "transport" | .provider (.batch .inputLimit) => "budget"
    | .provider (.batch .wrongCardinality) => "wrongCardinality"
    | .provider (.batch .requestMismatch) => "requestMismatch"
    | .provider (.batch .digestWidth) => "digestWidth"
  let details := match err with
    | .source (.unsupported k) => [("key", Json.mkObj [("type", toJson k.typeId), ("variant", toJson k.variant)])]
    | _ => []
  Json.mkObj ([("id", toJson id), ("status", toJson "error"), ("error", toJson reason)] ++ details)

/-- Corrupt real local replies before the same checked consumer used without
faults. Batch ordering and signing identity are challenged on the final batch. -/
private def exchange (fault : Option String) : Staged.Exchange := fun requests => do
  if fault = some "transport" then throw ()
  let replies ← concreteExchange requests
  let some name := fault | return replies
  let first :: tail := replies | return replies
  let r := first.request
  if r.signingRequest.isNone && ["swap", "omit", "extra", "signing"].contains name then return replies
  match name with
  | "swap" => return replies.reverse
  -- Keep the matched prefix intact so these isolate the cardinality check.
  | "omit" => return replies.dropLast
  | "extra" => return replies ++ [first]
  | "width" => return { first with digest := first.digest.push 0 } :: tail
  | _ =>
    let changed := match name with
      | "job" => { r with job := r.job + 1 }
      | "occurrence" => { r with occurrence := r.occurrence + 1 }
      | "role" => { r with index := r.index + 1 }
      | "version" => { r with version := some 6 }
      | "signing" => { r with signingRequest := none }
      | "input" => { r with input := r.input.push 0 }
      | _ => { r with personalization := Zcash.Transaction.Digest.V5.domain "ZTxIdVPDeltaHash" }
    return { first with request := changed } :: tail

private def expandTransparent (view : Joined) (supplied : Coins) (kind : String) (count : Nat) :
    Except SignError (Joined × Coins × Kind) := do
  let some t := view.transparent | throw .site
  let some auth := t.body.auth | throw .site
  let effects := t.body.effects
  if kind == "legacy" then
    let some input := effects.inputs.head? | throw .site
    let some record := auth.legacy.head? | throw .site
    let some coin := supplied.legacy.head? | throw .coins
    let effects := { effects with inputs := List.replicate count input }
    let auth := { auth with legacy := List.replicate count record }
    let t := { t with body := { t.body with effects := effects, auth := some auth } }
    pure ({ view with transparent := some t },
      { supplied with legacy := List.replicate count coin }, Kind.legacy)
  else
    let some input := effects.pqInputs.head? | throw .site
    let some record := auth.pq.head? | throw .site
    let some coin := supplied.pq.head? | throw .coins
    let effects := { effects with pqInputs := List.replicate count input }
    let auth := { auth with pq := List.replicate count record }
    let t := { t with body := { t.body with effects := effects, auth := some auth } }
    pure ({ view with transparent := some t },
      { supplied with pq := List.replicate count coin }, Kind.pq)

/-- Representational component witness: the repeated entries are not a
network-valid transaction. The original source and supplied coins are checked
before constructing the synthetic component. -/
private def transparentIndex (id : String) (j : Json) : Except String Json := do
  let kind ← j.getObjValAs? String "kind"
  unless kind == "legacy" || kind == "pq" do throw "unknown transparent kind"
  let index ← number j "index"
  let count ← number j "count"
  unless count ≤ 65537 do throw "component count exceeds observation limit"
  let c : Cursor := ⟨← bytes j "source", ← number j "start", ← number j "limit"⟩
  let occurrence ← number j "occurrence"
  let _ ← number j "job"
  let view ← match decode (← number j "budget") c with
    | .ok view => pure view
    | .error e => return failure id (.source e)
  let branch ← j.getObjValAs? (Option Nat) "branch"
  unless Agrees branch view.envelope.header.branch do return failure id .branch
  let .ok supplied := coins (← j.getObjVal? "coins") | return failure id (.signing .coins)
  unless CoinsMatch view occurrence supplied do return failure id (.signing .coins)
  let some t := view.transparent | return failure id (.signing .site)
  let (synthetic, expanded, siteKind) ← match expandTransparent view supplied kind count with
    | .ok result => pure result
    | .error e => return failure id (.signing e)
  let site : SiteId := ⟨t.owner.key, siteKind, some index⟩
  match select synthetic occurrence expanded (.one site) with
  | .error e => return failure id (.signing e)
  | .ok [row] => return Json.mkObj [("id", toJson id), ("status", toJson "ok"),
      ("kind", toJson kind), ("index", toJson index), ("context", hex row.context)]
  | .ok _ => throw "wrong signing cardinality"

private def observe (j : Json) : Except String Json := do
  let id ← j.getObjValAs? String "id"
  let op ← j.getObjValAs? String "op"
  if op = "index" then
    let some b := indexBytes (← number j "index") | return failure id (.signing .overflow)
    return Json.mkObj [("id", toJson id), ("status", toJson "ok"), ("encoding", hex b)]
  if op = "transparent-index" then return ← transparentIndex id j
  let name ← j.getObjValAs? String "route"
  let fault ← j.getObjValAs? (Option String) "fault"
  if let some f := fault then
    unless name == "staged" && ["swap", "omit", "extra", "width", "job", "occurrence", "role", "version",
      "signing", "input", "person", "transport"].contains f do throw "invalid reply challenge"
  let c : Cursor := ⟨← bytes j "source", ← number j "start", ← number j "limit"⟩
  let scope : Scope := ⟨← number j "job", ← number j "occurrence"⟩
  let mut operation := Operation.roots
  if op != "roots" then
    let .ok supplied := coins (← j.getObjVal? "coins") | return failure id (.signing .coins)
    let selection ← match op with
      | "all" => pure Selection.all
      | "one" => pure (Selection.one (← siteId (← j.getObjVal? "site")))
      | "demand" => pure (Selection.demand (← siteId (← j.getObjVal? "site")) (← bytes j "signature"))
      | _ => throw "unknown operation"
    operation := .sign supplied selection
  let q : Query := ⟨c, scope, ← number j "budget", ← j.getObjValAs? (Option Nat) "branch", operation⟩
  let result ← match name with
    | "pure" => pure (construct (.direct Zcash.Primitives.Blake2b256.hash) q)
    | "staged" => pure (construct (.checked (exchange fault)) q)
    | "concrete" => pure (concrete q)
    | _ => throw "unknown provider route"
  match result with
  | .ok out => success id name out
  | .error e => return failure id e

def run : IO Unit := runBatch observe
end Zcash.Runtime.WireV7.DigestProbe

def main : IO Unit := Zcash.Runtime.WireV7.DigestProbe.run
