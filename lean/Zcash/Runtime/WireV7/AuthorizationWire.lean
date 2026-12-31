module

public import Zcash.Experimental.NU8.Authorization.Shielded.Coverage
public import Zcash.Runtime.TypedCoinReport

public section

namespace Zcash.Runtime.WireV7.AuthorizationWire
open Lean Zcash.Types Zcash.Encoding.Fields Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Runtime.WireV7.Transport

private def hex (b : ByteArray) : Json := .str (encodeHex b)
private def word (x : Hash32) := hex x.toWireBytes
private def auth (a : SignedSite) := Json.mkObj [
  ("message",hex a.message.val),("signature",hex a.signature)]

private def sapling (p : SaplingPlan) : Json :=
  let raw := p.source.owner.authCursor.bytes
  let spends := p.spends.map fun s => Json.mkObj [
    ("cv",word s.effect.cv),("nf",word s.effect.nullifier),("rk",word s.effect.rk),
    ("proof",hex (s.proof.extract raw)),("auth",auth s.auth)]
  let outputs := p.outputs.map fun o => Json.mkObj [
    ("cv",word o.effect.cv),("cmu",word o.effect.cmu),("epk",word o.effect.ephemeralKey),
    ("proof",hex (o.proof.extract raw))]
  Json.mkObj [("balance",toJson p.source.owner.balance),
    ("anchor",optional (fun a => hex (a.extract raw)) p.source.body.auth.anchor),
    ("spends",toJson spends),("outputs",toJson outputs),("binding",auth p.binding)]

private def actions (p : ActionPlan) : Json :=
  let raw := p.source.owner.authCursor.bytes
  let rows := p.actions.map fun a => Json.mkObj [
    ("cv",word a.effect.cv),("nf",word a.effect.nullifier),("rk",word a.effect.rk),
    ("cmx",word a.effect.cmx),("epk",word a.effect.ephemeralKey),("auth",auth a.auth)]
  Json.mkObj [("balance",toJson p.source.owner.balance),
    ("anchor",hex (p.source.body.auth.anchor.extract raw)),
    ("flags",optional (fun f => toJson f.toNat) p.source.body.effects.flags),
    ("actions",toJson rows),("proof",hex (p.source.body.auth.proof.extract raw)),("binding",auth p.binding)]

/-- The selected job is not inferred from equal points, equal messages or an
untrusted request identifier. Include the map ordinals and physical intervals. -/
def requestOwned (j : Job) (binding : Option Json) : Json :=
  let o := j.bundle.owner
  let (pool,revision,body,proofs) : String × String × Json × List Span := match j.bundle with
    | .sapling p => ("sapling","Sapling",sapling p,
        p.spends.map Spend.proof ++ p.outputs.map Output.proof)
    | .protocol p => ((match p.pool with | .orchard => "orchard" | .ironwood => "ironwood"),
        "PostNu6_3",actions p,[p.source.body.auth.proof])
  let scope := Json.mkObj [
    ("cut",TypedCoinReport.renderCut j.cut),("job",dec j.tag),("ordinal",dec j.ordinal),
    ("epoch",dec o.envelope.header.branch),("txid",hex j.txid.val),("auth",hex j.auth.val),
    ("source",toJson [dec o.envelope.cursor.position,dec o.envelope.cursor.limit]),
    ("key",toJson [dec o.key.typeId,dec o.key.variant]),
    ("effect",toJson [dec o.effect.1,span o.effect.2.item.body]),
    ("authorization",toJson [dec o.auth.1,span o.auth.2.item.body]),
    ("delta",optional (fun (d : Zcash.Transaction.V7.Shielded.Occurrence Int) =>
      toJson [dec d.1,dec d.2.start,signed d.2.item.body]) o.delta),
    ("proofs",toJson (proofs.map span)),
    ("records",toJson (j.bundle.signed.map fun (s : SignedSite) =>
      [span s.site.record.info,span s.site.record.signature]))]
  let scope := binding.elim scope (scope.setObjVal! "owner")
  Json.mkObj [("scope",scope),("pool",.str pool),("revision",.str revision),("bundle",body)]

def request (j : Job) : Json := requestOwned j none

private def readWord (j : Json) : Except String Hash32 := do
  let some w := Hash32.ofWireBytes (← decodeHex j) | throw "word"
  return w

private def readRole (r : Json) : Except String Role := do
  let index ← r.getObjVal? "index"
  match ← (← r.getObjVal? "role").getStr? with
  | "spendProof" => return .spendProof (← index.getNat?)
  | "outputProof" => return .outputProof (← index.getNat?)
  | "spendSignature" => return .spendSignature (← index.getNat?)
  | "actionSignature" => return .actionSignature (← index.getNat?)
  | "aggregateProof" => if index.isNull then return .aggregateProof else throw "index"
  | "binding" => if index.isNull then return .binding else throw "index"
  | _ => throw "role"

private def exactSize (j : Json) (n : Nat) : Except String Unit := do
  if (← j.getObj?).size != n then throw "object"

/-- A native invalidity assertion is trusted only for the listed primitive
encoding checks, and only at an existing field of the exactly echoed request.
This checks attribution, not the native cryptographic implementation. -/
def refusal (request failure : Json) : Except String String := do
  exactSize failure 5
  let kind ← failure.getObjValAs? String "kind"
  let code ← failure.getObjValAs? String "code"
  let site ← failure.getObjVal? "site"
  let index ← failure.getObjVal? "index"
  let _ ← failure.getObjValAs? String "detail"
  if kind != "invalid" then
    unless site.isNull && index.isNull do throw "failure location"
    match kind, code with
    | "unsupported", "capability" => return "unsupported"
    | "operational", "unavailable" => return "operational"
    | "provider", "malformed" => return "provider"
    | _, _ => throw "failure category"
  let pool ← request.getObjValAs? String "pool"
  let bundle ← request.getObjVal? "bundle"
  let name ← site.getStr?
  let action := pool == "orchard" || pool == "ironwood"
  let allowed :=
    match code, name with
    | "field-encoding", "anchor" => pool == "sapling" || action
    | "field-encoding", "outputs.cmu" => pool == "sapling"
    | "field-encoding", "actions.nf" | "field-encoding", "actions.cmx" => action
    | "point-encoding", "spends.cv" | "point-encoding", "spends.rk"
    | "point-encoding", "outputs.cv" | "point-encoding", "outputs.epk"
    | "small-order", "spends.cv" | "small-order", "spends.rk"
    | "small-order", "outputs.cv" | "small-order", "outputs.epk"
    | "proof-encoding", "spends.proof" | "proof-encoding", "outputs.proof" => pool == "sapling"
    | "point-encoding", "actions.cv" | "point-encoding", "actions.rk"
    | "point-encoding", "actions.epk" | "identity", "actions.rk"
    | "identity", "actions.epk" => action
    | "proof-length", "proof" | "flags", "flags" => action
    | _, _ => false
  unless allowed do throw "failure code or site"
  let value ← match name.splitOn "." with
    | [field] => do
      unless index.isNull do throw "failure index"
      bundle.getObjVal? field
    | [collection, field] => do
      let i ← index.getNat?
      let rows ← (← bundle.getObjVal? collection).getArr?
      let some row := rows[i]? | throw "failure index"
      row.getObjVal? field
    | _ => throw "failure site"
  if name == "flags" then
    let _ ← value.getNat?
  else
    let raw ← decodeHex value
    unless name == "proof" || raw.size == (if code == "proof-encoding" then 192 else 32) do
      throw "failure input"
  return "invalid"

private def readArgs (j : Json) : Except String Arguments := do
  match ← (← j.getObjVal? "kind").getStr? with
  | "proof" =>
    exactSize j 3
    let rows ← (← (← j.getObjVal? "instances").getArr?).toList.mapM fun row => do
      (← row.getArr?).toList.mapM readWord
    return .proof rows (← decodeHex (← j.getObjVal? "proof"))
  | "signature" =>
    exactSize j 4
    let msg ← decodeHex (← j.getObjVal? "message")
    if h : msg.size = 32 then
      return .signature (← readWord (← j.getObjVal? "key")) ⟨msg,h⟩ (← decodeHex (← j.getObjVal? "signature"))
    else throw "message"
  | _ => throw "kind"

private def readReceipt (j : Json) : Except String Receipt := do
  exactSize j 4
  return ⟨⟨← readRole j, ← readArgs (← j.getObjVal? "args")⟩, ← (← j.getObjVal? "accepted").getBool?⟩

/-- Sorted, compact worker output also rejects ambiguous duplicate fields. -/
def decode (jobs : List Job) (output : String) : Except String (List Answer × List Json) := do
  let lines := output.splitOn "\n"
  if lines.getLast? != some "" || lines.length != jobs.length + 1 then throw "cardinality"
  let mut answers := #[]
  let mut evidence := #[]
  for job in jobs, line in lines do
    let j ← Json.parse line
    if line != j.compress then throw "malformed"
    if (← j.getObjVal? "request") != request job then throw "foreign"
    if let .ok failure := j.getObjVal? "failure" then
      exactSize j 2
      let category ← refusal (request job) failure
      throw (if category == "invalid" then "representation" else category)
    exactSize j 3
    let key ← readWord (← j.getObjVal? "derived")
    let calls ← (← (← j.getObjVal? "calls").getArr?).toList.mapM readReceipt
    answers := answers.push ⟨job,key,calls⟩
    evidence := evidence.push j
  return (answers.toList,evidence.toList)

end Zcash.Runtime.WireV7.AuthorizationWire
