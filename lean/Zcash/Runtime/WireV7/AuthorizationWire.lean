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
def request (j : Job) : Json :=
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
  Json.mkObj [("scope",scope),("pool",.str pool),("revision",.str revision),("bundle",body)]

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
    if line != j.compress || (← j.getObjVal? "request") != request job then throw "echo"
    if let .ok reason := j.getObjVal? "rejected" then
      exactSize j 2
      if (← reason.getStr?).isEmpty then throw "reason"
      throw "representation"
    exactSize j 3
    let key ← readWord (← j.getObjVal? "derived")
    let calls ← (← (← j.getObjVal? "calls").getArr?).toList.mapM readReceipt
    answers := answers.push ⟨job,key,calls⟩
    evidence := evidence.push j
  return (answers.toList,evidence.toList)

end Zcash.Runtime.WireV7.AuthorizationWire
