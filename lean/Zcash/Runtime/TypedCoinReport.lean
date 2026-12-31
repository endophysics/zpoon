module

public import Zcash.Experimental.NU8.Coins.Exec
public import Zcash.Runtime.FeesProfile
public import Zcash.Runtime.WireV7.DigestObservation
public import Zcash.Runtime.NU8Report
import all Zcash.Runtime.WireV7.DigestObservation
public import Zcash.Runtime.Historical.Protocol
meta import Zcash.Experimental.NU8.Coins.Exec
meta import Zcash.Runtime.FeesProfile
meta import Zcash.Runtime.WireV7.DigestObservation
meta import Zcash.Runtime.Historical.Protocol

public section

namespace Zcash.Runtime.TypedCoinReport
open Lean Zcash.Types Zcash.Network.Historical Zcash.Encoding.Fields
open Zcash.Experimental.NU8.Coins Zcash.Accounting.PoolEffects Zcash.Transaction.V7
open Zcash.Runtime.WireV7.Transport

private def values {α} (b : Coordinates α) : List α :=
  [b.transparent,b.sprout,b.sapling,b.orchard,b.ironwood]

private def renderPoint (p : OutPoint) : Json := Json.mkObj [
  ("hash",toJson (encodeHex p.hash.toWireBytes)),("index",dec p.index.toNat)]

private def renderCoin (c : Coin) : Json := Json.mkObj (
  [("hash",toJson (encodeHex c.point.hash.toWireBytes)),("index",dec c.point.index.toNat),
   ("value",signed c.payload.value),("created",dec c.created),("coinbase",toJson c.coinbase),
   ("version",signed c.version),("creator",optional dec c.creator)] ++ match c.payload with
  | .legacy o => [("kind",.str "legacy"),("script",toJson (encodeHex o.scriptPubKey))]
  | .pq o => [("kind",.str "pq"),("format",dec o.format.toNat),("scheme",dec o.scheme.toNat),
      ("commitment",toJson (encodeHex o.commitment.toWireBytes))])

def renderSpent (r : Resolved) : Json := toJson (r.spent.map renderCoin)

def renderCut (k : Zcash.Experimental.NU8.Fees.Cut) : Json := Json.mkObj [
  ("profile",toJson k.profile),("revision",toJson k.revision),("activation",optional dec k.activation),
  ("maxSubsidy",signed k.maxSubsidy),("parentId",toJson (encodeHex k.parentId)),
  ("parent",dec k.parent),("height",dec k.height)]

def renderParent (p : Parent) : Json := Json.mkObj [
  ("context",renderCut p.economics.cut),
  ("balances",toJson ((values p.economics.balances.physical ++
    [p.economics.balances.deferred,p.economics.balances.fdldf]).map signed)),
  ("reserve",signed p.economics.reserve),
  ("entries",toJson (p.entries.map fun (k,c) => Json.mkObj [("key",renderPoint k),("coin",renderCoin c)]))]

private def deltaMap (v : Envelope.View) : Json := toJson (v.deltas.map fun l =>
  [dec l.item.key.typeId,dec l.item.key.variant,signed l.item.body,dec l.start,dec l.valueSpan.stop])

private def economics : Zcash.Experimental.NU8.Fees.Detail → Json
  | .modern v _ (some b) => Json.mkObj [("height",dec b.height),("subsidy",signed b.subsidy),
      ("deposits",toJson (b.deposits.map fun (k,n) => [dec k,signed n])),
      ("span",optional (fun x => span x.2.item.body) (v.join 1).effect)]
  | _ => .null

private def checked (q : Proposal) : Except String Unit := do
  let mut signatures := q.signatures
  let mut rows := q.rows
  for _ in q.economics.rows do
    let s :: more := signatures | break
    let _ :: remaining := rows | break
    if let some x := s then Zcash.Runtime.WireV7.DigestObservation.check x
    signatures := more
    rows := remaining

private def render (id : String) (parent : Parent) (q : Proposal) : Json := Id.run do
  let e := q.economics
  let b := e.parent
  let r := e.change
  let mut after := b.balances.physical
  let mut rows := #[]
  for ((row, signature), resolved) in (e.rows.zip q.signatures).zip q.rows do
    let d := row.detail
    after := after.add row.flows.deltas
    let signing := match signature with
      | none => .null
      | some x => Zcash.Runtime.WireV7.DigestObservation.render id "concrete" x
    rows := rows.push (Json.mkObj [("ordinal",dec resolved.frame.request.ordinal),
      ("txid",toJson (encodeHex resolved.frame.txid.toWireBytes)),
      ("version",dec resolved.frame.version),("coinbase",toJson resolved.frame.coinbase),
      ("spent",renderSpent resolved),
      ("created",toJson ((creations b.cut.height resolved.frame).map renderCoin)),
      ("signing",signing),("fee",signed d.paid),("voluntary",signed d.voluntary),
      ("flows",toJson ((values row.flows).map fun f => [signed f.release,signed f.deposit])),
      ("grossIn",signed (Deltas.total (row.flows.map Flow.release))),
      ("grossOut",signed (Deltas.total (row.flows.map Flow.deposit))),
      ("after",toJson ((values after).map signed)),
      ("deltas",match d with | .old _ => .null | .modern v .. => deltaMap v),
      ("economics",economics d)])
  let fees := (e.rows.drop 1 |>.map fun x => x.detail.paid).sum
  let removals := (e.rows.map fun x => x.detail.voluntary).sum
  let firstVoluntary := (e.rows.head?.map fun x => x.detail.voluntary).getD 0
  return Json.mkObj [("id",toJson id),("parent",renderParent parent),("scope",.str "conditional-coins"),
    ("inventory",toJson (q.inventory.toList.map (renderCoin ∘ Prod.snd))),("rows",.arr rows),
    ("grossFees",signed fees),("voluntary",signed removals),("coinbaseVoluntary",signed firstVoluntary),
    ("mandatory",signed r.base.feeContribution),("miner",signed r.base.minerFees),
    ("scheduled",signed r.scheduled),("additional",signed r.base.additionalSubsidy),
    ("subsidy",signed r.subsidy),("deposits",signed e.funding.total),
    ("afterPayout",signed (b.reserve-r.base.additionalSubsidy)),
    ("afterFees",signed r.base.childReserve),("childReserve",signed r.child),
    ("physicalDelta",signed (e.after.physical.total-b.balances.physical.total)),
    ("issuedDelta",signed (e.after.issued-b.balances.issued)),("reserveDelta",signed (r.child-b.reserve)),
    ("balances",toJson ((values e.after.physical ++ [e.after.deferred,e.after.fdldf]).map signed))]

def report (id : String) (parent : Parent) (q : Proposal) : Except String Json :=
  (checked q).map fun _ => render id parent q

open NU8Report (Document array object value json)

private def coinDocument (c : Coin) : Document := object (
  [("hash",NU8Report.hex c.point.hash.toWireBytes),("index",json (dec c.point.index.toNat)),
   ("value",json (signed c.payload.value)),("created",json (dec c.created)),("coinbase",value c.coinbase),
   ("version",json (signed c.version)),("creator",json (optional dec c.creator))] ++ match c.payload with
  | .legacy o => [("kind",value "legacy"),("script",NU8Report.hex o.scriptPubKey)]
  | .pq o => [("kind",value "pq"),("format",json (dec o.format.toNat)),("scheme",json (dec o.scheme.toNat)),
      ("commitment",NU8Report.hex o.commitment.toWireBytes)])

private def parentDocument (p : Parent) : Document := object [
  ("context",json (renderCut p.economics.cut)),
  ("balances",value ((values p.economics.balances.physical ++
    [p.economics.balances.deferred,p.economics.balances.fdldf]).map signed)),
  ("reserve",json (signed p.economics.reserve)),("entries",array fun emit => do
    for (k,c) in p.entries do emit (object [("key",json (renderPoint k)),("coin",coinDocument c)]))]

private def renderDocument (id : String) (parent : Parent) (q : Proposal) : Document :=
  let e := q.economics
  let b := e.parent
  let r := e.change
  let rows := array fun emit => do
    let mut after := b.balances.physical
    let mut signatures := q.signatures
    let mut resolved := q.rows
    for row in e.rows do
      let signature :: more := signatures | break
      let x :: rest := resolved | break
      signatures := more
      resolved := rest
      let d := row.detail
      after := after.add row.flows.deltas
      let signing := match signature with
        | none => json .null
        | some y => Zcash.Runtime.WireV7.DigestObservation.renderDocument id "concrete" y
      emit (object [("ordinal",json (dec x.frame.request.ordinal)),
        ("txid",NU8Report.hex x.frame.txid.toWireBytes),
        ("version",json (dec x.frame.version)),("coinbase",value x.frame.coinbase),
        ("spent",array fun put => do for c in x.spent do put (coinDocument c)),
        ("created",array fun put => do for c in creations b.cut.height x.frame do put (coinDocument c)),
        ("signing",signing),("fee",json (signed d.paid)),("voluntary",json (signed d.voluntary)),
        ("flows",value ((values row.flows).map fun f => [signed f.release,signed f.deposit])),
        ("grossIn",json (signed (Deltas.total (row.flows.map Flow.release)))),
        ("grossOut",json (signed (Deltas.total (row.flows.map Flow.deposit)))),
        ("after",value ((values after).map signed)),
        ("deltas",json (match d with | .old _ => .null | .modern v .. => deltaMap v)),
        ("economics",json (economics d))])
  let fees := (e.rows.drop 1).foldl (fun n x => n + x.detail.paid) 0
  let removals := e.rows.foldl (fun n x => n + x.detail.voluntary) 0
  let firstVoluntary := (e.rows.head?.map fun x => x.detail.voluntary).getD 0
  object [("id",value id),("parent",parentDocument parent),("scope",value "conditional-coins"),
    ("inventory",array fun emit => do for (_,c) in q.inventory do emit (coinDocument c)),("rows",rows),
    ("grossFees",json (signed fees)),("voluntary",json (signed removals)),
    ("coinbaseVoluntary",json (signed firstVoluntary)),("mandatory",json (signed r.base.feeContribution)),
    ("miner",json (signed r.base.minerFees)),("scheduled",json (signed r.scheduled)),
    ("additional",json (signed r.base.additionalSubsidy)),("subsidy",json (signed r.subsidy)),
    ("deposits",json (signed e.funding.total)),("afterPayout",json (signed (b.reserve-r.base.additionalSubsidy))),
    ("afterFees",json (signed r.base.childReserve)),("childReserve",json (signed r.child)),
    ("physicalDelta",json (signed (e.after.physical.total-b.balances.physical.total))),
    ("issuedDelta",json (signed (e.after.issued-b.balances.issued))),
    ("reserveDelta",json (signed (r.child-b.reserve))),
    ("balances",value ((values e.after.physical ++ [e.after.deferred,e.after.fdldf]).map signed))]

/-- Same gate as the pure probe, with no logical copy of the input inventory
or any spent-script hex string on the live acceptance path. -/
def reportDocument (id : String) (parent : Parent) (q : Proposal) : Except String Document :=
  (checked q).map fun _ => renderDocument id parent q

theorem reportDocument_isOk (id : String) (parent : Parent) (q : Proposal) :
    (reportDocument id parent q).isOk = (report id parent q).isOk := by
  unfold reportDocument report
  cases checked q <;> rfl

end Zcash.Runtime.TypedCoinReport
