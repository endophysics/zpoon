module

public import Zcash.Experimental.NU8.Coins.Exec
public import Zcash.Runtime.FeesProfile
public import Zcash.Runtime.WireV7.DigestObservation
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

def report (id : String) (parent : Parent) (q : Proposal) : Except String Json := do
  let e := q.economics
  let b := e.parent
  let r := e.change
  let mut after := b.balances.physical
  let mut rows := #[]
  for ((row, signature), resolved) in (e.rows.zip q.signatures).zip q.rows do
    let d := row.detail
    after := after.add row.flows.deltas
    let signing ← match signature with
      | none => pure .null
      | some x => Zcash.Runtime.WireV7.DigestObservation.success id "concrete" x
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

end Zcash.Runtime.TypedCoinReport
