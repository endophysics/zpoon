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

namespace Zcash.Runtime.TypedCoinProbe
open Lean Zcash.Types Zcash.Network.Historical Zcash.Encoding.Fields
open Zcash.Experimental.NU8.Coins Zcash.Accounting.PoolEffects Zcash.Transaction.V7
open Zcash.Runtime.WireV7.Transport

private def exactFields (j : Json) (keys : List String) : Except String Unit := do
  let obj ← j.getObj?
  unless obj.size == keys.length && keys.all (fun k => obj.contains k) do throw "transport"

private def decimal (j : Json) : Except String Nat := do
  let s ← j.getStr?
  unless s.length ≤ 20 do throw "transport"
  let some i := s.toNat? | throw "transport"
  unless s == toString i && i < 2^64 do throw "transport"
  return i

private def u32 (j : Json) : Except String Nat := do
  let i ← decimal j
  unless i < 2^32 do throw "transport"
  return i

private def amount (j : Json) : Except String Int := do
  let s ← j.getStr?
  unless s.length ≤ 20 do throw "transport"
  let some i := s.toInt? | throw "transport"
  unless s == toString i && -(2^63) ≤ i && i < 2^63 do throw "transport"
  return i

private def identifier (j : Json) : Except String ByteArray := do
  let b ← decodeHex j
  unless b.size == 32 do throw "transport"
  return b

private def hash (j : Json) : Except String Hash32 := do
  let some h := Hash32.ofWireBytes (← identifier j) | throw "transport"
  return h

private def point (j : Json) : Except String OutPoint := do
  exactFields j ["hash","index"]
  return ⟨← hash (← j.getObjVal? "hash"), (← u32 (← j.getObjVal? "index")).toUInt32⟩

private def coin (j : Json) : Except String Coin := do
  let kind ← j.getObjValAs? String "kind"
  let common := ["hash","index","kind","value","created","coinbase","version","creator"]
  let payload ← match kind with
    | "legacy" => do
      exactFields j (common ++ ["script"])
      pure (Payload.legacy ⟨← amount (← j.getObjVal? "value"), ← decodeHex (← j.getObjVal? "script")⟩)
    | "pq" => do
      exactFields j (common ++ ["format","scheme","commitment"])
      let format ← decimal (← j.getObjVal? "format")
      let scheme ← decimal (← j.getObjVal? "scheme")
      unless format < 256 && scheme < 256 do throw "transport"
      pure (Payload.pq ⟨← amount (← j.getObjVal? "value"), format.toUInt8, scheme.toUInt8,
        ← hash (← j.getObjVal? "commitment")⟩)
    | _ => throw "transport"
  let creator ← j.getObjVal? "creator"
  let creator ← if creator == .null then pure none else some <$> decimal creator
  return ⟨⟨← hash (← j.getObjVal? "hash"), (← u32 (← j.getObjVal? "index")).toUInt32⟩,
    payload, ← decimal (← j.getObjVal? "created"), ← j.getObjValAs? Bool "coinbase",
    ← amount (← j.getObjVal? "version"), creator⟩

private def entry (j : Json) : Except String (OutPoint × Coin) := do
  exactFields j ["key","coin"]
  return (← point (← j.getObjVal? "key"), ← coin (← j.getObjVal? "coin"))

private def cursor (j : Json) : Except String Cursor := do
  exactFields j ["bytes","start","limit"]
  return ⟨← decodeHex (← j.getObjVal? "bytes"), ← decimal (← j.getObjVal? "start"),
    ← decimal (← j.getObjVal? "limit")⟩

private def selection (j : Json) : Except String Zcash.Transaction.Digest.V7.Selection := do
  if j == .null then return .all
  let obj ← j.getObj?
  let hasSignature := obj.contains "signature"
  exactFields j (if hasSignature then ["type","variant","kind","index","signature"]
    else ["type","variant","kind","index"])
  let site ← Zcash.Runtime.WireV7.DigestObservation.siteId j
  if hasSignature then return .demand site (← decodeHex (← j.getObjVal? "signature"))
  return .one site

private def occurrence (j : Json) : Except String Occurrence := do
  exactFields j ["ordinal","source","selection"]
  return ⟨← decimal (← j.getObjVal? "ordinal"), ← cursor (← j.getObjVal? "source"),
    ← selection (← j.getObjVal? "selection")⟩

private def cut (j : Json) : Except String Zcash.Experimental.NU8.Fees.Cut := do
  exactFields j ["profile","revision","activation","maxSubsidy","parentId","parent","height"]
  let a ← j.getObjVal? "activation"
  let activation ← if a == .null then pure none else some <$> decimal a
  return ⟨← j.getObjValAs? String "profile", ← j.getObjValAs? String "revision", activation,
    ← amount (← j.getObjVal? "maxSubsidy"), ← identifier (← j.getObjVal? "parentId"),
    ← decimal (← j.getObjVal? "parent"), ← decimal (← j.getObjVal? "height")⟩

private def funding (j : Json) : Except String Zcash.Experimental.NU8.Fees.Scope := do
  if j == .null then return .unresolved
  exactFields j ["cut","subsidy","deposits","mechanisms"]
  if (← j.getObjValAs? String "mechanisms") != "fees-and-fields-only" then return .unresolved
  let ds ← (← (← j.getObjVal? "deposits").getArr?).toList.mapM fun pair => do
    let #[k,v] ← pair.getArr? | throw "transport"
    return (← decimal k, ← amount v)
  return .feesAndFields ⟨← cut (← j.getObjVal? "cut"), ← amount (← j.getObjVal? "subsidy"), ds⟩

private def balances (j : Json) : Except String Zcash.Experimental.NU8.Fees.Balances := do
  let [t,s,a,o,i,d,f] ← (← j.getArr?).toList.mapM amount | throw "transport"
  return ⟨⟨t,s,a,o,i⟩,d,f⟩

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

private def renderCut (k : Zcash.Experimental.NU8.Fees.Cut) : Json := Json.mkObj [
  ("profile",toJson k.profile),("revision",toJson k.revision),("activation",optional dec k.activation),
  ("maxSubsidy",signed k.maxSubsidy),("parentId",toJson (encodeHex k.parentId)),
  ("parent",dec k.parent),("height",dec k.height)]

private def renderParent (p : Parent) : Json := Json.mkObj [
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

private def report (id : String) (parent : Parent) (q : Proposal) : Except String Json := do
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
      ("spent",toJson (resolved.spent.map renderCoin)),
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

private def parse (base : Consensus) (j : Json) : Except String Json := do
  exactFields j ["id","context","reserve","balances","funding","entries","transactions","epoch","job","budget"]
  let id ← j.getObjValAs? String "id"
  let k ← cut (← j.getObjVal? "context")
  let p : Profile := ⟨"fees-research-overlay", FeesProfile.baseSha256,
    {base with activations := {base.activations with nu8 := k.activation},
               subsidy := {base.subsidy with maxSubsidy := k.maxSubsidy}},false⟩
  let b ← balances (← j.getObjVal? "balances")
  let r ← amount (← j.getObjVal? "reserve")
  let f ← funding (← j.getObjVal? "funding")
  let entries ← (← j.getObjVal? "entries").getArr?
  let transactions ← (← j.getObjVal? "transactions").getArr?
  let epoch ← decimal (← j.getObjVal? "epoch")
  let job ← decimal (← j.getObjVal? "job")
  let budget ← decimal (← j.getObjVal? "budget")
  let es ← entries.toList.mapM entry
  let xs ← transactions.toList.mapM occurrence
  let parent : Parent := ⟨⟨k,b,r⟩,es⟩
  if entries.size > 4096 || transactions.size > 256 || budget > 2000000 ||
      (xs.map fun x => x.source.limit - x.source.position).sum > 256 * 1024 then
    return Json.mkObj [("id",toJson id),("parent",renderParent parent),("error",.str "limit")]
  let (retained, result) := submit p ⟨parent,⟨epoch,job,budget⟩,f,xs⟩
  match result with
  | .error e => return Json.mkObj [("id",toJson id),("parent",renderParent retained),("error",toJson e)]
  | .ok q =>
    let out ← report id retained q
    if out.compress.utf8ByteSize > 16 * 1024 * 1024 then
      return Json.mkObj [("id",toJson id),("parent",renderParent retained),("error",.str "limit")]
    return out

def evaluate (base : Consensus) (j : Json) : Except String Json :=
  .ok ((parse base j).toOption.getD (Json.mkObj [("error",.str "transport")]))

def run : IO Unit := do
  let raw ← FeesProfile.load
  let decoded := Lean.Json.parse raw >>= (·.getObjVal? "consensus") >>=
    Zcash.Runtime.Historical.Protocol.decodeConsensus
  let .ok base := decoded | throw (IO.userError "invalid configured-regtest-nu7 base")
  runBatch (evaluate base)

end Zcash.Runtime.TypedCoinProbe

def main : IO Unit := Zcash.Runtime.TypedCoinProbe.run
