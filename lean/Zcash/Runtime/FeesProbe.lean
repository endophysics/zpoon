module

import Zcash.Experimental.NU8.Fees.BatchExec
import Zcash.Runtime.FeesProfile
import Zcash.Runtime.WireV7.Transport
import Zcash.Runtime.Historical.Protocol
meta import Zcash.Experimental.NU8.Fees.BatchExec
meta import Zcash.Runtime.FeesProfile
meta import Zcash.Runtime.WireV7.Transport
meta import Zcash.Runtime.Historical.Protocol

namespace Zcash.Runtime.FeesProbe
open Lean Zcash.Network.Historical Zcash.Encoding.Fields Zcash.Experimental.NU8.Fees
open Zcash.Accounting.PoolEffects Zcash.Transaction.V7 Zcash.Runtime.WireV7.Transport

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

private def cursor (j : Json) : Except String Cursor := do
  exactFields j ["bytes","start","limit"]
  return ⟨← decodeHex (← j.getObjVal? "bytes"), ← decimal (← j.getObjVal? "start"),
    ← decimal (← j.getObjVal? "limit")⟩

private def previous (j : Json) : Except String Previous := do
  exactFields j ["txid","index","value","script","created"]
  return ⟨← identifier (← j.getObjVal? "txid"), ← u32 (← j.getObjVal? "index"),
    ← amount (← j.getObjVal? "value"), ← decodeHex (← j.getObjVal? "script"),
    ← u32 (← j.getObjVal? "created")⟩

private def prior (j : Json) : Except String (List Previous) := do
  (← (← j.getObjVal? "previous").getArr?).toList.mapM previous

private def occurrence (j : Json) : Except String Input := do
  exactFields j ["ordinal","source","previous"]
  return ⟨← decimal (← j.getObjVal? "ordinal"), ← cursor (← j.getObjVal? "source"), ← prior j⟩

private def cut (j : Json) : Except String Cut := do
  exactFields j ["profile","revision","activation","maxSubsidy","parentId","parent","height"]
  let a ← j.getObjVal? "activation"
  let activation ← if a == .null then pure none else some <$> decimal a
  return ⟨← j.getObjValAs? String "profile", ← j.getObjValAs? String "revision", activation,
    ← amount (← j.getObjVal? "maxSubsidy"), ← identifier (← j.getObjVal? "parentId"),
    ← decimal (← j.getObjVal? "parent"), ← decimal (← j.getObjVal? "height")⟩

private def funding (j : Json) : Except String Scope := do
  if j == .null then return .unresolved
  exactFields j ["cut","subsidy","deposits","mechanisms"]
  if (← j.getObjValAs? String "mechanisms") != "fees-and-fields-only" then return .unresolved
  let ds ← (← (← j.getObjVal? "deposits").getArr?).toList.mapM fun pair => do
    let #[k,v] ← pair.getArr? | throw "transport"
    return (← decimal k, ← amount v)
  return .feesAndFields ⟨← cut (← j.getObjVal? "cut"), ← amount (← j.getObjVal? "subsidy"), ds⟩

private def balances (j : Json) : Except String Balances := do
  let [t,s,a,o,i,d,f] ← (← j.getArr?).toList.mapM amount | throw "transport"
  return ⟨⟨t,s,a,o,i⟩,d,f⟩

private def values {α} (b : Coordinates α) : List α :=
  [b.transparent,b.sprout,b.sapling,b.orchard,b.ironwood]

private def deltaMap (v : Envelope.View) : Json := toJson (v.deltas.map fun l =>
  [dec l.item.key.typeId,dec l.item.key.variant,signed l.item.body,dec l.start,dec l.valueSpan.stop])

private def economics : Detail → Json
  | .modern v _ (some b) =>
    Json.mkObj [("height",dec b.height),("subsidy",signed b.subsidy),
      ("deposits",toJson (b.deposits.map fun (k,n) => [dec k,signed n])),
      ("span",optional (fun x => span x.2.item.body) (v.join 1).effect)]
  | _ => .null

private def fields (d : Detail) : List (String × Json) :=
  [("version",dec (match d with | .old l => l.version | .modern .. => 7)),
   ("coinbase",toJson d.coinbase), ("fee",signed d.paid),
   ("grossIn",signed (gross Flow.release d)), ("grossOut",signed (gross Flow.deposit d)),
   ("flows",toJson ((values d.flows).map fun f => [signed f.release,signed f.deposit]))]

private def report (j : Json) (q : Proposal) : Json := Id.run do
  let b := q.parent
  let t := q.trace
  let r := q.change
  let mut after := b.balances.physical
  let mut rows := #[]
  for x in t.rows do
    let d := x.detail
    after := after.add d.physical
    rows := rows.push (Json.mkObj (fields d ++ [("ordinal",dec x.input.ordinal),
      ("voluntary",signed d.voluntary), ("economics",economics d),
      ("deltas",match d with | .old _ => .null | .modern v .. => deltaMap v),
      ("after",toJson ((values after).map signed))]))
  return Json.mkObj [
    ("scope",.str "conditional-accounting"),("request",j),
    ("obligations",toJson ["parent-and-resolutions","funding-and-other-mechanisms",
      "authorization-and-digests","block-framing-and-acceptance"]),
    ("rows",.arr rows),("grossFees",signed t.fees),("voluntary",signed t.removals),
    ("coinbaseVoluntary",signed t.first.detail.voluntary),("mandatory",signed r.base.feeContribution),
    ("miner",signed r.base.minerFees),("scheduled",signed r.scheduled),
    ("additional",signed r.base.additionalSubsidy),("subsidy",signed r.subsidy),
    ("deposits",signed q.funding.total),("afterPayout",signed (b.reserve-r.base.additionalSubsidy)),
    ("afterFees",signed r.base.childReserve),("childReserve",signed r.child),
    ("physicalDelta",signed (q.after.physical.total-b.balances.physical.total)),
    ("issuedDelta",signed (q.after.issued-b.balances.issued)),("reserveDelta",signed (r.child-b.reserve)),
    ("balances",toJson ((values q.after.physical ++ [q.after.deferred,q.after.fdldf]).map signed))]

private def respond (result : Except String α) (render : α → Json) : Json :=
  match result with
  | .error e => Json.mkObj [("error",.str e)]
  | .ok value => render value

private def parse (base : Consensus) (j : Json) : Except String Json := do
  match ← j.getObjValAs? String "mode" with
  | "declared" =>
    exactFields j ["mode","source"]
    let c ← cursor (← j.getObjVal? "source")
    return respond (declare7 base.subsidy.maxMoney c) fun v => Json.mkObj [
      ("scope",.str "declared-only"),("request",j),("coinbase",toJson (isCB7 v)),
      ("fee",signed (if isCB7 v then delta v 5 else -delta v 5)),
      ("voluntary",signed (-delta v 6)),("deltas",deltaMap v)]
  | "legacy" =>
    exactFields j ["mode","height","source","previous"]
    let h ← u32 (← j.getObjVal? "height")
    let c ← cursor (← j.getObjVal? "source")
    let prev ← prior j
    return respond (legacy base h c prev) fun l =>
      Json.mkObj ([("scope",.str "legacy-observation"),("request",j)] ++ fields (.old l))
  | "bound" =>
    exactFields j ["mode","context","reserve","balances","funding","transactions"]
    let k ← cut (← j.getObjVal? "context")
    let p : Profile := ⟨"fees-research-overlay", FeesProfile.baseSha256,
      {base with activations := {base.activations with nu8 := k.activation},
                 subsidy := {base.subsidy with maxSubsidy := k.maxSubsidy}},false⟩
    let b ← balances (← j.getObjVal? "balances")
    let r ← amount (← j.getObjVal? "reserve")
    let f ← funding (← j.getObjVal? "funding")
    let xs ← (← (← j.getObjVal? "transactions").getArr?).toList.mapM occurrence
    return respond (submit p ⟨k,b,r⟩ f xs).2 (report j)
  | _ => throw "transport"

def evaluate (base : Consensus) (j : Json) : Except String Json :=
  .ok ((parse base j).toOption.getD (Json.mkObj [("error",.str "transport")]))

def run : IO Unit := do
  let raw ← FeesProfile.load
  let decoded := Lean.Json.parse raw >>= (·.getObjVal? "consensus") >>=
    Zcash.Runtime.Historical.Protocol.decodeConsensus
  let .ok base := decoded | throw (IO.userError "invalid configured-regtest-nu7 base")
  IO.eprintln s!"fees baseSha256={FeesProfile.baseSha256} boundOverrides=activation,maxSubsidy"
  runBatch (evaluate base)

end Zcash.Runtime.FeesProbe

public def main : IO Unit := Zcash.Runtime.FeesProbe.run
