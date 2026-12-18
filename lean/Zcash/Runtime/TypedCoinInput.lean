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

namespace Zcash.Runtime.TypedCoinInput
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

def decodeRequest (base : Consensus) (j : Json) : Except String (String × Profile × Request) := do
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
  return (id, p, ⟨parent,⟨epoch,job,budget⟩,f,xs⟩)

def overLimit (q : Request) : Bool :=
  q.parent.entries.length > 4096 || q.transactions.length > 256 || q.parameters.budget > 2000000 ||
    (q.transactions.map fun x => x.source.limit - x.source.position).sum > 256 * 1024

end Zcash.Runtime.TypedCoinInput
