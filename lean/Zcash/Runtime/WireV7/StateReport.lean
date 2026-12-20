module

public import Zcash.Experimental.NU8.ShieldedState.Exec
public import Zcash.Runtime.WireV7.BlockReport
public import Zcash.Runtime.WireV7.AuthorizationWire

public section
namespace Zcash.Runtime.WireV7.StateReport
open Lean Zcash.Types Zcash.Primitives Zcash.Experimental.NU8
open Zcash.Experimental.NU8.ShieldedState Zcash.Validation.Historical
open Zcash.Runtime.WireV7.Transport

private def word (v : Hash32) := Json.str (encodeHex v.toWireBytes)

private def readWord (j : Json) : Except String Hash32 := do
  let some w := Hash32.ofWireBytes (← decodeHex j) | throw "expected 32-byte word"
  return w

private def amount (j : Json) (name : String) : Except String Int := do
  let value ← j.getObjValAs? String name
  let some n := value.toInt? | throw "expected integer"
  unless toString n == value && -(2^63 : Int) ≤ n && n < 2^63 do throw "amount range"
  return n

private def readMap (j : Json) : Except String HashSet := do
  let mut result : HashSet := ∅
  for row in ← j.getArr? do
    let #[k,v] ← row.getArr? | throw "expected pair"
    let key ← readWord k
    if result.contains key then throw "duplicate key"
    result := result.insert key (← readWord v)
  return result

private def entries (m : HashSet) := toJson (m.toList.map fun (k,v) => [word k,word v])

private def readPool (j : Json) : Except String NotePoolState := do
  let current : TreeState := ⟨← readWord (← j.getObjVal? "root"), ← decodeHex (← j.getObjVal? "frontier"),
    ← j.getObjValAs? Nat "count"⟩
  return ⟨← j.getObjValAs? Bool "active",current,← readMap (← j.getObjVal? "anchors"),
    ← readMap (← j.getObjVal? "nullifiers"),← amount j "balance"⟩

private def pool (p : NotePoolState) := Json.mkObj [
  ("active",toJson p.active),("balance",signed p.valueBalance),("root",word p.current.root),
  ("count",toJson p.current.leafCount),("frontier",.str (encodeHex p.current.frontier)),
  ("anchors",entries p.anchors),("nullifiers",entries p.nullifiers)]

private def pools (p : Triple NotePoolState) := Json.mkObj [
  ("sapling",pool p.sapling),("orchard",pool p.orchard),("ironwood",pool p.ironwood)]

def retained (s : State) := Json.mkObj [
  ("height",toJson s.height),("tip",word s.tip),("history",optional (word ·.root) s.history),
  ("transparent",signed s.transparentValueBalance),("sprout",signed s.sprout.valueBalance),
  ("deferred",signed s.deferredValueBalance),("reserve",signed s.nsmValueBalance),
  ("pools",pools ⟨s.sapling,s.orchard,s.ironwood⟩)]

/-- The probe imports only a local research cut. The resolver is the single
source of legacy UTXOs and extension coins. Neither MMR peaks nor authenticated
ancestry can be reconstructed from these inputs; unrelated fields are inert. -/
private def readState (j : Json) (profile : Zcash.Network.Historical.Profile) (p : Coins.Parent) :
    Except String State := do
  let ps ← j.getObjVal? "pools"
  let s : State := {
    profile, height := ← j.getObjValAs? Nat "height", tip := ← readWord (← j.getObjVal? "tip"),
    chainWork := 0, headers := #[], utxos := legacyUtxos p,
    sprout := ⟨⟨0,ByteArray.empty,0⟩,∅,∅,← amount j "sprout"⟩,
    sapling := ← readPool (← ps.getObjVal? "sapling"), orchard := ← readPool (← ps.getObjVal? "orchard"),
    ironwood := ← readPool (← ps.getObjVal? "ironwood"),
    history := some ⟨0,0,0,← readWord (← j.getObjVal? "history"),#[]⟩,
    transparentValueBalance := ← amount j "transparent", deferredValueBalance := ← amount j "deferred",
    nsmValueBalance := ← amount j "reserve", «prefix» := ∅ }
  unless retained s == j do throw "noncanonical retained state"
  return s

private def shaChannel (j : Json) : Except String Block.Staged.ShaExchange := do
  let mut table : List (ByteArray × ByteArray) := []
  for row in ← j.getArr? do
    let input ← decodeHex (← row.getObjVal? "input")
    let digest ← decodeHex (← row.getObjVal? "digest")
    unless (← row.getObj?).size == 2 && digest.size == 32 && !table.any (·.1 == input) do
      throw "ambiguous or malformed SHA witness"
    table := (input,digest) :: table
  return fun requests => requests.filterMap fun r =>
    (table.find? (·.1 == r.input)).map fun d => ⟨r,d.2⟩

def decode (base : Zcash.Network.Historical.Consensus) (j : Json) :
    Except String (String × State × Request × Block.Staged.ShaExchange × Bool) := do
  let (id,profile,req) ← BlockReport.decodeResolver base (← j.getObjVal? "resolver")
  let ctx ← BlockReport.decodeContext base (← j.getObjVal? "context")
  let source ← decodeHex (← j.getObjVal? "sourceHex")
  let start ← j.getObjValAs? Nat "start"
  let limit ← j.getObjValAs? Nat "limit"
  let q : Block.Input := ⟨⟨source,start,limit⟩,← j.getObjValAs? Nat "job",
    ← j.getObjValAs? Nat "countBudget",← j.getObjValAs? Nat "budget"⟩
  unless (← j.getObj?).size == 12 && (← j.getObjValAs? String "id") == id &&
      req.parameters.job == q.job && req.parameters.epoch == ctx.epoch && req.parameters.budget == q.budget do
    throw "foreign resolver context"
  unless start ≤ limit && limit ≤ source.size && limit - start ≤ 256 * 1024 && !TypedCoinInput.overLimit req do
    throw "request exceeds component budget"
  let state ← readState (← j.getObjVal? "retained") profile req.parent
  return (id,state,⟨q,ctx,req.parent,req.funding⟩,← shaChannel (← j.getObjVal? "shaRows"),
    ← j.getObjValAs? Bool "authorize")

private def field (f : Field) := [toJson f.index,toJson f.span.start,toJson f.span.stop,word f.value]

private def bundle (position : Nat) (b : Bundle) := Json.mkObj [
  ("balance",signed b.balance),
  ("anchor",optional (fun (h,a) => toJson [word h,toJson a.start,toJson a.stop]) b.anchor),
  ("nullifiers",toJson (b.nullifiers.map field)),
  ("commitments",toJson (b.commitments.mapIdx fun i f => field f ++ [toJson (position+i)]))]

private def eventRows (s : State) (rows : List Events) : Array Json := Id.run do
  let mut result := #[]
  let mut a := s.sapling.current.leafCount
  let mut b := s.orchard.current.leafCount
  let mut c := s.ironwood.current.leafCount
  for r in rows do
    result := result.push (Json.mkObj [("ordinal",toJson r.ordinal),("version",toJson r.version),
      ("coinbase",toJson r.coinbase),("span",toJson [r.source.position,r.source.limit]),
      ("sapling",optional (bundle a) r.sapling),("orchard",optional (bundle b) r.orchard),
      ("ironwood",optional (bundle c) r.ironwood)])
    a := a + r.sapling.elim 0 (·.commitments.length)
    b := b + r.orchard.elim 0 (·.commitments.length)
    c := c + r.ironwood.elim 0 (·.commitments.length)
  return result

private def name : Pool → String
  | .sapling => "sapling" | .orchard => "orchard" | .ironwood => "ironwood"

private def modern : NoteTreeOccurrences.Pool → String
  | .orchard => "orchard" | .ironwood => "ironwood"

private def failure : ShieldedState.Error → String
  | .parent => "parent" | .header _ => "header" | .manifest (.unsupported _) => "unsupported"
  | .block (.sha _) | .block (.oldProvider ..) | .block (.v7Provider ..) => "provider"
  | .block _ => "block" | .manifest _ => "manifest" | .economic e => "economic:" ++ e
  | .orchard => "orchard" | .oldAuthorization => "oldAuthorization"
  | .inventory (.anchor p) => "anchor:" ++ name p
  | .inventory (.duplicate p) => "duplicate:" ++ name p
  | .trees (.sapling (.parentEncoding _)) => "parentEncoding:sapling"
  | .trees (.sapling .parentCount) => "parentCount:sapling"
  | .trees (.sapling .parentRoot) => "parentRoot:sapling"
  | .trees (.sapling (.commitmentEncoding ..)) => "commitment:sapling"
  | .trees (.sapling .capacity) => "capacity:sapling"
  | .trees (.modern (.parentEncoding p _)) => "parentEncoding:" ++ modern p
  | .trees (.modern (.parentCount p)) => "parentCount:" ++ modern p
  | .trees (.modern (.parentRoot p)) => "parentRoot:" ++ modern p
  | .trees (.modern (.commitmentEncoding p ..)) => "commitment:" ++ modern p
  | .trees (.modern (.capacity p)) => "capacity:" ++ modern p
  | .trees (.sapling .resourceLimit) | .trees (.modern .resourceLimit) => "limit"
  | .trees _ | .provider _ | .authorization .association => "provider"
  | .verifier reason => reason | .schedule e => "schedule:" ++ e
  | .authorization .invalid => "invalid"

def report (id : String) (s : State) (result : Except ShieldedState.Error Result)
    (native : List Json) (saplingTrace actionTrace : Array Json) : Json :=
  let common := [("id",Json.str id),("retained",retained s),("native",toJson native),
    ("saplingTrace",Json.arr saplingTrace),("actionTrace",Json.arr actionTrace)]
  let success := fun (c : Candidate) (scope : String) => Json.mkObj (common ++ [
    ("scope",.str scope),("events",.arr (eventRows s c.prepared.rows)),("pools",pools c.pools),
    ("obligations",toJson ((outstanding c.prepared.rows).map fun (i,v) => [i,v]))])
  match result with
  | .error e => Json.mkObj (("error",.str (failure e)) :: common)
  | .ok (.contextual c) => success c "contextual"
  | .ok (.authorized c _) => success c "v7-shielded"

end Zcash.Runtime.WireV7.StateReport
