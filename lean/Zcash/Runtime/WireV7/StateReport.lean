module

public import Zcash.Runtime.WireV7.StateFailure
public import Zcash.Runtime.WireV7.BlockReport
public import Zcash.Runtime.WireV7.AuthorizationWire

public section
namespace Zcash.Runtime.WireV7.StateReport
open Lean Zcash.Types Zcash.Primitives Zcash.Experimental.NU8
open Zcash.Experimental.NU8.ShieldedState Zcash.Validation.Historical
open Zcash.Runtime.WireV7.Transport
open FailureDetail (mk)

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

open Std.Internal.Parsec Std.Internal.Parsec.String in
/-- Read the outer request before JSON object insertion can overwrite an ID.
Escaped and literal spellings of a key have the same decoded identity. -/
private def outer : Parser Json := do
  ws
  if (← peek!) != '{' then return ← Json.Parser.anyCore
  discard (pchar '{')
  ws
  if (← peek!) == '}' then
    discard (pchar '}')
    ws
    return .obj ∅
  let field := do
    discard (pchar '"')
    let key ← Json.Parser.str
    ws
    discard (pchar ':')
    ws
    return (key, ← Json.Parser.anyCore)
  let first ← field
  let fields ← manyCore (pchar ',' *> ws *> field) #[first]
  discard (pchar '}')
  ws
  let mut result : Std.TreeMap.Raw String Json := ∅
  for (key,value) in fields do
    if result.contains key then fail "ambiguous request"
    result := result.insert key value
  return .obj result

open Std.Internal.Parsec Std.Internal.Parsec.String in
def parseLine (line : String) : Except String Json :=
  Parser.run (outer <* eof) line

private def envelope (j : Json) : Except String (String × Block.Input × Bool) := do
  unless (← j.getObj?).size == 12 do throw "unexpected fields"
  let source ← decodeHex (← j.getObjVal? "sourceHex")
  let start ← j.getObjValAs? Nat "start"
  let limit ← j.getObjValAs? Nat "limit"
  unless start ≤ limit && limit ≤ source.size do throw "invalid interval"
  let q : Block.Input := ⟨⟨source,start,limit⟩,← j.getObjValAs? Nat "job",
    ← j.getObjValAs? Nat "countBudget",← j.getObjValAs? Nat "budget"⟩
  return (← j.getObjValAs? String "id",q,← j.getObjValAs? Bool "authorize")

private def input (stage : String) (value : Except String α) : Except Failure α :=
  value.mapError fun _ => mk "request" "request" stage

def decode (base : Zcash.Network.Historical.Consensus) (j : Json) :
    Except Failure (String × State × Request × Block.Staged.ShaExchange × Bool) := do
  let (id,q,auth) ← input "envelope" (envelope j)
  let (other,profile,req) ← input "resolver" (j.getObjVal? "resolver" >>= BlockReport.decodeResolver base)
  let ctx ← input "context" (j.getObjVal? "context" >>= BlockReport.decodeContext base)
  unless id == other && req.parameters.job == q.job && req.parameters.epoch == ctx.epoch &&
      req.parameters.budget == q.budget do
    throw (mk "request" "request" "association")
  if q.cursor.remaining > 256 * 1024 || TypedCoinInput.overLimit req then
    throw (mk "limit" "resource" "envelope")
  let state ← (j.getObjVal? "retained" >>= fun value => readState value profile req.parent).mapError
    fun _ => mk "parent" "parent" "retained"
  let send ← input "shaRows" (j.getObjVal? "shaRows" >>= shaChannel)
  return (id,state,⟨q,ctx,req.parent,req.funding⟩,send,auth)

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

private def refused (failure : Failure) (fields : List (String × Json)) : Json :=
  Json.mkObj (("error",.str failure.code) :: ("detail",failure.json) :: fields)

/-- A decoder refusal has no imported State, job or partial observations.
Only the outer envelope identifies the request, never its resolver. -/
def undecoded (id : Option String) (failure : Failure) : Json :=
  refused failure [("id",toJson id), ("retained",.null), ("native",.arr #[]),
    ("saplingTrace",.arr #[]), ("actionTrace",.arr #[])]

def report (id : String) (s : State) (result : Except ShieldedState.Error Result)
    (native : List Json) (saplingTrace actionTrace : Array Json) : Json :=
  let common := [("id",Json.str id),("retained",retained s),("native",toJson native),
    ("saplingTrace",Json.arr saplingTrace),("actionTrace",Json.arr actionTrace)]
  let success := fun (c : Candidate) (scope : String) => Json.mkObj (common ++ [
    ("scope",.str scope),("events",.arr (eventRows s c.prepared.rows)),("pools",pools c.pools),
    ("obligations",toJson ((outstanding c.prepared.rows).map fun (i,v) => [i,v]))])
  match result with
  | .error e => refused (classify e) common
  | .ok (.contextual c) => success c "contextual"
  | .ok (.authorized c _) => success c "v7-shielded"

end Zcash.Runtime.WireV7.StateReport
