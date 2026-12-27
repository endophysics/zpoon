module

import Zcash.Primitives.Jubjub.GroupHash.Generators
import Zcash.Primitives.RedJubjub.Protocol
import Zcash.Runtime.LegacyIdentity.Sha256
import Zcash.Validation.Historical.RedJubjub.Route
import all Zcash.Runtime.Historical.Protocol
meta import Zcash.Primitives.Jubjub.GroupHash.Generators
meta import Zcash.Primitives.RedJubjub.Protocol
meta import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Validation.Historical.RedJubjub.Route
meta import all Zcash.Runtime.Historical.Protocol

namespace SaplingGroupHashObserve

open Lean Zcash.Types Zcash.Pools.Sapling.Statement Zcash.Primitives
open Zcash.Primitives.Jubjub.GroupHash
open Zcash.Pools.Sapling.Statement.Jubjub (group clear)
open Zcash.Encoding.Fields (appendLE)
open Zcash.Runtime.LegacyIdentity (decodeHex encodeHex)

private def hex (b : ByteArray) : Json := toJson (encodeHex b)
private def word (n : Nat) : Json := hex (appendLE ByteArray.empty 32 n)
private def point (p : Point) : Json := Json.mkObj [
  ("u", word p.u.val), ("v", word p.v.val), ("encoding", hex p.representation.toWireBytes)]
private def optional (p : Option Point) : Json := p.elim .null point
private def bytes (q : Json) (name : String) : Except String ByteArray :=
  q.getObjVal? name >>= decodeHex

private def fixed (name : String) : Except String Point := do
  match name with
  | "value" => pure group.valueBase
  | "randomness" => pure group.randomnessBase
  | "spend" => pure group.spendBase
  | "proving" => pure group.provingBase
  | "position" => pure positionBase
  | "note" => pure noteRandomnessBase
  | _ =>
    let ["segment", index] := name.splitOn "-" | throw "unknown fixed generator"
    let some n := index.toNat? | throw "not a segment number"
    if h : n-1 < 6 ∧ n > 0 then pure (segmentBase ⟨n-1,h.1⟩) else throw "not a table index"

private def stages (digest : Blake2s256.Digest) : List (String × Json) :=
  let decoded := Jubjub.decode digest.val
  [("decoded", optional (decoded.map Subtype.val)),
   ("cleared", optional (decoded.map fun p => (clear p).val))]

private def attempt (d : Domain) (tag : ByteArray) : Json :=
  let input := frame beacon tag
  let digest := Blake2s256.hash d input
  Json.mkObj ([("tag", hex tag), ("input", hex input), ("digest", hex digest.val),
    ("result", optional (groupHash d tag))] ++ stages digest)

private def commitment (value : Json) : Except String Point := do
  let raw ← decodeHex value
  let some p := Jubjub.decode raw | throw "invalid original commitment"
  return p.val

open Zcash.Validation.Historical.SaplingAuthorization (Occurrence) in
private def checkSource (q : Json) : Except String Unit := do
  let raw ← bytes q "transaction"
  let tx ← (Zcash.Transaction.V6.decodeExact ⟨raw, 0, raw.size⟩).mapError reprStr
  let some (balance, span) := tx.sapling.balance | throw "missing signed balance"
  let some binding := tx.sapling.bindingSig | throw "missing original Binding span"
  let r ← (Zcash.Runtime.Historical.Protocol.receipt (← q.getObjVal? "receipt")).mapError (fun _ => "invalid retained receipt")
  let source : Occurrence := ⟨r.job, .v6 tx, balance, span, binding⟩
  let .ok checked := Zcash.Validation.Historical.RedJubjub.checkBundle source r
    | throw "original bundle did not pass the maintained checker"
  let [i] := checked.val.plan.spends | throw "unexpected Spend inventory"
  let [sig] := tx.sapling.spendAuthSigs | throw "unexpected Spend signature inventory"
  unless checked.val.plan.message.val == (← bytes q "message") &&
    i.rk.representation.toWireBytes == (← bytes q "rk") &&
    sig.extract raw == (← bytes q "spendSig") && binding.extract raw == (← bytes q "bindingSig") &&
    toJson balance == (← q.getObjVal? "balance") &&
    (checked.val.plan.spends.map (fun x => hex x.cv.representation.toWireBytes)).toArray ==
      (← (← q.getObjVal? "spends").getArr?) &&
    (checked.val.plan.outputs.map (fun x => hex x.cv.representation.toWireBytes)).toArray ==
      (← (← q.getObjVal? "outputs").getArr?) do
    throw "derived-base input differs from locally checked source rows"

open Zcash.Primitives.RedJubjub (verifyPoint) in
private def binding (q : Json) : Except String Json := do
  checkSource q
  let spendCVs ← (← (← q.getObjVal? "spends").getArr?).toList.mapM commitment
  let outputCVs ← (← (← q.getObjVal? "outputs").getArr?).toList.mapM commitment
  let balance ← q.getObjValAs? Int "balance"
  let msg ← bytes q "message"
  let some rk := Jubjub.decode (← bytes q "rk") | throw "invalid original key"
  let spendSig ← bytes q "spendSig"
  let bindingSig ← bytes q "bindingSig"
  let some valueBase := findGroupHash cvDomain "v".toUTF8 | throw "value derivation refused"
  let some bindingBase := findGroupHash cvDomain "r".toUTF8 | throw "Binding derivation refused"
  let some spendBase := findGroupHash spendDomain ByteArray.empty | throw "SpendAuth derivation refused"
  let deriveKey := fun base os b => group.add
    (group.add (group.sum spendCVs) (group.neg (group.sum os))) (group.neg (group.scale b base))
  let key := deriveKey valueBase outputCVs balance
  let omitted := deriveKey valueBase outputCVs.dropLast balance
  let sign := deriveKey valueBase outputCVs (-balance)
  let wrongValue := deriveKey bindingBase outputCVs balance
  unless key = group.bindingKey spendCVs outputCVs balance do throw "protocol fold differs from literal-profile fold"
  let enc := fun (p : Point) => hex p.representation.toWireBytes
  return Json.mkObj [("original", q), ("sourceAssociated", toJson true),
    ("key", enc key), ("omittedKey", enc omitted), ("signKey", enc sign),
    ("spend", toJson (verifyPoint spendBase rk.val msg spendSig)),
    ("binding", toJson (verifyPoint bindingBase key msg bindingSig)),
    ("wrongSpendRole", toJson (verifyPoint bindingBase rk.val msg spendSig)),
    ("wrongBindingRole", toJson (verifyPoint spendBase key msg bindingSig)),
    ("omittedOutput", toJson (verifyPoint bindingBase omitted msg bindingSig)),
    ("wrongSign", toJson (verifyPoint bindingBase sign msg bindingSig)),
    ("wrongValueKey", enc wrongValue),
    ("wrongValueBase", toJson (verifyPoint bindingBase wrongValue msg bindingSig))]

private def observe (q : Json) : Except String Json := do
  let op ← q.getObjValAs? String "op"
  match op with
  | "binding" => binding q
  | "digest" =>
    let raw ← bytes q "digest"
    if h : raw.size = 32 then
      let digest : Blake2s256.Digest := ⟨raw,h⟩
      return Json.mkObj ([("original", q), ("result", optional (fromDigest digest))] ++ stages digest)
    else throw "component requires a 32-byte digest"
  | "search-model" =>
    let hits ← q.getObjValAs? (List Nat) "hits"
    let result := first fun i => if hits.contains i.val then some i.val else none
    return Json.mkObj [("original",q),("counter",toJson (result.map fun r => r.1.val))]
  | "hash" | "find" =>
    let rawDomain ← bytes q "domain"
    let msg ← bytes q "message"
    let some d := Blake2s256.parsePersonalization rawDomain
      | return Json.mkObj [("original",q),("admission",toJson "lean-width")]
    let evaluated := if op == "find" then findGroupHashAudited d msg else none
    let counter := evaluated.map fun p => p.1.val
    let result := if op == "find" then evaluated.map Prod.snd else groupHash d msg
    let attempts := if op == "hash" then #[attempt d msg] else
      (List.finRange 256 |>.take ((counter.getD 255)+1)).toArray.map fun i => attempt d (appendCounter msg i)
    let literal ← match q.getObjValAs? String "fixed" with
      | .ok name => some <$> fixed name
      | .error _ => pure none
    if op == "find" then
      unless findGroupHash d msg = result do throw "ordinary and audited results differ"
    if let .ok index := q.getObjValAs? Nat "segment" then
      if h : 0 < index ∧ index ≤ 2^32 then
        let i : SegmentIndex := ⟨index,h⟩
        unless segmentMessage (segmentOffset i) == msg && decide (segmentHash d i = result) do
          throw "one-based segment operation differs"
      else throw "invalid segment index"
    return Json.mkObj [("original",q),("beacon",hex beacon.val),("result",optional result),
      ("attempts",.arr attempts),("counter",toJson counter),("fixed",optional literal)]
  | _ => throw "unknown operation"

def run : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println (← IO.ofExcept (Json.parse line >>= observe)).compress

end SaplingGroupHashObserve

public def main : IO Unit := SaplingGroupHashObserve.run
