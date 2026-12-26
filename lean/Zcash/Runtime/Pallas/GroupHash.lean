module

import Zcash.Primitives.Pallas.GroupHash
import Zcash.Primitives.Pallas.Generators
import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Primitives.Pallas.GroupHash
meta import Zcash.Primitives.Pallas.Generators
meta import Zcash.Runtime.LegacyIdentity.Sha256

namespace Zcash.Runtime.Pallas.GroupHash

open Lean Zcash.Runtime.LegacyIdentity
open Zcash.Primitives.Pallas Zcash.Primitives.Pallas.Generators Zcash.Primitives.Pallas.GroupHash
open Zcash.Pools.Orchard.Statement (Point pallasQ)
open CompElliptic.CurveForms.ShortWeierstrass CompElliptic.Fields.Pasta
open CompElliptic.Curves.Pasta.Pallas (iso isoCurve)

private def field (value : Json) : Except String PallasBaseField := do
  let text ← value.getStr?
  let some n := text.toNat? | throw "expected decimal field element"
  if h : n < pallasQ then
    unless toString n == text do throw "noncanonical decimal"
    return toField ⟨n, h⟩
  else throw "out of field"

private def pair (p : SWPoint isoCurve) : Json :=
  toJson [toString p.x.val, toString p.y.val]

private def point (value : Json) : Except String (SWPoint isoCurve) := do
  if value == Json.null then return 0
  let #[a,b] ← value.getArr? | throw "expected IsoPallas coordinates or null"
  let x ← field a
  let y ← field b
  if h : OnCurve isoCurve.A isoCurve.B (x,y) then return ⟨x, y, .inl h⟩
  else throw "not on IsoPallas"

private def fixed (name : String) : Except String Point := do
  match name with
  | "value" => return valueBase
  | "randomness" => return randomnessBase
  | "spend-auth" => return spendBase
  | "nullifier" => return nullifierK
  | "note-r" => return noteCommitR
  | "ivk-r" => return commitIvkR
  | "merkle-q" => return merkleQ
  | "note-q" => return noteQ
  | "ivk-q" => return ivkQ
  | _ =>
    let ["s", suffix] := name.splitOn "-" | throw "unknown generator"
    let some j := suffix.toNat? | throw "expected chunk index"
    unless suffix.length == 4 do throw "expected four digits"
    if h : j < 1024 then return S ⟨j,h⟩
    else throw "chunk index out of range"

private def encoded (p : Point) : Json := toJson (encodeHex (encode p))

/-- Component cases inject mathematical inputs, not claimed hash preimages. -/
def observe (request : Json) : Except String Json := do
  match ← request.getObjValAs? String "op" with
  | "hash" =>
    let d := (← decodeHex (← request.getObjVal? "domain")).data.toList
    let m := (← decodeHex (← request.getObjVal? "message")).data.toList
    let some p := Zcash.Primitives.Pallas.GroupHash.hash d m
      | return Json.mkObj [("error", .str "domain")]
    let e := expand d m
    return Json.mkObj [("dst", .str (encodeHex ⟨e.dst.toArray⟩)),
      ("b0", .str (encodeHex e.b0.val)), ("b1", .str (encodeHex e.b1.val)),
      ("b2", .str (encodeHex e.b2.val)), ("u0", .str (toString e.u0.val)),
      ("u1", .str (toString e.u1.val)), ("q0", pair (mapToIso (toField e.u0))),
      ("q1", pair (mapToIso (toField e.u1))), ("encoding", encoded p)]
  | "map" => return Json.mkObj [("q", pair (mapToIso (← field (← request.getObjVal? "u"))))]
  | "combine" =>
    let a ← point (← request.getObjVal? "q0")
    let b ← point (← request.getObjVal? "q1")
    return Json.mkObj [("encoding", encoded (fromSW (iso.map (a + b))))]
  | "fixed" => return Json.mkObj [("encoding", encoded (← fixed (← request.getObjValAs? String "name")))]
  | _ => throw "unknown operation"

def run : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result ← IO.ofExcept (Json.parse line >>= observe)
    output.putStrLn result.compress
    output.flush

end Zcash.Runtime.Pallas.GroupHash

public def main : IO Unit := Zcash.Runtime.Pallas.GroupHash.run
