module

import Lean.Data.Json
import Zcash.Primitives.Sinsemilla.Concrete
meta import Zcash.Primitives.Sinsemilla.Concrete

namespace Tests.SinsemillaVectors

open Lean Zcash.Pools.Orchard Zcash.Pools.Orchard.Statement
open Zcash.Primitives Zcash.Primitives.Sinsemilla Zcash.Primitives.Pallas.Generators

private def hexDigits : Array Char := "0123456789abcdef".toList.toArray

private def le32 (n : Nat) : String := String.ofList <| (List.range 32).flatMap fun i =>
  let byte := n / 256^i % 256
  [hexDigits[byte / 16]!, hexDigits[byte % 16]!]

private def fromHex (s : String) : Except String Nat := do
  let ds := s.toList
  unless ds.length == 64 do throw "expected LE32"
  let digits ← ds.mapM fun c =>
    if '0' ≤ c && c ≤ '9' then pure (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then pure (10 + c.toNat - 'a'.toNat)
    else throw "invalid hex"
  let rec parse : List Nat → Nat
    | h :: l :: rest => 16*h + l + 256*parse rest
    | _ => 0
  return parse digits

private def encoded (j : Json) (key : String) : Except String Nat :=
  j.getObjValAs? String key >>= fromHex

private def scalarBits (j : Json) : Except String ScalarBits := do
  let r ← encoded j "r"
  if h : r < pallasR then
    return ⟨r, Nat.lt_trans h (by decide : pallasR < 2^255)⟩
  else throw "invalid scalar"

private def base (j : Json) (key : String) : Except String BaseField := do
  let n ← encoded j key
  if h : n < pallasQ then return ⟨n, h⟩ else throw s!"invalid base field element: {key}: {n}"

private def pointIn (j : Json) (key : String) : Except String Point := do
  let n ← encoded j key
  let some point := Pallas.decode (BitVec.ofNat 256 n) | throw "invalid point"
  return point

private def bitsIn (j : Json) : Except String (List Bool) := do
  let s ← j.getObjValAs? String "bits"
  s.toList.mapM fun c => match c with
    | '0' => pure false
    | '1' => pure true
    | _ => throw "invalid bit"

private def encodedPoint (p : Point) : String := le32 p.representation.toNat

private def pointOut : Option Point → Json
  | none => Json.mkObj [("status", toJson "undefined")]
  | some p => Json.mkObj [("status", toJson (if p = .identity then "identity" else "point")),
                           ("repr", toJson (encodedPoint p))]

private def baseOut (x : Option BaseField) : Json := toJson (x.map (le32 ∘ Fin.val))

private def result {n : Nat} (msg : BitVec n) (p : Except Error (Option Point))
    (x : Except Error (Option BaseField)) (extra : List (String × Json) := []) : Except String Json :=
  match p, x with
  | .error .overlength, .error .overlength => pure <| Json.mkObj [("status", toJson "overlength")]
  | .error .unsupportedDomain, .error .unsupportedDomain => pure <| Json.mkObj [("status", toJson "unsupported")]
  | .ok point, .ok field => pure <| Json.mkObj (extra ++
      [("chunks", toJson ((chunks msg).map Fin.val)), ("point", pointOut point), ("x", baseOut field)])
  | _, _ => throw "point and short entrypoints disagree on error"

private def hashOut {n : Nat} (d : String) (msg : BitVec n)
    (extra : List (String × Json) := []) : Except String Json :=
  result msg (hashToPoint d msg) (hash d msg) extra

private def commitOut {n : Nat} (d : String) (r : ScalarBits) (msg : BitVec n)
    (extra : List (String × Json) := []) : Except String Json :=
  result msg (commit d r.toScalar msg) (shortCommit d r.toScalar msg) extra

-- Only the Sinsemilla fields of this parameter are queried after specialization.
private def interpreted : Primitives := specialize {
  groupHash := fun _ _ => .identity
  sinsemillaCommit := fun _ _ _ => none
  sinsemillaHashToPoint := fun _ _ => none
  poseidon := fun _ _ => 0
}

-- A toy designated base, not one of the protocol's S/Q/R points. Small signed
-- multiples give controlled equal/opposite/identity cases and are not searches.
private def toyBase : Point := .affine ⟨pallasQ - 1, by decide⟩ 2 (by decide) (by decide) (by decide)

private def toyPoint (n : Int) : Point := Pallas.group.scale (scalarOfInt n) toyBase

private def toy (j : Json) : Except String Json := do
  let kind ← j.getObjValAs? String "kind"
  let q := toyPoint (← j.getObjValAs? Int "q")
  let ss := (← j.getObjValAs? (List Int) "s").toArray.map toyPoint
  let words ← (← j.getObjValAs? (List Nat) "words").mapM fun i =>
    if h : i < 1024 then pure (⟨i, h⟩ : Word) else throw "invalid toy word"
  let s (w : Word) := ss[w.val]?.getD .identity
  let p ← match kind with
    | "incomplete" => pure (incomplete q (s 0))
    | "partial-left" => pure (partialAdd none (some q))
    | "partial-right" => pure (partialAdd (some q) none)
    | "step" => pure (step s 0 q)
    | "fold" => pure (fold s q words)
    | "blind" =>
      let r := scalarOfInt (← j.getObjValAs? Int "r")
      pure (blind (s 1) r (fold s q words))
    | _ => throw "unknown toy operation"
  return Json.mkObj [("point", pointOut p), ("x", baseOut (p.map Point.extract))]

private def observe (j : Json) : Except String Json := do
  let id ← j.getObjValAs? String "id"
  let op ← j.getObjValAs? String "op"
  let row ← match op with
    | "generators" => pure <| Json.mkObj [
      ("s", toJson (List.ofFn fun i : Word => encodedPoint (S i))),
      ("q", toJson ([merkleQ, noteQ, ivkQ].map encodedPoint)),
      ("r", toJson ([noteCommitR, commitIvkR].map encodedPoint))]
    | "hash" | "over-hash" | "unsupported" =>
      hashOut (← j.getObjValAs? String "domain") (BitVec.ofBoolListLE (← bitsIn j))
    | "commit" | "over-commit" =>
      commitOut (← j.getObjValAs? String "domain") (← scalarBits j) (BitVec.ofBoolListLE (← bitsIn j))
    | "tree" =>
      let n ← j.getObjValAs? Nat "level"
      if h : n < NoteTree.depth then
        let level : NoteTree.Level := ⟨n, h⟩
        let left ← base j "left"
        let right ← base j "right"
        let out := NoteTree.combine tree level left right
        hashOut NoteTree.domain (NoteTree.packedBits level left right) [("combined", baseOut (some out))]
      else throw "invalid tree level"
    | "empty-walk" => pure <| Json.mkObj [("roots", toJson (Id.run do
        let mut node := NoteTree.uncommitted
        let mut roots := #[le32 node.val]
        for level in List.ofFn fun i : NoteTree.Level => i do
          node := NoteTree.combine tree level node node
          roots := roots.push (le32 node.val)
        pure roots))]
    | "ivk" =>
      let ak ← base j "ak"
      let nk ← base j "nk"
      let r ← scalarBits j
      let msg := (BitVec.ofNat 255 nk.val).append (BitVec.ofNat 255 ak.val)
      commitOut "z.cash:Orchard-CommitIvk" r msg [("consumer", baseOut (interpreted.commitIvk r ak nk))]
    | "note" =>
      let g ← pointIn j "gd"
      let pk ← pointIn j "pk"
      let value ← j.getObjValAs? String "value"
      let some v := value.toNat? | throw "invalid note value"
      unless v < 2^64 do throw "invalid note value"
      let rho ← base j "rho"
      let psi ← base j "psi"
      let r ← scalarBits j
      let msg := noteCommitInput g pk v.toUInt64 rho psi
      commitOut "z.cash:Orchard-NoteCommit" r msg
        [("consumer", baseOut ((interpreted.noteCommit r g pk v.toUInt64 rho psi).map Point.extract)),
         ("gd", toJson (encodedPoint g))]
    | "toy" => toy j
    | _ => throw "unknown observation operation"
  return Json.mkObj [("id", toJson id), ("result", row)]

private def run : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let rows ← IO.ofExcept (Json.parse input >>= Json.getArr? >>= (·.mapM fun j =>
    (observe j).mapError fun e => s!"{(j.getObjValAs? String "id").toOption.getD "?"}: {e}"))
  IO.println (Json.arr rows).compress

end Tests.SinsemillaVectors

public def main : IO Unit := Tests.SinsemillaVectors.run
