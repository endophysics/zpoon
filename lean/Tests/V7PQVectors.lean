module

import Zcash.Experimental.NU8.Authorization.PQ.Bonsai
import Zcash.Runtime.WireV7.Transport
import Zcash.Runtime.Historical.Frames
meta import Zcash.Experimental.NU8.Authorization.PQ.Bonsai
meta import Zcash.Runtime.WireV7.Transport
meta import Zcash.Runtime.Historical.Frames

open Lean Zcash.Experimental.NU8.Authorization.PQ.Bonsai
open Zcash.Runtime.WireV7.Transport

/-! Qualification only. Tables are keyed by exact full personalization and input;
unused entries are permitted, never interpreted in ordinal order. Missing keys
panic with a distinct diagnostic and require LEAN_ABORT_ON_PANIC=1. The harness
separately tests empty domains, absent/wrong exact keys, output widths and duplicates. -/
private abbrev Table (n : Nat) := Std.HashMap (Bytes × Bytes) {b : Bytes // b.length = n}

private def insert {n : Nat} (table : Table n) (p x y : Bytes) : Except String (Table n) := do
  if table.contains (p,x) then throw "repeated hash input"
  if h : y.length = n then return table.insert (p,x) ⟨y,h⟩
  else throw "truncated BLAKE output"

private def interpret (j : Json) : Except String Hashes := do
  let mut short : Table 32 := {}
  let mut long : Table 64 := {}
  for call in (← j.getArr?) do
    let #[p,x,y] ← call.getArr? | throw "invalid primitive call"
    let p := bytes (← decodeHex p)
    let x := bytes (← decodeHex x)
    let y := bytes (← decodeHex y)
    if p.length == 8 then short ← insert short p x y
    else if p.length == 16 then long ← insert long p x y
    else throw "invalid personalization"
  let some first := short.toList.head? | throw "no short hashes"
  let some second := long.toList.head? | throw "no long hashes"
  letI : Inhabited Full32 := ⟨first.2⟩
  letI : Inhabited Full64 := ⟨second.2⟩
  return ⟨fun d x => match short[(shortPersonalization d, x)]? with
      | some v => v
      | none => panic! "missing exact short hash lookup",
    fun d x => match long[(longPersonalization d, x)]? with
      | some v => v
      | none => panic! "missing exact long hash lookup"⟩

private def hex (bs : Bytes) : Json := Json.str (encodeHex ⟨bs.toArray⟩)

private def noHashes : Hashes :=
  letI : Inhabited Full32 := ⟨⟨zeros 32, by decide⟩⟩
  letI : Inhabited Full64 := ⟨⟨zeros 64, by decide⟩⟩
  ⟨fun _ _ => panic! "unexpected short hash on framing rejection",
   fun _ _ => panic! "unexpected long hash on framing rejection"⟩

private def vector (j : Json) : Except String Json := do
  let id ← j.getObjVal? "id"
  let key ← decodeHex (← j.getObjVal? "key")
  let message ← decodeHex (← j.getObjVal? "message")
  let ctx ← decodeHex (← j.getObjVal? "context")
  let signature ← decodeHex (← j.getObjVal? "signature")
  let calls ← j.getObjVal? "calls"
  let _ ← calls.getArr?
  let pk := bytes key
  let sig := bytes signature
  if pk.length != 40 || sig.length != 7812 || (bytes ctx).length > 255 then
    if verify noHashes key message ctx signature then throw "framing verifier mismatch"
    let stage := if pk.length != 40 then "key-width"
      else if sig.length != 7812 then "signature-width" else "context"
    return Json.mkObj [("id", id), ("stage", Json.str stage), ("accepted", false)]
  let some prefixed := messagePrefix (bytes ctx) (bytes message) | throw "invalid context"
  let hashes ← interpret calls
  let d := digest hashes (node sig 0) pk prefixed
  let index := selectedPosition d
  let seed := pk.take 20
  let fors := forsPublic hashes seed sig d
  let mut fields := [("id", id), ("prefix", hex prefixed), ("digest", hex d),
    ("indices", toJson (forsIndices d)), ("position", toJson index), ("fors", hex fors)]
  let mut layers : List Json := []
  let mut roots : List Bytes := []
  let mut value := fors
  let mut failed : Option Nat := none
  for n in [0:3] do
    if failed.isNone then
      let idx := index / 256^n
      let p := position n (layerHeight n) idx
      let dh := digitHash hashes seed p value (slice sig (layerOffset n) 4)
      let ok := digitsOK dh
      let result := layer hashes seed sig n idx value
      match result with
      | none =>
        if ok then throw "layer predicate mismatch"
        layers := layers ++ [Json.mkObj [("digitHash", hex dh), ("digitsOK", toJson ok)]]
        failed := some n
      | some root =>
        if !ok then throw "layer predicate mismatch"
        layers := layers ++ [Json.mkObj [("digitHash", hex dh), ("digitsOK", toJson ok), ("root", hex root)]]
        roots := roots ++ [root]
        value := root
  let constructed := reconstruct hashes pk (bytes message) (bytes ctx) sig
  let accepted := verify hashes key message ctx signature
  match failed, constructed with
  | some n, none =>
    if accepted then throw "verifier rejected-stage mismatch"
    fields := fields ++ [("stage", toJson s!"digits-{n}"), ("accepted", toJson false)]
  | none, some (r0,r1,r2,root) =>
    if r0 != fors || roots != [r1,r2,root] || root != value ||
        accepted != (root == node pk 20) then throw "verifier root mismatch"
    fields := fields ++ [("stage", Json.str "root"), ("accepted", toJson accepted)]
  | _, _ => throw "reconstruction stage mismatch"
  return Json.mkObj (fields ++ [("layers", toJson layers)])

public def main : IO Unit := do
  let reader ← Zcash.Runtime.Historical.Frames.Reader.ofStream (← IO.getStdin) (4 * 1024 * 1024)
  let stdout ← IO.getStdout
  repeat
    match ← reader.readFrame with
    | .error e => throw (IO.userError e)
    | .ok none => break
    | .ok (some line) =>
      let reply ← IO.ofExcept (Json.parse line >>= vector)
      stdout.putStrLn reply.compress
      stdout.flush
