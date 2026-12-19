module

import Zcash.Experimental.NU8.Authorization.PQ.Bonsai
import Zcash.Runtime.WireV7.Transport
import Zcash.Runtime.Historical.Frames
meta import Zcash.Experimental.NU8.Authorization.PQ.Bonsai
meta import Zcash.Runtime.WireV7.Transport
meta import Zcash.Runtime.Historical.Frames

open Lean Zcash.Experimental.NU8.Authorization.PQ.Bonsai
open Zcash.Runtime.WireV7.Transport

/-! Qualification only: interpret full BLAKE calls by their exact domain and
input, not by ordinal or expected final result. `get!` outside this finite
table is fatal (the harness requires LEAN_ABORT_ON_PANIC and empty stderr).
A deliberately missing lookup is separately challenged. -/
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
  return ⟨fun d x => short[(shortPersonalization d, x)]!, fun d x => long[(longPersonalization d, x)]!⟩

private def vector (j : Json) : Except String Json := do
  let hashes ← interpret (← j.getObjVal? "calls")
  let key ← decodeHex (← j.getObjVal? "key")
  let message ← decodeHex (← j.getObjVal? "message")
  let ctx ← decodeHex (← j.getObjVal? "context")
  let signature ← decodeHex (← j.getObjVal? "signature")
  let some prefixed := messagePrefix (bytes ctx) (bytes message) | throw "context"
  let d := digest hashes (node (bytes signature) 0) (bytes key) prefixed
  let some (fors, a, b, root) := reconstruct hashes (bytes key) (bytes message) (bytes ctx) (bytes signature)
    | throw "reconstruction rejected"
  let hex := fun bs : Bytes => Json.str (encodeHex ⟨bs.toArray⟩)
  return Json.mkObj [("id", ← j.getObjVal? "id"), ("prefix", hex prefixed), ("digest", hex d),
    ("indices", toJson (forsIndices d)), ("position", toJson (selectedPosition d)),
    ("roots", toJson ([fors,a,b,root].map hex)), ("accepted", toJson (verify hashes key message ctx signature))]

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
