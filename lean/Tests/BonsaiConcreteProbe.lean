module

import Zcash.Experimental.NU8.Authorization.PQ.Concrete
import Zcash.Runtime.WireV7.Transport
import Zcash.Runtime.Historical.Frames
meta import Zcash.Experimental.NU8.Authorization.PQ.Concrete
meta import Zcash.Runtime.WireV7.Transport
meta import Zcash.Runtime.Historical.Frames

open Lean Zcash.Experimental.NU8.Authorization.PQ.Bonsai
open Zcash.Runtime.WireV7.Transport

private def hex (b : Bytes) : Json := .str (encodeHex ⟨b.toArray⟩)

private def run (j : Json) : Except String Json := do
  let operation ← j.getObjValAs? String "operation"
  if operation == "hash" then
    let domain ← j.getObjValAs? String "domain"
    let input := bytes (← decodeHex (← j.getObjVal? "input"))
    let output ← match domain with
      | "s-tree" => pure (concrete.blake2s .tree input).val
      | "s-wot" => pure (concrete.blake2s .wot input).val
      | "b-tree" => pure (concrete.blake2b .tree input).val
      | "b-message" => pure (concrete.blake2b .message input).val
      | "b-digest" => pure (concrete.blake2b .digest input).val
      | _ => throw "unknown domain"
    return .mkObj [("output", hex output)]
  else if operation == "verify" then
    let key ← decodeHex (← j.getObjVal? "key")
    let message ← decodeHex (← j.getObjVal? "message")
    let ctx ← decodeHex (← j.getObjVal? "context")
    let signature ← decodeHex (← j.getObjVal? "signature")
    let roots := reconstruct concrete (bytes key) (bytes message) (bytes ctx) (bytes signature)
    let accepted := match roots with
      | none => false
      | some (_,_,_,root) => root == node (bytes key) 20
    let roots := roots.map fun (a,b,c,d) => [hex a, hex b, hex c, hex d]
    return .mkObj [("accepted", toJson accepted), ("roots", toJson roots)]
  else throw "unknown operation"

public def main : IO Unit := do
  let reader ← Zcash.Runtime.Historical.Frames.Reader.ofStream (← IO.getStdin) (4 * 1024 * 1024)
  let out ← IO.getStdout
  repeat
    match ← reader.readFrame with
    | .error e => throw (IO.userError e)
    | .ok none => break
    | .ok (some line) =>
      let reply ← IO.ofExcept (Json.parse line >>= run)
      out.putStrLn reply.compress
      out.flush
