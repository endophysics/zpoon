module

import Lean.Data.Json
import Zcash.Primitives.ChaCha20Poly1305
import Zcash.Pools.Sapling.Recovery.Aead
import Zcash.Pools.Orchard.Recovery.Aead
import Zcash.Pools.Sapling.WireV5.Exec
import Zcash.Pools.Orchard.WireV5.Exec
import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Primitives.ChaCha20Poly1305
meta import Zcash.Pools.Sapling.Recovery.Aead
meta import Zcash.Pools.Orchard.Recovery.Aead
meta import Zcash.Pools.Sapling.WireV5.Exec
meta import Zcash.Pools.Orchard.WireV5.Exec
meta import Zcash.Runtime.LegacyIdentity.Sha256

open Lean Zcash.Primitives.ChaCha20Poly1305
open Zcash.Runtime.LegacyIdentity (decodeHex encodeHex)

private def bytes (j : Json) (name : String) : Except String ByteArray :=
  j.getObjVal? name >>= decodeHex

private def hex (data : ByteArray) : Json := toJson (encodeHex data)

private def rawResult : Except RawError ByteArray → Json
  | .ok b => Json.mkObj [("status", "ok"), ("bytes", hex b)]
  | .error e => Json.mkObj [("status", toJson (match e with
      | .keyWidth _ => "key-width"
      | .nonceWidth _ => "nonce-width"
      | .tagWidth _ => "tag-width"
      | .truncated _ => "truncated"
      | .algorithm .authenticationFailed => "authentication"
      | .algorithm (.aadTooLong _) => "aad-length"
      | .algorithm (.counterExhausted ..) => "counter"))]

private def primitive (op : String) (j : Json) : Except String Json := do
  if op == "limits" then
    let a ← j.getObjValAs? Nat "aadLength"
    let t ← j.getObjValAs? Nat "textLength"
    let result := (checkLengths a t).mapError RawError.algorithm
    return rawResult (result.map fun _ => ByteArray.empty)
  let key ← bytes j "key"
  let nonce ← bytes j "nonce"
  let aad ← bytes j "aad"
  let input ← bytes j "input"
  match op with
  | "open" => pure (rawResult (decryptBytes key nonce aad input))
  | "open-detached" => pure (rawResult (decryptDetachedBytes key nonce aad input (← bytes j "tag")))
  | "seal" => pure (rawResult (encryptBytes key nonce aad input))
  | _ => throw "unknown AEAD command"

private def observe (role : String) (input supplied : ByteArray) (localResult : Option ByteArray) :
    StateM (Array Json) Unit :=
  modify (·.push (Json.mkObj [("role", toJson role), ("input", hex input), ("supplied", hex supplied),
    ("local", (localResult.map hex).getD Json.null)]))

private def recoveryResult [Repr ε] (finish : α → ByteArray × ByteArray) : Except ε α → Json
  | .error e => Json.mkObj [("status", toJson (reprStr e |>.splitOn "." |>.getLast!))]
  | .ok n => let (plaintext, pkd) := finish n
    Json.mkObj [("status", "ok"), ("plaintext", hex plaintext), ("pkd", hex pkd)]

open Zcash.Pools.Sapling.Recovery in
private def sapling (j : Json) : Except String Json := do
  let raw ← bytes j "raw"
  let start ← j.getObjValAs? Nat "start"
  let stop := start + Zcash.Pools.Sapling.WireV5.Output.wireBytes
  unless stop ≤ raw.size do throw "Sapling original span"
  let (view, _) ← (Zcash.Pools.Sapling.WireV5.Output.read ⟨raw, start, stop⟩).mapError (fun _ => "Sapling parse")
  let input := view.materialize raw
  let rows ← (← j.getObjVal? "calls").getArr?
  let calls : List Call ← rows.toList.mapM fun row => do
    pure ⟨← row.getObjValAs? String "role", ← bytes row "input", ← bytes row "output"⟩
  let control := (j.getObjValAs? String "control").toOption
  let more : Answers := fun op =>
    match control, aeadAnswer op with
    | some "allow-owner-failure-fallback", some none => none
    | some "skip-owned-answer", _ => none
    | _, answer => answer
  let (checked, reached) := (checkKeysM (fun op => observe op.role op.input) input calls more).run #[]
  let result := recoveryResult (fun n : Note => (n.plaintext, n.pkd))
  return Json.mkObj [("replay", result checked), ("reached", Json.arr reached),
    ("direct", result (recoverLocal input))]

open Zcash.Pools.Orchard.Recovery in
private def orchard (j : Json) : Except String Json := do
  let raw ← bytes j "raw"
  let start ← j.getObjValAs? Nat "start"
  let stop := start + Zcash.Pools.Orchard.WireV5.Action.wireBytes
  unless stop ≤ raw.size do throw "Ironwood original span"
  let (view, _) ← (Zcash.Pools.Orchard.WireV5.Action.read ⟨raw, start, stop⟩).mapError (fun _ => "Ironwood parse")
  let input := view.materialize raw
  let rows ← (← j.getObjVal? "calls").getArr?
  let calls : List Call ← rows.toList.mapM fun row => do
    pure ⟨← row.getObjValAs? String "role", ← bytes row "input", ← bytes row "output"⟩
  let (checked, reached) := (checkKeysM (fun op => observe op.role op.input) input calls aeadAnswer).run #[]
  return Json.mkObj [("replay", recoveryResult (fun n : Note => (n.plaintext, n.pkd)) checked),
    ("reached", Json.arr reached)]

private def run (j : Json) : Except String Json := do
  let id ← j.getObjValAs? String "id"
  let op ← j.getObjValAs? String "op"
  let result ← match op with
  | "sapling" => sapling j
  | "ironwood" => orchard j
  | _ => primitive op j
  return Json.mkObj [("id", toJson id), ("result", result)]

public def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let done ← IO.ofExcept (Json.parse line >>= run)
    stdout.putStrLn done.compress
