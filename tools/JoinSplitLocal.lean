import Lean
import Zcash.Runtime.LegacyIdentity.Sha256
import Zcash.Validation.Historical.JoinSplitPlan.Ed25519

open Lean Zcash.Validation.Historical.JoinSplitPlan

/-- Isolated operation probe. The evidence reader binds these original bytes to
    their fixture occurrence; this does not prepare a block or admit a receipt. -/
private def verify (row : Json) : Except String Json := do
  let adapter ← match ← row.getObjValAs? String "adapter" with
    | "sodium1015" => pure Ed25519Adapter.sodium1015
    | "sodium1018-zcash-patches" => pure Ed25519Adapter.sodium1018ZcashPatches
    | "zip215" => pure Ed25519Adapter.zip215
    | _ => throw "unknown probe adapter"
  let revision ← match ← row.getObjValAs? String "revision" with
    | "pre-canopy" => pure SignatureRevision.preCanopy
    | "canopy" => pure SignatureRevision.canopy
    | _ => throw "unknown probe revision"
  let bytes := fun field => row.getObjVal? field >>= Zcash.Runtime.LegacyIdentity.decodeHex
  let key ← bytes "publicKey"
  let signature ← bytes "signature"
  let message ← bytes "sighash"
  unless key.size == 32 && signature.size == 64 && message.size == 32 do
    throw "incorrect JoinSplit probe width"
  let valid := adapter.verify ⟨revision, key, signature, message⟩
  return Json.mkObj [("request", row), ("valid", toJson valid)]

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result ← IO.ofExcept (Json.parse line >>= verify)
    output.putStrLn result.compress
