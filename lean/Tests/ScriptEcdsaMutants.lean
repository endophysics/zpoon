module

import Zcash.Validation.Historical.ScriptEcdsa
import Zcash.Primitives.Sha256.Exec
import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Validation.Historical.ScriptEcdsa
meta import Zcash.Primitives.Sha256.Exec
meta import Zcash.Runtime.LegacyIdentity.Sha256

open Lean Zcash.Validation.Historical EthLib.Cryptography.Secp256k1
open Zcash.Runtime.LegacyIdentity (decodeHex)

/-- Deliberately wrong comparison: check x without the scalar modulus. -/
private def compareX (q : Point) (message : Vector UInt8 32) (r s : Nat) : Bool :=
  if hr : 0 < r ∧ r < Fn.modulus then
    if hs : 0 < s ∧ s < Fn.modulus then
      let w := Fn.inv ⟨s, hs.2⟩
      let e : Fn := Fin.ofNat Fn.modulus (Ecdsa.hashToInt message)
      match Point.mulAdd (e * w) Point.generator ((⟨r, hr.2⟩ : Fn) * w) q with
      | .infinity => false
      | .affine x _ => x.val == r
    else false
  else false

private def mutated (control : String) (key der digest : ByteArray) : Option Bool := do
  if control == "forced-true" then return true
  if control == "forced-false" then return false
  if control == "rehash" then
    return ScriptEcdsa.verify key der (Zcash.Primitives.Sha256.hash digest).val
  if control == "reverse-digest" then
    return ScriptEcdsa.verify key der ⟨digest.data.reverse⟩
  if control == "ignore-parity" then
    return ScriptEcdsa.verify (key.set! 0 4) der digest
  if control == "reduce-coordinate" then
    let x := ScriptEcdsa.be (key.extract 1 33) % Fp.modulus
    let reduced := ByteArray.mk #[key[0]!] ++ ⟨(EthLib.Base.ByteOrder.toBE 32 x).toArray⟩
    return ScriptEcdsa.verify reduced der digest
  let (r,s) ← ScriptEcdsa.decodeDer der
  if control == "low-s-only" then
    return Ecdsa.isLowS s && ScriptEcdsa.verify key der digest
  let q ← ScriptEcdsa.decodeKey key
  if h : digest.size = 32 then
    let message : Vector UInt8 32 := ⟨digest.data,h⟩
    if control == "reduce-scalar" then return Ecdsa.verify q message (r % Fn.modulus) (s % Fn.modulus)
    if control == "x-not-mod-n" then return compareX q message r s
    none
  else none

private def get : Except String α → IO α
  | .error e => throw (IO.userError e)
  | .ok x => pure x

public def main (_ : List String) : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let row ← get (Json.parse line)
    let name ← get (row.getObjValAs? String "mutant")
    let id ← get (row.getObjVal? "id")
    let key ← get (row.getObjVal? "key" >>= decodeHex)
    let der ← get (row.getObjVal? "der" >>= decodeHex)
    let digest ← get (row.getObjVal? "digest" >>= decodeHex)
    let some answer := mutated name key der digest | throw (IO.userError "mutant did not reach its stage")
    IO.println (Json.mkObj [("mutant", .str name), ("id", id), ("result", .bool answer)]).compress
