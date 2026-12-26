import Zcash.Pools.Orchard.Nullifier
import Zcash.Runtime.LegacyIdentity.Sha256

open Lean Zcash.Types Zcash.Pools.Orchard Zcash.Pools.Orchard.Statement
open Zcash.Primitives
open Zcash.Runtime.LegacyIdentity (decodeHex encodeHex)

private def query (req : Json) : Except String Json := do
  let label ← (← req.getObjVal? "case").getStr?
  let op ← (← req.getObjVal? "op").getStr?
  let nk ← decodeHex (← req.getObjVal? "nk")
  let rho ← decodeHex (← req.getObjVal? "rho")
  let value ← match op with
    | "hash" => pure (Poseidon.hashBytes nk rho)
    | "derive" => pure (Nullifier.deriveBytes nk rho
        (← decodeHex (← req.getObjVal? "psi")) (← decodeHex (← req.getObjVal? "cm")))
    | _ => throw "unknown Poseidon qualification operation"
  return Json.mkObj [("case", toJson label), ("value", (value.map fun v => toJson (encodeHex v)).getD .null)]

open Zcash.Circuits (Fp)
open Zcash.Circuits.Poseidon Zcash.Circuits.Poseidon.Permute

private def rounds : Json := Id.run do
  let full := fun i s => FullRound.value (FullRound.params P128Pow5T3.roundConstants P128Pow5T3.mds i) s
  let pair := fun i s => PartialRounds.value (PartialRounds.paramsP128 P128Pow5T3.roundConstants i) s
  let encode (s : State Fp) := toJson ([s.x0, s.x1, s.x2].map fun x =>
    encodeHex (encodeBase (Zcash.Primitives.Pallas.ofField x)).toWireBytes)
  let mut state : State Fp := ⟨1, 2, (2^65 : Nat)⟩
  let mut fields := []
  for i in [:4] do
    state := full i state
    if i == 0 || i == 3 then fields := (toString (i + 1), encode state) :: fields
  for i in [:28] do
    state := pair (4 + 2 * i) state
    if i == 0 || i == 13 || i == 27 then fields := (toString (6 + 2 * i), encode state) :: fields
  for i in [:4] do
    state := full (60 + i) state
    if i == 0 || i == 3 then fields := (toString (61 + i), encode state) :: fields
  return Json.mkObj fields

def main : List String → IO Unit
  | ["--rounds"] => IO.println rounds.compress
  | [path] => do
    let source ← IO.FS.readFile path
    let result := do
      let requests ← (← Json.parse source).getArr?
      return Json.arr (← requests.mapM query)
    match result with
    | .error msg => throw (IO.userError msg)
    | .ok rows => IO.println rows.compress
  | _ => throw (IO.userError "usage: poseidon_probe ARITHMETIC_JSON | --rounds")
