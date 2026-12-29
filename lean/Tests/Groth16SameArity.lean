module

import Zcash.Primitives.Groth16.Verifier.Exec
meta import Zcash.Primitives.Groth16.Verifier.Exec

open Zcash.Pools.Sapling Zcash.Primitives.Groth16

-- Operate directly on the SDK's explicit Fr vector. Keep the fixture entry
-- and source closure of the separately sealed comparison unchanged.
private def checkKey (dir : System.FilePath) (id : String) (kind : SaplingCircuitKind) : IO Unit := do
  let raw ← IO.FS.readBinFile (dir / (id ++ ".proof.bin"))
  let fields ← IO.FS.readBinFile (dir / (id ++ ".inputs.bin"))
  let .ok proof := decodeProof raw | throw (IO.userError "invalid retained proof")
  let .ok selected := selectedKey kind | throw (IO.userError "invalid selected key")
  unless fields.size == 32 * kind.arity do throw (IO.userError "wrong vector length")
  let inputs ← (List.range kind.arity).mapM fun i => do
    let n := (fields.extract (32*i) (32*i+32)).data.foldr (fun b n => n * 256 + b.toNat) 0
    unless n < Statement.jubjubQ do throw (IO.userError "noncanonical Fr")
    pure (n : Fr)
  let key := selected.key
  let constant :: first :: rest := key.ic | throw (IO.userError "missing IC terms")
  if constant.projectiveEq first then throw (IO.userError "indistinguishable IC terms")
  let changed := { key with ic := first :: first :: rest }
  unless (accumulate changed.ic inputs).isSome do throw (IO.userError "substitution changed arity")
  unless verify key inputs proof && (prepare key).verify inputs proof do
    throw (IO.userError s!"{id}: original equation failed")
  if verify changed inputs proof || (prepare changed).verify inputs proof then
    throw (IO.userError s!"{id}: same-arity IC substitution accepted")
  IO.println s!"{id}: both equations accepted the original key and rejected IC[1] in slot zero"

public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "supply the retained Sapling fixture directory")
  checkKey dir "v5-h108-t0-output-0" .output
  checkKey dir "v6-h429-t1-spend-0" .spend
