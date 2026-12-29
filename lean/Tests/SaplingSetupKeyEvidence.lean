module

import Zcash.Primitives.Groth16.SetupKeyChecks
meta import Zcash.Primitives.Groth16.SetupKeyChecks

open Zcash.Pools.Sapling Zcash.Primitives.Groth16

private def inspect (kind : SaplingCircuitKind) (path : System.FilePath) : IO VerifyingKey := do
  let raw ← IO.FS.readBinFile path
  let keyBytes := raw.extract 0 (keySize (kind.arity + 1))
  unless keyBytes == selectedBytes kind do throw (IO.userError s!"{path}: wrong selected key bytes")
  let .ok key := decodeKey (kind.arity + 1) keyBytes
    | throw (IO.userError s!"{path}: invalid selected key")
  unless SetupKeyChecks.check key do throw (IO.userError s!"{path}: inconsistent public key")
  IO.println s!"{path.fileName.getD "parameters"}: exact key prefix, finite alpha/beta/delta, unit gamma and both beta/delta same-scalar equations checked"
  return key

public def main (args : List String) : IO Unit := do
  let [spend, output] := args | throw (IO.userError "supply original Spend and Output parameter paths")
  let _ ← inspect .spend spend
  let out ← inspect .output output
  -- A codec roundtrip checks curve validity again. The negative is not
  -- rejected by the immutable byte pin, the field/curve codec, or arity.
  let wrong := { out with betaG1 := out.deltaG1, deltaG1 := out.betaG1 }
  let .ok readback := decodeKey (SaplingCircuitKind.output.arity + 1) wrong.encode
    | throw (IO.userError "swapped finite key points failed the codec")
  if SetupKeyChecks.checkCommonMultiple readback.betaG1 readback.beta then
    throw (IO.userError "mismatched beta passed the public equation")
  if SetupKeyChecks.checkCommonMultiple readback.deltaG1 readback.delta then
    throw (IO.userError "mismatched delta passed the public equation")
  IO.println "Swapped beta(G1)/delta(G1): exact-arity key codec accepted; both separate cross-group equations rejected"

#print axioms SetupKeyChecks.checkCommonMultiple_iff
#print axioms SetupKeyChecks.check_iff
