module

import Zcash.Validation.Historical.ScriptEcdsaProofs
import Zcash.Chain.Historical.ScriptExecutionProofs
import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Validation.Historical.ScriptEcdsa
meta import Zcash.Runtime.LegacyIdentity.Sha256

open Zcash.Validation.Historical Zcash.Pools.Transparent.Script
open Zcash.Runtime.LegacyIdentity (decodeHex)

/-- The selected accepted occurrence's positive result establishes the
independent relation on exactly the original key, DER and raw message. -/
example {sha hash base state raw time accepted ordinal dto tx i wire previous coin events}
    {n : Nat} {trial : VM.Trial} {digest : ByteArray}
    (source : ScriptExecution.AcceptedInput sha hash (ScriptEcdsa.interpretation base)
      state raw time accepted ordinal dto tx i wire previous coin events)
    (atTrial : events[n]? = some (.verify trial digest true)) :
    ScriptDigest.DigestSpec hash (ScriptEcdsa.interpretation base) tx previous i trial digest ∧
      ScriptEcdsa.Valid trial.candidate.key trial.der digest :=
  ⟨(source.trial atTrial).1, ScriptEcdsa.verify_iff.mp (source.trial atTrial).2.1.symm⟩

public def main (_ : List String) : IO Unit := do
  let .ok key := decodeHex (.str "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798")
    | throw (IO.userError "key hex")
  let .ok der := decodeHex (.str "304402200908103d02f1870206cb87e064b77c2b149d29d7a259a4b0806a5c6587132cd20220069c3a53a5b7f8d0ce7f16b5d1051ecdac70e5f4e36a157e893d6add2c8542fa")
    | throw (IO.userError "DER hex")
  let .ok digest := decodeHex (.str "030a11181f262d343b424950575e656c737a81888f969da4abb2b9c0c7ced5dc")
    | throw (IO.userError "digest hex")
  unless ScriptEcdsa.verify key der digest do throw (IO.userError "known verification")
  match ScriptEcdsa.verifyChecked key der .empty with
  | .error (.digest 0) => IO.println "ECDSA verification: valid; empty digest: width error"
  | _ => throw (IO.userError "width error expected")
