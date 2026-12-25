module

import all Zcash.Runtime.Historical.Protocol
import Zcash.Runtime.LegacyIdentity.Sha256
import Zcash.Validation.Historical.RedPallas.Route
meta import Zcash.Runtime.Historical.Protocol
meta import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Validation.Historical.RedPallas.Route

open Lean Zcash.Validation.Historical Zcash.Validation.Historical.RedPallas
open Zcash.Runtime.Historical.Protocol Zcash.Runtime.LegacyIdentity

/-- Isolate the actual local checks after the Pallas byte preflight. The
positive native bit is intentionally injected even for bad signatures. -/
private def observe (request : Json) : Except String String := do
  let raw ← decodeHex (← request.getObjVal? "raw")
  let selected ← (job (← request.getObjVal? "job")).mapError fun _ => "job"
  let outcome ← match Pallas.preflight raw .nu6_3 selected with
    | .error (.plan (.pointIdentity .spendKey)) => pure "context:identity-rk"
    | .error _ => throw "unexpected preflight failure"
    | .ok bundle =>
      match checkItems [⟨selected, bundle.inputs, true⟩] with
      | .ok () => pure "accepted"
      | .error (.disagreement _ (.spend ordinal)) => pure s!"disagreement:spend:{ordinal}"
      | .error (.disagreement _ .binding) => pure "disagreement:binding"
      | .error _ => throw "unexpected disposition"
  return (← request.getObjValAs? String "id") ++ "\t" ++ outcome

public def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    IO.println (← IO.ofExcept (Json.parse line >>= observe))
