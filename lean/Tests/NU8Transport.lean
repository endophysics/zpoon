module

import Zcash.Runtime.NU8MixedShieldedWire

open Lean Zcash.Runtime.NU8MixedShieldedWire

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

public def main (args : List String) : IO Unit := do
  let [healthy,foreign,malformed] := args
    | throw (IO.userError "expected healthy, foreign and malformed provider paths")
  let request := Json.mkObj [("job",toJson (7 : Nat))]
  let expected := Json.mkObj [("request",request)]
  let trace ← IO.mkRef []
  let good ← collectWithTrace productionLimits healthy [request] trace
  require (match good with | .ok [j] => j == expected | _ => false) "healthy exchange"
  let bad ← collectWithTrace productionLimits foreign [request] trace
  require (match bad with | .error "association" => true | _ => false) "foreign association"
  let bad ← collectWithTrace productionLimits malformed [request] trace
  require (match bad with | .error _ => true | _ => false) "malformed response"
  let logged ← trace.get
  require (!logged.isEmpty) "malformed response trace"
  let limited ← collectWithTrace { productionLimits with requestBytes := 1 } healthy [request] trace
  require (match limited with | .error "limit" => true | _ => false) "request limit"
  let again ← collect healthy [request]
  require (match again with | .ok [j] => j == expected | _ => false) "healthy continuation"
  let negative := Json.mkObj [("request",request),("rejected",.str "invalid")]
  require (match decodeEvidence negative with | .error "invalid" => true | _ => false) "native negative"
  IO.println "transport caller: healthy, association, malformed, limit, negative, continuation"
