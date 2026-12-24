module

import Zcash.Runtime.NU8Acceptance

public def main (args : List String) : IO Unit := do
  let header :: mode :: rest := args | throw (IO.userError "expected test header provider, limit mode and acceptance arguments")
  let defaults := Zcash.Runtime.NU8MixedShieldedWire.productionLimits
  let limits := match mode with
    | "request" => { defaults with requestBytes := 1 }
    | "output" => { defaults with outputBytes := 1 }
    | "timeout" => { defaults with deadlineMs := 2000 }
    | "unsupported" => { defaults with itemBound := 1 }
    | _ => defaults
  -- Allow process startup under concurrent builds before timing out the sleeping test provider.
  let headerDeadline := if mode == "header-timeout" then 2000 else 60000
  let oldLimit := if mode == "old-transcript" then 2 else Zcash.Runtime.NU8OldScript.maxTranscriptBytes
  Zcash.Runtime.NU8Acceptance.runWithProviders rest id .historical #[header] headerDeadline limits oldLimit
