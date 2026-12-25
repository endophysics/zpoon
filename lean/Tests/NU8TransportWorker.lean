module

import Zcash.Runtime.NU8Acceptance

public def main (args : List String) : IO Unit := do
  let header :: mode :: rest := args | throw (IO.userError "expected test header provider, limit mode and acceptance arguments")
  let defaults := Zcash.Runtime.NU8MixedShieldedWire.productionLimits
  let limits := match mode with
    | "request" => { defaults with requestBytes := 1 }
    | "output" => { defaults with outputBytes := 1 }
    | "timeout" => { defaults with deadlineMs := 10000 }
    | "unsupported" => { defaults with itemBound := 1 }
    | _ => defaults
  -- Leave enough time for a cold interpreter to record the dispatch before
  -- timing out the deliberately sleeping (120 s) test provider.
  let headerDeadline := if mode == "header-timeout" then 10000 else 60000
  let oldLimit := if mode == "old-transcript" then 2 else Zcash.Runtime.NU8OldScript.maxTranscriptBytes
  Zcash.Runtime.NU8Acceptance.runWithProviders rest id .historical #[header] headerDeadline limits oldLimit
