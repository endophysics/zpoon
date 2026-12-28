module

public import Zcash.Runtime.Historical.ScriptBackend
public import Zcash.Validation.Historical.ScriptLocal

@[expose] public section

namespace Zcash.Runtime.NU8ScriptBackend

open Lean Zcash.Pools.Transparent.Script Zcash.Runtime.Historical
open Zcash.Validation.Historical

/-- Script flags are independent of the other concrete backend choices.
The shared selector rejects overlapping owners, not different flag orders. -/
def options (args : List String) : Except String (ScriptLocal.Profile × List String) := do
  let (flags, rest) := args.partition ScriptLocal.isFlag
  let some profile := ScriptLocal.select flags | throw "repeated local Script ownership"
  return (profile, rest)

/-- Dispatch by ownership of the pending operation, never by its result.
In particular `false` is returned directly, including for a malformed key. -/
def call (backend : ScriptBackend.Backend) (context : Json) (event : VM.Event) : IO VM.Event :=
  match event with
  | .attempt _ => backend.call context event
  | .hash .. =>
    if backend.script.hash.isSome then ScriptBackend.ownedFor backend backend.script context event
    else backend.call context event
  | .verify .. =>
    if backend.script.verify.isSome then ScriptBackend.ownedFor backend backend.script context event
    else backend.call context event

end Zcash.Runtime.NU8ScriptBackend
