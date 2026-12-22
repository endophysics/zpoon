module

import Lean.Data.Json
import Zcash.Transaction.Supported.Exec
meta import Zcash.Transaction.Supported.Exec

namespace Tests.WireEnvelopeDispatch

open Lean Zcash.Transaction

-- Exercise the public source decision itself, not just the executable dispatcher.
example : Supported.BodyFormat.v3.Source ⟨⟨0x80000003⟩, some 0x03c48270⟩ ∧
    ¬ Supported.BodyFormat.v3.Source ⟨⟨0x80000003⟩, none⟩ ∧
    ¬ Supported.BodyFormat.v6.Source ⟨⟨0x80000006⟩, some 0xffffffff⟩ := by
  decide

private def classification : Option Supported.BodyFormat → String
  | none => "unsupported"
  | some .v1 => "legacy-v1"
  | some .effectiveV2 => "effective-v2"
  | some .v3 => "v3"
  | some .v4 => "v4"
  | some .v5 => "v5"
  | some .v6 => "v6"

private def observe (request : Json) : Except String Json := do
  let id ← request.getObjValAs? String "id"
  let input ← request.getObjValAs? (Array Nat) "envelopeBytes"
  if !input.all (· < 256) then throw "invalid input byte"
  let bytes := ByteArray.mk (input.map UInt8.ofNat)
  let result ← match Envelope.read ⟨bytes, 0, bytes.size⟩ with
    | .error (.version .truncated) => pure [("classification", toJson "version-truncated")]
    | .error (.group .truncated) => pure [("classification", toJson "group-truncated")]
    | .error error => throw s!"unexpected envelope failure: {reprStr error}"
    | .ok (view, next) => pure [
        ("classification", toJson (classification (Supported.bodyFormat view.value))),
        ("originalWord", toJson view.value.version.original.toNat),
        ("groupId", toJson (view.value.groupId.map UInt32.toNat)),
        ("consumed", toJson next.position)]
  pure (Json.mkObj (("id", toJson id) :: result))

def run (args : List String) : IO UInt32 := do
  if !args.isEmpty then
    IO.eprintln "envelope_dispatch_probe takes a JSON array on stdin"
    return 2
  let input ← (← IO.getStdin).readToEnd
  match Json.parse input >>= Json.getArr? >>= (·.mapM observe) with
  | .ok result => IO.println (Json.arr result).compress; return 0
  | .error reason => IO.eprintln reason; return 1

end Tests.WireEnvelopeDispatch

public def main := Tests.WireEnvelopeDispatch.run
