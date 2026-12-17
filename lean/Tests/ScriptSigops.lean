module

import Zcash.Pools.Transparent.Script.Exec
import Zcash.Runtime.LegacyIdentity.Sha256
import Zcash.Runtime.Historical.Protocol
import Zcash.Validation.Historical.SigopsExec
import Zcash.Transaction.V1.Exec
meta import Zcash.Pools.Transparent.Script.Exec
meta import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Runtime.Historical.Protocol
meta import Zcash.Validation.Historical.SigopsExec
meta import Zcash.Transaction.V1.Exec

open Lean Zcash.Pools.Transparent.Script

private def observe (input : Json) : Except String Json := do
  let script ← Zcash.Runtime.LegacyIdentity.decodeHex (← input.getObjVal? "script")
  let lock ← Zcash.Runtime.LegacyIdentity.decodeHex (← input.getObjVal? "lock")
  let result := scan script
  let instructions := result.instructions.map fun inst =>
    Json.mkObj [("opcode", toJson inst.opcode), ("start", toJson inst.start),
      ("stop", toJson inst.stop), ("payloadStart", toJson inst.payloadStart),
      ("payloadStop", toJson inst.payloadStop)]
  let redeem := match p2sh script lock with
    | none => Json.null
    | some r => Json.mkObj [("start", toJson r.start), ("stop", toJson r.stop),
        ("count", toJson r.count)]
  pure <| Json.mkObj [("id", ← input.getObjVal? "id"),
    ("instructions", toJson instructions), ("cursor", toJson result.cursor),
    ("complete", toJson result.complete), ("legacy", toJson (count .legacy script)),
    ("accurate", toJson (count .accurate script)), ("redeem", redeem)]

/-- Exercise the historical reader, not a second receipt or number parser.
No claim of completion or Script validity follows from decoding a frame. -/
private def receiptWire (line : String) : Json :=
  match Zcash.Runtime.Historical.Protocol.decodeFinalizeFrame line with
  | .error (.malformed reason) => Json.mkObj [("malformed", toJson reason)]
  | .ok receipts =>
    let rows := receipts.map fun receipt =>
      let code := match receipt.code with
        | .ok => "ok"
        | .script => "script"
        | _ => "other"
      let jobs := Zcash.Runtime.Historical.Protocol.encodeJobs [receipt.job]
      Json.mkObj <| [("job", (jobs.getArrVal? 0).toOption.getD .null),
        ("ok", toJson receipt.ok), ("code", toJson code), ("sigops", toJson receipt.sigops)] ++
        match receipt.history with
        | none => []
        | some h => [("leafCount", toJson h.leafCount)]
    Json.mkObj [("receipts", toJson rows)]

/-- Feed the actual successful Script receipt to the same per-role check as
the mixed consumer. No header or whole-block acceptance is synthesized. -/
private def legacyRole (input : Json) : Except String Json := do
  let raw ← Zcash.Runtime.LegacyIdentity.decodeHex (← input.getObjVal? "transaction")
  let .ok view := Zcash.Transaction.V1.decodeExact ⟨raw, 0, raw.size⟩
    | throw "expected a complete V1 transaction"
  let frame ← input.getObjVal? "finalize"
  let .ok [receipt] := Zcash.Runtime.Historical.Protocol.decodeFinalizeFrame frame.compress
    | throw "expected one legacy receipt"
  unless receipt.ok && receipt.code == .ok && receipt.job.kind == .scripts do
    throw "expected a successful Script receipt"
  let ordinal ← (← input.getObjVal? "ordinal").getNat?
  let row := Zcash.Validation.Historical.Sigops.transaction raw ordinal (.legacy (.v1 view))
    receipt.job.previousOutputs
  let agrees := Zcash.Validation.Historical.Sigops.checkRows [row] [receipt]
  pure <| Json.mkObj [("additional", toJson row.additional), ("agrees", toJson agrees)]

public def main (args : List String) : IO Unit := do
  let stdin ← IO.getStdin
  if args == ["--receipt-wire"] then
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      IO.println (receiptWire line).compress
    return
  if args == ["--legacy-role"] then
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      match Json.parse line >>= legacyRole with
      | .error reason => throw (IO.userError reason)
      | .ok row => IO.println row.compress
    return
  unless args.isEmpty do throw (IO.userError "expected no arguments, --receipt-wire or --legacy-role")
  let input ← stdin.readToEnd
  match Json.parse input >>= Json.getArr? >>= fun rows => rows.mapM observe with
  | .error reason => throw (IO.userError reason)
  | .ok rows => IO.println (toJson rows).compress
