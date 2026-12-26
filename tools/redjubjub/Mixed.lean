module

import Zcash.Validation.Historical.RedJubjub.Route
import Zcash.Runtime.Historical.Protocol
import Zcash.Runtime.LegacyIdentity.Sha256
import Zcash.Primitives.Sha256.Exec
meta import Zcash.Validation.Historical.RedJubjub.Route
meta import Zcash.Runtime.Historical.Protocol
meta import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Primitives.Sha256.Exec

open Lean Zcash.Primitives Zcash.Primitives.Historical Zcash.Runtime.Historical
open Zcash.Validation.Historical Zcash.Validation.Historical.RedJubjub

/-- Compare first-stage decisions, not whole-block validity. A deliberately
positive adapter report follows the altered public signature bytes exactly.
These reports are never accepted as genuine native observations. -/
private def observe (frame : Json) : Except String Json := do
  let source ← frame.getObjVal? "request"
  let id ← source.getObjValAs? String "id"
  let raw ← Zcash.Runtime.LegacyIdentity.decodeHex (← source.getObjVal? "sourceHex")
  let projection ← (MixedBlockProjection.decodeExact Sha256.hash Blake2b256.hash ⟨raw,0,raw.size⟩).mapError
    (fun _ => "mixed projection")
  let rows ← (Protocol.decodeFinalizeFrame (← frame.getObjVal? "finalize").compress).mapError
    (fun _ => "receipt decoding")
  let [r] := rows.filter (·.job.kind == .sapling) | throw "expected one candidate Sapling item"
  let some item := SaplingAuthorization.select projection r.job | throw "source association"
  let fields ← (RedJubjub.build item).mapError (fun _ => "source fields")
  let plan := fields.val
  let comparison := r.ok && decide (r.saplingAuthorization = some (plan.batch item))
  let spends := (checkSpends item.transaction.bytes plan.message 0 plan.spends item.component.spendAuthSigs).isOk
  let binding := fun key => Zcash.Primitives.RedJubjub.verifyPoint group.randomnessBase key
    plan.message.val item.bindingSignature
  let decision := (checkBundle item r).isOk
  return Json.mkObj [
    ("id", toJson id), ("original", toJson decision), ("compared", toJson comparison),
    ("omitBinding", toJson (comparison && spends)), ("ignoreLocal", toJson comparison),
    ("constantKey", toJson (comparison && spends && binding group.identity)),
    ("binding", toJson (binding plan.bindingKey))]

public def main : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    let result ← IO.ofExcept (Json.parse line >>= observe)
    IO.println result.compress
