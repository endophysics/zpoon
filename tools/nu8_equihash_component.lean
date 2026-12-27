module

import Zcash.Runtime.NU8Acceptance
meta import Zcash.Runtime.NU8Acceptance

open Lean Zcash Zcash.Encoding.Fields Zcash.Experimental.NU8.Acceptance
open Zcash.Runtime

private def workJSON (w : Primitives.Equihash.WorkBound) : Json := toJson [w.decodedIndices,w.decodedBits,
  w.leafHashes,w.compressions,w.xorBits,w.duplicateComparisons,w.orderComparisons]

private def replyJSON : Header.Reply → Json
  | .result r ok => Json.mkObj [("owner", toJson r.job), ("valid", toJson ok)]
  | .unavailable e => Json.mkObj [("provider", .str e)]
  | .operational e => Json.mkObj [("operational", .str e)]

private def request (j : Json) : Except String Header.Request := do
  let raw ← LegacyIdentity.decodeHex (← j.getObjVal? "raw")
  let off := (j.getObjValAs? Nat "offset").toOption
  let bytes ← match off with
    | none => pure raw
    | some pos => do
      let (v,_) ← (Zcash.Header.Wire.decodePrefix ⟨raw,pos,raw.size⟩).mapError reprStr
      pure (Validation.Historical.BlockProjection.originalHeaderBytes v)
  return ⟨← j.getObjValAs? Nat "job",bytes,← j.getObjValAs? Nat "n",← j.getObjValAs? Nat "k"⟩

private def run (j : Json) : IO Json := do
  let r ← IO.ofExcept (request j)
  let budget := (j.getObjValAs? Nat "budget").toOption
  let opts : Option (List String) := (j.getObjValAs? (List String) "comparison").toOption
  let result := ProtocolEquihash.evaluate r budget
  let tag := match result.result with
    | .error (.framing _) => "framing"
    | .error (.verifier .unsupportedProfile) => "unsupported"
    | .error (.verifier .budget) => "budget"
    | .error (.verifier .fixedHeaderLength) => "fixedWidth"
    | .ok true => "valid"
    | .ok false => "invalid"
  let deadline ← IO.mkRef 1000
  let log ← IO.mkRef []
  let reply ← match opts with
    | none => pure (result.reply r)
    | some cmd => NU8Acceptance.headerExchange .comparison cmd.toArray deadline 42 log r
  return Json.mkObj [("job",toJson r.job),("tag",.str tag),("reply",replyJSON reply),
    ("raw",.str (LegacyIdentity.encodeHex r.raw)),("work",workJSON result.work),
    ("observations",Json.mkObj (← log.get))]

public def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    IO.println (← run (← IO.ofExcept (Json.parse line))).compress
