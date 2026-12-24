module

import Lean.Data.Json
import Zcash.Primitives.Sha256.Exec
import Zcash.Primitives.Sha256.Model
import Zcash.Primitives.Sha256.Batch.Local
import Zcash.Primitives.Sha256.Fips.Impl
import Zcash.Runtime.LegacyIdentity.Sha256

open Lean Zcash.Primitives.Sha256
open Zcash.Runtime.LegacyIdentity (encodeHex decodeHex)

namespace Tests.Sha256Vectors

private def lengths : List Nat := [0, 8, 448, 0x0102030405060708, 2^64 - 8, 2^64, 2^64 + 8]

private def batchControls : Json := Id.run do
  let a := Batch.request 17 (.first .transactions) 4 ⟨#[0, 128, 255]⟩
  let b := Batch.request 17 (.first .transactions) 9 a.input
  let requests := [a, b]
  let replies := Batch.localExchange requests
  let shuffled := replies.reverse
  let wrongOccurrence := replies.map fun reply => { reply with request := a }
  let wrongDigest := replies.map fun reply => { reply with digest := ⟨Array.replicate 32 0⟩ }
  let truthful := fun rs => rs == requests.map (fun r =>
    Batch.Reply.mk r (Zcash.Primitives.Sha256.hash r.input).val)
  let checkOk := fun rs => (Batch.check requests rs).isOk
  return Json.mkObj [
    ("positive", toJson (checkOk replies && truthful replies)),
    ("independent_digest", toJson (replies.all fun reply =>
      encodeHex reply.digest == "5240672d7b51756b829ad0ef8d9468b7a078afa2f410484fd3892dab47becb72")),
    ("shuffled_rejected", toJson (!checkOk shuffled)),
    ("wrong_occurrence_rejected", toJson (!checkOk wrongOccurrence)),
    ("wrong_digest_checked_but_untruthful", toJson (checkOk wrongDigest && !truthful wrongDigest))]

private def observe (value : Json) : Except String Json := do
  let bytes ← decodeHex value
  let h := Zcash.Primitives.Sha256.hash bytes
  let d := double bytes
  let model := Model.hash bytes
  return Json.mkObj [("input", value), ("hash", toJson (encodeHex h.val)),
    ("model", toJson (encodeHex model.val)), ("double", toJson (encodeHex d.val))]

def run : IO Unit := do
  let stdin ← IO.getStdin
  let line ← stdin.getLine
  let result := do
    let values ← (← Json.parse line).getArr?
    let rows ← values.mapM observe
    return Json.mkObj [("rows", toJson rows), ("batch", batchControls),
      ("lengths", toJson (lengths.map fun n => Json.mkObj [
        ("bits", toJson n), ("bytes", toJson (encodeHex ⟨(Fips.Impl.lengthBytes n).toArray⟩))]))]
  match result with
  | .ok value => IO.println value.compress
  | .error error => throw (IO.userError error)

end Tests.Sha256Vectors

public def main : IO Unit := Tests.Sha256Vectors.run
