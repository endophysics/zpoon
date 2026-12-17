module

import Zcash.Runtime.SignatureDigest.Blake2b
import Zcash.Validation.Historical.MixedBlockProjectionExec
meta import Zcash.Runtime.SignatureDigest.Blake2b
meta import Zcash.Validation.Historical.MixedBlockProjectionExec

open Lean Zcash.Encoding.Fields Zcash.Validation.Historical.MixedBlockProjection

private abbrev Digest := Zcash.Primitives.Sha256.Digest

private def decodeDigest (bytes : ByteArray) : Except String Digest :=
  if width : bytes.size = 32 then .ok ⟨bytes, width⟩ else .error "expected a 32-byte digest"

private def outsideWitness : Digest :=
  ⟨⟨Array.replicate 32 0⟩, by simp only [ByteArray.size, Array.size_replicate]⟩

-- The supplied finite interpretations cover exactly the selected transaction's
-- primitive messages. The runner checks the actual roles against frozen values.
private def observe (input : Json) : Except String Json := do
  let bytes ← Zcash.Runtime.LegacyIdentity.decodeHex (← input.getObjVal? "sourceHex")
  let beginAt ← (← input.getObjVal? "start").getNat?
  let endAt ← (← input.getObjVal? "limit").getNat?
  let plan ← (planExact ⟨bytes, beginAt, endAt⟩).mapError fun _ => "exact mixed planning failed"
  let [.v6 view admission] := plan.transactions | throw "expected exactly one planned V6"
  let shaRows ← (← input.getObjVal? "sha").getArr?
  let shaRows ← shaRows.mapM fun row => do
    let message ← Zcash.Runtime.LegacyIdentity.decodeHex (← row.getObjVal? "input")
    let digest ← decodeDigest (← Zcash.Runtime.LegacyIdentity.decodeHex (← row.getObjVal? "digest"))
    pure (message, digest)
  let blakeRows ← (← input.getObjVal? "blake").getArr?
  let blakeRows ← blakeRows.mapM fun row => do
    let reply ← Zcash.Runtime.SignatureDigest.parseReply row
    let digest ← decodeDigest reply.digest
    pure (reply.request, digest)
  let sha : Zcash.Primitives.Sha256.Interpretation := fun message =>
    ((shaRows.find? fun row => row.1 == message).map Prod.snd).getD outsideWitness
  let blake : Zcash.Primitives.Blake2b256.Interpretation := fun person message =>
    ((blakeRows.find? fun row => row.1.personalization.val == person.val && row.1.input == message).map
      Prod.snd).getD outsideWitness
  let transaction := projectTransaction sha blake 0 (.v6 view admission)
  pure (Json.mkObj [
    ("ordinal", toJson (0 : Nat)), ("span", toJson #[view.span.start, view.span.stop]),
    ("version", toJson transaction.version), ("txid", toJson transaction.hash.displayHex),
    ("authDigest", toJson (transaction.authDigest.map (·.displayHex)))])

public def main : IO Unit := do
  let stdin ← IO.getStdin
  match Json.parse (← stdin.getLine) >>= observe with
  | .error reason => throw (IO.userError reason)
  | .ok row => IO.println row.compress
