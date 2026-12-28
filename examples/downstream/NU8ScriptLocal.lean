module

import Zcash.Experimental.NU8.Acceptance.ScriptLocalSource
meta import Zcash.Validation.Historical.ScriptHashes
meta import Zcash.Validation.Historical.ScriptEcdsa

open Zcash.Experimental.NU8.Acceptance.ScriptLocal
open Zcash.Experimental.NU8.Authorization.ScriptLocal
open Zcash.Pools.Transparent.Script hiding Mode
open Zcash.Validation.Historical

/-- Read the actual negative trial and the raw message selected for this input;
a false result can occur on a successful script path. -/
example {foreign j i x row s v bundle input record trial digest} {n : Nat}
    (source : V7Input (Mode.combined.primitives foreign) j i x row s v bundle input record (.ok ()))
    (hit : record.events[n]? = some (VM.Event.verify trial digest false)) :
    digest = record.input.message.val ∧
      ¬ ScriptEcdsa.Valid trial.candidate.key trial.der record.input.message.val := by
  obtain ⟨same,_,_,negative,_⟩ := source.verification (by decide) hit
  exact ⟨same,negative.mp rfl⟩

/-- A reached older-format signature in a mixed candidate reads its own
hash-type, original transaction and typed spent vector, not the V7 message. -/
example {foreign job record trial digest} {n : Nat}
    (source : OldInput (Mode.combined.primitives foreign) job record (.ok ()))
    (hit : record.events[n]? = some (VM.Event.verify trial digest true)) :
    ScriptDigest.DigestSpec Zcash.Primitives.Blake2b256.Model.hash
      (Mode.combined.primitives foreign) job.signing job.previous job.input trial digest ∧
      ScriptEcdsa.Valid trial.candidate.key trial.der digest :=
  let result := source.verification (by decide) hit
  ⟨result.1, result.2.1.mp rfl⟩

/-- Bounds are obtained from the executed VM operand, not from an extra
precondition or from the displayed hexadecimal string. -/
example {foreign j i x row s v bundle input record site bytes output result} {n : Nat}
    (source : V7Input (Mode.combined.primitives foreign) j i x row s v bundle input record result)
    (hit : record.events[n]? = some (VM.Event.hash site .hash160 bytes output)) :
    output = ScriptHashes.model .hash160 bytes ∧ bytes.size ≤ 520 :=
  let readback := source.hash (by decide) hit
  ⟨readback.1, readback.2.1⟩

private def hex (input : ByteArray) : String :=
  let digit := fun (n : Nat) => Char.ofNat (if n < 10 then 48 + n else 87 + n)
  String.ofList (input.data.toList.flatMap fun b => [digit (b.toNat / 16), digit (b.toNat % 16)])

public def main : IO Unit := do
  let vectors : List (VM.Algorithm × String) := [
    (.ripemd160, "9c1185a5c5e9fc54612808977ee8f548b2258d31"),
    (.sha1, "da39a3ee5e6b4b0d3255bfef95601890afd80709"),
    (.sha256, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
    (.hash160, "b472a266d0bd89c13706a4132ccfb16f7c3b9fcb"),
    (.hash256, "5df6e0e2761359d30a8275058e299fcc0381534545f55cf43e41983f5d4c9456")]
  for (op, expected) in vectors do
    let actual := hex (ScriptHashes.hash op .empty).val
    unless actual == expected do throw (IO.userError s!"Script hash: expected {expected}, got {actual}")
  -- The fixed mainline ScriptEcdsaExample fixture; no signer is invoked.
  let key : ByteArray := ⟨#[0x02, 0x79, 0xbe, 0x66, 0x7e, 0xf9, 0xdc, 0xbb, 0xac, 0x55, 0xa0,
    0x62, 0x95, 0xce, 0x87, 0x0b, 0x07, 0x02, 0x9b, 0xfc, 0xdb, 0x2d, 0xce, 0x28, 0xd9, 0x59,
    0xf2, 0x81, 0x5b, 0x16, 0xf8, 0x17, 0x98]⟩
  let der : ByteArray := ⟨#[0x30, 0x44, 0x02, 0x20, 0x09, 0x08, 0x10, 0x3d, 0x02, 0xf1, 0x87,
    0x02, 0x06, 0xcb, 0x87, 0xe0, 0x64, 0xb7, 0x7c, 0x2b, 0x14, 0x9d, 0x29, 0xd7, 0xa2, 0x59,
    0xa4, 0xb0, 0x80, 0x6a, 0x5c, 0x65, 0x87, 0x13, 0x2c, 0xd2, 0x02, 0x20, 0x06, 0x9c, 0x3a,
    0x53, 0xa5, 0xb7, 0xf8, 0xd0, 0xce, 0x7f, 0x16, 0xb5, 0xd1, 0x05, 0x1e, 0xcd, 0xac, 0x70,
    0xe5, 0xf4, 0xe3, 0x6a, 0x15, 0x7e, 0x89, 0x3d, 0x6a, 0xdd, 0x2c, 0x85, 0x42, 0xfa]⟩
  let digest : ByteArray := ⟨#[0x03, 0x0a, 0x11, 0x18, 0x1f, 0x26, 0x2d, 0x34, 0x3b, 0x42, 0x49,
    0x50, 0x57, 0x5e, 0x65, 0x6c, 0x73, 0x7a, 0x81, 0x88, 0x8f, 0x96, 0x9d, 0xa4, 0xab, 0xb2,
    0xb9, 0xc0, 0xc7, 0xce, 0xd5, 0xdc]⟩
  unless ScriptEcdsa.verify key der digest do throw (IO.userError "known ECDSA fixture was rejected")
  if ScriptEcdsa.verify key der (digest.set! 0 0) || ScriptEcdsa.verify key der .empty then
    throw (IO.userError "wrong message or empty digest was accepted")
  IO.println "ok: five raw Script hashes; ECDSA positive and negative"
