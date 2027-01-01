module

import Zcash.Pools.Orchard.Recovery.V2Proofs
meta import Zcash.Pools.Orchard.Recovery.V2

namespace Tests.OrchardRecoveryV2

open Zcash.Pools.Orchard.Recovery Zcash.Primitives Zcash.Types

private def rho : Hash32 := 0
private def diversifier : ByteArray := ⟨#[0x82, 9, 0x15, 7, 0, 0, 6, 1, 0, 0, 0xf0]⟩
private def value : Nat := 0xfedcba9876543210
private def memo : ByteArray := ⟨(List.range 512).toArray.map fun i => UInt8.ofNat (i + i / 256)⟩
private def recipientPoint : ByteArray := Pallas.encode Pallas.spendBase

private def expand (seed domain : ByteArray) : Nat :=
  number (Blake2b512.hash ⟨"Zcash_ExpandSeed".toUTF8, by decide⟩ (seed ++ domain)).val

/-- Synthetic authenticated encryption material, not an authorized Action or
    a historical block. Build ciphertext independently of the recovery plan;
    select the randomness separately from the byte actually encrypted. -/
private def fixture (lead seedByte : UInt8) (useHRcm : Bool) (wrongEpk := false) :
    Option (Input × ByteArray) := do
  let rseed : ByteArray := ⟨Array.replicate 32 seedByte⟩
  let valueBytes := le 8 value
  let plaintext := ⟨#[lead]⟩ ++ diversifier ++ valueBytes ++ rseed ++ memo
  let rhoBytes := wire rho
  let esk := le 32 (expand rseed (⟨#[0x04]⟩ ++ rhoBytes) % scalarModulus)
  let psi := le 32 (expand rseed (⟨#[0x09]⟩ ++ rhoBytes) % baseModulus)
  let gd ← diversifyBytes diversifier
  let secret ← mulBytes esk recipientPoint
  let derivedEpk ← mulBytes esk gd
  let publicKey := if wrongEpk then Pallas.encode Pallas.randomnessBase else derivedEpk
  let epk ← Hash32.ofWireBytes publicKey
  let rcmDomain := if useHRcm then ⟨#[0x0b]⟩ ++ gd ++ recipientPoint ++ valueBytes ++ rhoBytes ++ psi
    else ⟨#[0x05]⟩ ++ rhoBytes
  let rcm := le 32 (expand rseed rcmDomain % scalarModulus)
  let cmxBytes ← (noteCommitBytes rcm gd recipientPoint valueBytes rhoBytes psi).toOption.join
  let cmx ← Hash32.ofWireBytes cmxBytes
  -- A canonical identity cv is permitted. It is still part of the OCK input.
  let ock := (Blake2b256.hash ⟨"Zcash_Orchardock".toUTF8, by decide⟩
    (zeros 64 ++ cmxBytes ++ publicKey)).val
  let key := (Blake2b256.hash ⟨"Zcash_OrchardKDF".toUTF8, by decide⟩ (secret ++ publicKey)).val
  let enc ← (ChaCha20Poly1305.encryptBytes key (zeros 12) .empty plaintext).toOption
  let out ← (ChaCha20Poly1305.encryptBytes ock (zeros 12) .empty (recipientPoint ++ esk)).toOption
  return (⟨0, rho, 0, cmx, epk, enc, out⟩, plaintext)

private def require (condition : Bool) (label : String) : IO Unit :=
  unless condition do throw (IO.userError label)

private def useFixture (lead seedByte : UInt8) (useHRcm : Bool) (wrongEpk := false) : IO (Input × ByteArray) :=
  match fixture lead seedByte useHRcm wrongEpk with
  | some result => pure result
  | none => throw (IO.userError "could not build Orchard recovery fixture")

private def failure (result : Except LocalExec.Stop (Note × List Call))
    (stage : Error) (role : Option String := none) : Bool :=
  match result with
  | .ok _ => false
  | .error stop => stop.stage == stage && stop.operation == role

#eval show IO Unit from do
  let (v2, plain2) ← useFixture 2 7 false
  let .ok (note, _) := V2.recover v2 | throw (IO.userError "V2 recovery failed")
  let output := note.project 3
  require (note.plaintext == plain2 && note.memo == memo && output.outputIndex == 3 &&
    output.plaintextVersion == 2 && output.value == Int.ofNat value &&
    output.recipient == diversifier ++ recipientPoint) "V2 full note or projection changed"
  require (failure (LocalExec.recover v2) .plaintextVersion) "V3 accepted an Orchard V2 note"

  let (v3, plain3) ← useFixture 3 19 true
  let .ok (note, _) := LocalExec.recover v3 | throw (IO.userError "existing V3 recovery failed")
  require (note.plaintext == plain3 && note.pkd == recipientPoint) "existing V3 result changed"
  require (failure (V2.recover v3) .plaintextVersion) "V2 accepted an Ironwood V3 note"

  let (wrongRcm, _) ← useFixture 2 23 true
  require (failure (V2.recover wrongRcm) .commitmentMismatch) "V2 accepted an authenticated HRcm note"
  let (wrongEpk, _) ← useFixture 2 31 false true
  require (failure (V2.recover wrongEpk) .ephemeralKeyMismatch) "V2 accepted an authenticated wrong ephemeral key"

  let corrupted := v2.encCiphertext.set! 579 (v2.encCiphertext[579]! ^^^ 1)
  require (failure (V2.recover { v2 with encCiphertext := corrupted }) .authenticationFailure (some "note"))
    "V2 accepted a corrupt note authentication tag"
  require (failure (V2.recover { v2 with nullifier := BitVec.ofNat 256 baseModulus }) .exceptional)
    "noncanonical rho reached decryption"

end Tests.OrchardRecoveryV2
