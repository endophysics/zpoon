module

import Zcash.Block.Supported.Exec
import Zcash.Pools.Sapling.Recovery.Local
meta import Zcash.Block.Supported.Exec
meta import Zcash.Pools.Sapling.Recovery.Local

namespace Tests.SaplingRecoveryV1
open Zcash.Pools.Sapling.Recovery
open Zcash.Primitives.ChaCha20Poly1305 (encryptBytes)

private def recoverOutput (raw : ByteArray) (value : Nat) : IO Unit := do
  let .ok block := Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩
    | throw (IO.userError "expected original block")
  let some (.v4 tx) := block.transactions.head? | throw (IO.userError "expected V4 coinbase")
  let [output] := tx.saplingOutputs | throw (IO.userError "expected one Sapling output")
  let input : Input := ⟨output.cv, output.cmu, output.ephemeralKey,
    output.encCiphertextSpan.extract raw, output.outCiphertextSpan.extract raw⟩
  let expectedRoles := ["ock", "out", "pkd", "shared", "kdf", "note", "gd", "commit", "epk"]
  let .ok (note, ock :: outgoing :: rest) := Local.recover .v1 input
    | throw (IO.userError "original V1 coinbase did not recover")
  unless note.value == value && note.version == 1 && (ock :: outgoing :: rest).map (·.role) == expectedRoles do
    throw (IO.userError "original V1 value, version or trace differs")

  -- A negative control on the original output fields, not a purported block:
  -- keep the same note, commitment and public key, and authenticate both
  -- ciphertexts under the sender data for a different canonical scalar.
  let esk := (number (part outgoing.output 32 32) + 1) % scalarModulus
  let some shared := mulBytes (le 32 (8 * esk)) note.pkd | throw (IO.userError "test key agreement")
  let key := hash256Exec kdfPersonal (shared ++ wire input.ephemeralKey)
  let .ok enc := encryptBytes key (zeros 12) .empty note.plaintext
    | throw (IO.userError "test note encryption")
  let .ok out := encryptBytes ock.output (zeros 12) .empty (note.pkd ++ le 32 esk)
    | throw (IO.userError "test outgoing encryption")
  let malformed := { input with encCiphertext := enc, outCiphertext := out }
  let .error stop := Local.recover .v1 malformed | throw (IO.userError "accepted inconsistent V1 ephemeral key")
  unless stop.stage == .ephemeralKeyMismatch && stop.operation.isNone &&
      stop.calls.map (·.role) == expectedRoles &&
      (stop.calls.find? (·.role == "note")).map (·.output) == some note.plaintext &&
      (stop.calls.find? (·.role == "commit")).map (·.output) == some (wire input.cmu) &&
      (stop.calls.find? (·.role == "epk")).map (·.output) != some (wire input.ephemeralKey) do
    throw (IO.userError "expected authenticated V1 note and commitment followed by ephemeral-key refusal")

end Tests.SaplingRecoveryV1

/-- Exercise the original configured Heartwood H105 and testnet Heartwood coinbases. -/
public def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "expected raw Heartwood coinbase blocks")
  for path in args do
    Tests.SaplingRecoveryV1.recoverOutput (← IO.FS.readBinFile path) 500000000
  IO.println "original V1 recovery accepted; authenticated ephemeral-key mismatch refused"
