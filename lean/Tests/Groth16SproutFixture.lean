module

import Zcash.Validation.Historical.JoinSplitPlan.LocalGroth16
import Zcash.Runtime.LegacyIdentity.Sha256
import Zcash.Primitives.Sha256.Exec
meta import Zcash.Validation.Historical.JoinSplitPlan.LocalGroth16
meta import Zcash.Runtime.LegacyIdentity.Sha256
meta import Zcash.Primitives.Sha256.Exec

namespace Tests.Groth16SproutFixture

open Zcash.Primitives Zcash.Primitives.Groth16
open Zcash.Validation.Historical Zcash.Validation.Historical.JoinSplitPlan
open Zcash.Runtime.LegacyIdentity (decodeHex encodeHex)
open Zcash.Encoding.Fields (appendLE)

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def checked [Repr ε] (label : String) (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"{label}: {repr error}")

-- The pinned offline-native adapter's independent Zebra control values, in
-- canonical Fr wire order. The proof and all inputs come from the block below.
private def expected : List String := [
  "7caa777d3a06bb56f59d7f4fbf534c7ce644762673bf9faf28b58e325b976f2b",
  "08a2b69cd36d6b5de64bc3aa84d1a6f5705ec3d549b730fc1638ff81948f590a",
  "aa9f946ed8c6f129af6c19faffd4a4e7cead8d38e3193bf347b773e67fde5804",
  "9ea92a000fbd9f7b8fa016860c8e779b9799a48a4d390612d3c220716aa6fe1d",
  "b3346c3c4aa1572817373b8ed3a0a003284f1d54c0e5b003cbc4577464f0230d",
  "ea99417b7b8cfb5b8064404c0dea15781e3f527bf50567c35d4c405f0a1b8d21",
  "e8994158cbc653accb9c8165e8ddfed9333b80bce098843a07fbd9c45a23bc26",
  "b3ac381a9f39b93024a6dfa3fbdc74f4338e84e2d2ebec07856a6488009e5b00",
  "2656000000000000000003e61fe0000000000000000000000000000000000000"]

private def rejectEquation (label : String) : Except CheckError Unit → IO Unit
  | .error .equation => pure ()
  | actual => throw (IO.userError s!"{label}: expected equation rejection, got {repr actual}")

def run (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "supply Zebra's block-main-0-419-201.txt fixture")
  let raw ← IO.ofExcept (decodeHex (.str (← IO.FS.readFile path).trimAscii.toString))
  let block ← checked "block framing" (Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩)
  let some (Zcash.Transaction.Supported.View.v4 tx) := block.transactions[8]? |
    throw (IO.userError "missing fixture V4 transaction")
  let some auth := tx.authorization | throw (IO.userError "missing fixture transaction key")
  let some view := tx.joinSplits[0]? | throw (IO.userError "missing fixture JoinSplit")
  let description := SproutSource.Description.groth16 view
  let transactionKey := auth.publicKey.extract raw
  let original := view.proofSpan.extract raw
  let inputFor := fun pubkey =>
    let hSig := Blake2b256.hash hSigPersonalization (messageFor pubkey description)
    logicalInputs description hSig
  let input := inputFor transactionKey
  let packed := pack .groth16 input.packingBytes
  let scalars := groth16Scalars packed
  require (encodeHex input.hSig.toWireBytes ==
    "4115b4e72edb5ae99f4b0d54862d96bc39eb0eae4bb430fda073fe04a7c66945") "hSig mismatch"
  require (packed.map (fun n => encodeHex (appendLE .empty 32 n)) == expected) "packing or row-order mismatch"
  require (encodeHex (Sha256.hash sproutKeyBytes).val == keySha256 .groth16) "selected key bytes mismatch"
  let key ← checked "selected key initialization" selectedSproutKey
  checked "original Sprout proof" (checkSproutProof key scalars original)

  let changedKey := transactionKey.set! 0 (transactionKey[0]! ^^^ 1)
  rejectEquation "altered JoinSplit public key" (checkSproutProof key
    (groth16Scalars (pack .groth16 (inputFor changedKey).packingBytes)) original)
  let reordered := { input with mac0 := input.mac1, mac1 := input.mac0 }
  rejectEquation "swapped MAC byte order" (checkSproutProof key
    (groth16Scalars (pack .groth16 reordered.packingBytes)) original)
  match checkSproutProof key scalars (original.push 0) with
  | .error (.proof .proofLength) => pure ()
  | error => throw (IO.userError s!"trailing proof byte: {repr error}")
  let infinityA := (ByteArray.mk (Array.replicate 48 0)).set! 0 0xc0
  match checkSproutProof key scalars (infinityA ++ original.extract 48 192) with
  | .error (.proof .infinity) => pure ()
  | error => throw (IO.userError s!"canonical infinity at proof A: {repr error}")

  -- A different well-formed same-arity key is not selectable in production.
  -- At the generic equation boundary this must still fail with the genuine proof.
  let proof ← checked "original proof decoding" (decodeProof original)
  let changed := { key.key with alpha := key.key.betaG1 }
  let changed ← checked "wrong control key decoding" (decodeKey 10 changed.encode)
  require (!((prepare changed).verify scalars proof)) "different same-arity key accepted"
  IO.println "block 419201, transaction 8, JoinSplit 0: exact Sprout proof accepted; nearby controls rejected"

end Tests.Groth16SproutFixture

public def main (args : List String) : IO Unit := Tests.Groth16SproutFixture.run args
