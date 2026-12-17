module

import Zcash.Transaction.SignatureDigest.V3.Exec

namespace Tests.V3SignatureDigestCoupled

open Zcash.Primitives.Blake2b256
open Zcash.Transaction.SignatureDigest (Context)
open Zcash.Transaction.SignatureDigest.V3

private def emptyVectors : Zcash.Transaction.V3.View :=
  { cursor := ⟨ByteArray.empty, 0, 0⟩
    span := ⟨0, 0⟩
    version := ⟨0x80000003⟩
    groupId := 0x03c48270
    inputs := []
    outputs := []
    lockTime := 0
    expiryStart := 0
    expiryHeight := 0
    joinSplits := []
    authorization := none }

-- The final serializer must retain both the high bit and the unused mode bit.
-- The concrete process lane also checks the position in the full message.
private def observedRawWord : List UInt8 :=
  let word : UInt32 := 0x80000041
  let encoded := appendRawHashType ByteArray.empty word
  encoded.data.toList

theorem fixed_full_raw_word : observedRawWord = [0x41, 0, 0, 0x80] := by decide

private def observedEnabledEmpty : List (Batch.Stage × Nat) :=
  (componentMessages emptyVectors ⟨0x5ba81b19, 1, .noTransparentInput⟩).map
    fun (stage, _, input) => (stage, input.size)

theorem fixed_enabled_empty :
    observedEnabledEmpty = [(.prevouts, 0), (.sequence, 0), (.outputs, 0)] := by decide

-- Isolate selection from the wire grammar: a tiny view with distinct
-- description, public-key and signature slices. The native lane separately
-- exercises full-size original BCTV14 records through the exact decoder.
private def observedJoinSplitKey : List UInt8 :=
  let bytes : ByteArray := ⟨#[0x19, 0xb7, 0xcd]⟩
  let description : Zcash.Pools.Sprout.Wire.View :=
    ⟨⟨0, 1⟩, 0, 0, 0, (0, 0), (0, 0), 0, 0, (0, 0)⟩
  let view := { emptyVectors with
    cursor := ⟨bytes, 0, bytes.size⟩
    joinSplits := [description]
    authorization := some ⟨⟨1, 2⟩, ⟨2, 3⟩⟩ }
  (joinSplitsMessage view).data.toList

theorem fixed_joinsplit_key : observedJoinSplitKey = [0x19, 0xb7] := by decide

end Tests.V3SignatureDigestCoupled
