module

import Zcash.Transaction.SignatureDigest.V4.Exec

namespace Tests.V4SignatureDigestCoupled

open Zcash.Primitives.Blake2b256
open Zcash.Transaction.SignatureDigest

-- Small views isolate the digest construction from codec and native validity.
-- The process lane separately uses complete original V4 records.
private def emptyVectors : Zcash.Transaction.V4.View :=
  { cursor := ⟨ByteArray.empty, 0, 0⟩
    span := ⟨0, 0⟩
    version := ⟨0x80000004⟩
    groupId := 0x892f2085
    inputs := []
    outputs := []
    lockTime := 1
    expiryStart := 0
    expiryHeight := 2
    balanceStart := 0
    saplingBalance := -7
    spends := []
    saplingOutputs := []
    joinSplits := []
    authorization := none
    bindingSig := none }

-- The two committed bytes are distinct from the first excluded signature byte.
-- The end coordinate deliberately leaves the production 64-byte exclusion intact.
private def observedSpend : List UInt8 :=
  let bytes : ByteArray := ⟨#[0x11, 0x55, 0x56]⟩
  let z := Zcash.Types.Hash32.zero
  let view := { emptyVectors with
    cursor := ⟨bytes, 0, bytes.size⟩
    spends := [⟨⟨0, 66⟩, z, z, z, z⟩] }
  (V4.saplingSpendsMessage view).data.toList

theorem fixed_spend_commitment : observedSpend = [0x11, 0x55] := by decide

private def withShielded : Zcash.Transaction.V4.View :=
  let bytes : ByteArray := ⟨#[0x67, 0x89, 0x9a]⟩
  let z := Zcash.Types.Hash32.zero
  { emptyVectors with
    cursor := ⟨bytes, 0, bytes.size⟩
    spends := [⟨⟨0, 0⟩, z, z, z, z⟩]
    saplingOutputs := [⟨⟨0, 0⟩, z, z, z⟩]
    joinSplits := [⟨⟨0, 0, z, (z, z), (z, z), z, z, (z, z)⟩, ⟨0, 1⟩⟩]
    authorization := some ⟨⟨1, 2⟩, ⟨2, 3⟩⟩ }

private def observedShielded : List Batch.Stage :=
  (V4.componentMessages withShielded ⟨0x76b809bb, 0x82, .noTransparentInput⟩).map (·.1)

theorem fixed_shielded_under_none : observedShielded = [.joinSplits, .saplingSpends, .saplingOutputs] := by decide

private def observedBalance : List UInt8 :=
  let final := V4.finalPrefix emptyVectors ⟨0x76b809bb, 1, .noTransparentInput⟩
    zero zero zero zero zero zero
  (final.extract 208 216).data.toList

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem fixed_signed_balance : observedBalance = [0xf9, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] := by decide

private def observedJoinSplit : List UInt8 :=
  (V4.joinSplitsMessage withShielded).data.toList

theorem fixed_joinsplit_commitment : observedJoinSplit = [0x67, 0x89] := by decide

end Tests.V4SignatureDigestCoupled
