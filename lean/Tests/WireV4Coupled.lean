module
import all Zcash.Transaction.V4.Exec

import Zcash.Pools.Sapling
import Zcash.Transaction.V4.Exec

namespace Tests.WireV4Coupled

open Zcash.Transaction.V4

-- Literal version/group, two empty transparent vectors, lock time, and expiry.
private def throughExpiry : ByteArray :=
  ⟨#[4, 0, 0, 0x80, 0x85, 0x20, 0x2f, 0x89, 0, 0, 0x34, 0x12, 0, 0, 0x78, 0x56, 0, 0]⟩

-- Eight independently spelled signed balance bytes, then three zero counts.
private def observedBalance : Option (Int × Bool) :=
  let bytes := throughExpiry ++ ⟨#[0xff, 0xfd, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0, 0, 0]⟩
  match decodeExact ⟨bytes, 0, bytes.size⟩ with
  | .ok view => some (view.saplingBalance, Zcash.Pools.Sapling.validBalance 2100000000000000
      view.saplingBalance [] [])
  | .error _ => none

theorem fixed_empty_sapling_signed_balance : observedBalance = some (-513, false) := by decide

-- These complete serializations are authored directly from the ordered V4
-- grammar, rather than from the production writer.  They reach the `readBody`
-- handoff as well as the tail helper.
private def completeSaplingOnly : ByteArray :=
  let bytes := ByteArray.mk (Array.replicate 477 0)
  let bytes := bytes.set! 0 4
  let bytes := bytes.set! 3 0x80
  let bytes := bytes.set! 4 0x85
  let bytes := bytes.set! 5 0x20
  let bytes := bytes.set! 6 0x2f
  let bytes := bytes.set! 7 0x89
  let bytes := bytes.set! 10 0x34
  let bytes := bytes.set! 11 0x12
  let bytes := bytes.set! 14 0x78
  let bytes := bytes.set! 15 0x56
  bytes.set! 26 1

private def completeJoinSplitOnly : ByteArray :=
  let bytes := ByteArray.mk (Array.replicate 1823 0)
  let bytes := bytes.set! 0 4
  let bytes := bytes.set! 3 0x80
  let bytes := bytes.set! 4 0x85
  let bytes := bytes.set! 5 0x20
  let bytes := bytes.set! 6 0x2f
  let bytes := bytes.set! 7 0x89
  let bytes := bytes.set! 10 0x34
  let bytes := bytes.set! 11 0x12
  let bytes := bytes.set! 14 0x78
  let bytes := bytes.set! 15 0x56
  bytes.set! 28 1

private def completeSaplingAuthorization : Bool :=
  match decodeExact ⟨completeSaplingOnly, 0, completeSaplingOnly.size⟩ with
  | .ok sapling =>
    sapling.spends.length == 1 && sapling.saplingOutputs.length == 0 &&
      sapling.joinSplits.length == 0 && !sapling.authorization.isSome && sapling.bindingSig.isSome &&
      sapling.span.stop == completeSaplingOnly.size
  | .error _ => false

private def completeJoinSplitAuthorization : Bool :=
  match decodeExact ⟨completeJoinSplitOnly, 0, completeJoinSplitOnly.size⟩ with
  | .ok joinSplit =>
    joinSplit.spends.length == 0 && joinSplit.saplingOutputs.length == 0 &&
      joinSplit.joinSplits.length == 1 && joinSplit.authorization.isSome && !joinSplit.bindingSig.isSome &&
      joinSplit.span.stop == completeJoinSplitOnly.size
  | .error _ => false

set_option maxRecDepth 10000 in
theorem fixed_independent_binding_authorization :
    completeSaplingAuthorization = true ∧ completeJoinSplitAuthorization = true := by decide

end Tests.WireV4Coupled
