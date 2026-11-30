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

-- Independent tail bytes at the production post-vector handoff. The ordinary
-- wire cases also exercise these two shapes as complete transactions.
private def saplingTail : ByteArray := ⟨Array.replicate 64 0x4d⟩
private def sproutTail : ByteArray := ⟨Array.replicate 32 0xb1 ++ Array.replicate 64 0xa2⟩

private def authorizations (hasSapling : Bool) (joins : List Unit)
    (bytes : ByteArray) : Option (Bool × Bool) :=
  match readTails hasSapling joins ⟨bytes, 0, bytes.size⟩ with
  | .ok (joinSplit, binding, next) =>
    if next.position = bytes.size then some (joinSplit.isSome, binding.isSome) else none
  | .error _ => none

theorem fixed_independent_binding_authorization :
    (authorizations true [] saplingTail, authorizations false [()] sproutTail) =
      (some (false, true), some (true, false)) := by decide

end Tests.WireV4Coupled
