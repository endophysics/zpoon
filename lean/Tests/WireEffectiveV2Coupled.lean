module

import Zcash.Transaction.EffectiveV2.Exec

namespace Tests.WireEffectiveV2Coupled

open Zcash.Transaction.EffectiveV2

-- Independently fixed: version 2, empty transparent vectors, lockTime zero,
-- zero JoinSplits, and no bytes after the JoinSplit count.
private def emptyJoinSplits : ByteArray :=
  ByteArray.mk #[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def endsAfterZeroCount : Bool :=
  match decodeExact ⟨emptyJoinSplits, 0, emptyJoinSplits.size⟩ with
  | .ok view => view.span.stop == 11 && view.authorization.isNone
  | .error _ => false

theorem fixed_zero_count_endpoint : endsAfterZeroCount = true := by decide

end Tests.WireEffectiveV2Coupled
