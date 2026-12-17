module

import Zcash.Header.Wire.Exec

namespace Tests.WireHeaderCoupled

open Zcash.Header.Wire

-- Exact serialized header with distinct time and bits words. The zero-length
-- solution is valid at this representation boundary, not a PoW witness.
private def original : ByteArray :=
  ⟨#[4, 0, 0, 0] ++ Array.replicate 96 0 ++
    #[0x78, 0x56, 0x34, 0x12, 0xff, 0xff, 0, 0x1d] ++ Array.replicate 33 0⟩

private def decodedTimeAndBits : Option (Nat × Nat) :=
  match decodeExact ⟨original, 0, 141⟩ with
  | .ok view => some (view.time.toNat, view.nBits.toNat)
  | .error _ => none

set_option maxRecDepth 4096 in
/-- The independent byte fixture distinguishes `nTime` from `nBits` even if
both the grammar and executable codec are changed to swap these fields. -/
theorem fixed_asymmetric_header_words : decodedTimeAndBits = some (305419896, 486604799) := by
  decide

end Tests.WireHeaderCoupled
