module

import Zcash.Encoding.Fields.Exec

namespace Tests.WireEndianCoupled

open Zcash.Encoding.Fields

private def cursor : Cursor := ⟨⟨#[0xa5, 0x12, 0x34, 0x5a]⟩, 1, 3⟩

private def readValue : Option Nat :=
  match readLE 2 cursor with
  | .ok (value, _) => some value
  | .error _ => none

/-- The selected two bytes are little-endian `0x3412`, not `0x1234`.
This fixes both statement endpoints independently of their refinement theorem. -/
theorem fixed_little_endian :
    LESpec 2 cursor 0x3412 (cursor.advance 2) ∧
      readValue = some 0x3412 := by
  unfold LESpec Cursor.Consumes Cursor.Valid
  decide

end Tests.WireEndianCoupled
