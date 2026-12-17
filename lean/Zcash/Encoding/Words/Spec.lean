module

public import Zcash.Encoding.Fields.Spec
public import Zcash.Types

@[expose] public section

namespace Zcash.Encoding.Words

open Zcash.Encoding.Fields Zcash.Types

/-- The raw four-byte unsigned field relation for a `UInt32`. The witness is
the direct little-endian integer, before construction of the bounded value. -/
def UInt32WireSpec (cursor : Cursor) (value : UInt32) (next : Cursor) : Prop :=
  ∃ raw, LESpec 4 cursor raw next ∧ value = UInt32.ofNat raw

/-- The raw 32-byte little-endian identity relation. The numeric witness avoids
any display-hex convention and preserves the direct wire representation. -/
def Hash32WireSpec (cursor : Cursor) (hash : Hash32) (next : Cursor) : Prop :=
  ∃ value, LESpec 32 cursor value next ∧ hash = BitVec.ofNat 256 value

end Zcash.Encoding.Words
