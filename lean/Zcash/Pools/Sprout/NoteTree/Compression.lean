module

public import Zcash.Types
public import Zcash.Primitives.Sha256.Fips.Fast

@[expose] public section

namespace Zcash.Pools.Sprout.NoteTree

open Zcash.Types Zcash.Primitives.Sha256.Fips

/-- The only compression block is the raw left child followed by the raw right
child. Neither child is serialized as display hex. -/
def compressionInput (left right : Hash32) : ByteArray :=
  Hash32.appendWireBytes (Hash32.appendWireBytes (ByteArray.emptyWithCapacity 64) left) right

/-- A fresh FIPS IV for each node; the compression includes feed-forward.
There is no SHA padding, final message hash or level personalization. -/
def compress (left right : Hash32) : Hash32 :=
  let state := Fast.compress Fast.H0 (Fast.wordsAt (compressionInput left right) 0)
  Hash32.ofWireBytes32 (Fast.squeeze state) (Fast.size_squeeze state)

end Zcash.Pools.Sprout.NoteTree
