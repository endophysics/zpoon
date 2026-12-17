module

public import Zcash.Primitives.Historical
public import Zcash.Validation.Historical.Types

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Primitives.Historical

/-- The validation integration layer derives the next native context from the
retained parent state. Primitive interfaces consume this projection only. -/
def nextNativeContext (raw : ByteArray) (before : State) (block : Block) (era : Era) : NativeBlockContext :=
  { raw, block, profile := before.profile, era, height := before.height + 1, parent := before.tip }

/-- Genesis has no retained parent state, so its context is constructed at the
validation integration boundary from the selected profile. -/
def genesisNativeContext (raw : ByteArray) (profile : Profile) (block : Block) : NativeBlockContext :=
  { raw, block, profile, era := .sprout, height := 0, parent := Hash32.zero }

end Zcash.Validation.Historical
