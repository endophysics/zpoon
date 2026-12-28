module

public import Zcash.Validation.Historical.SproutConstruction
public import Zcash.Pools.Sprout.NoteTree

@[expose] public section

namespace Zcash.Validation.Historical.ConcreteSprout

open Zcash.Pools.Sprout.NoteTree

/-- Read the profile's actual empty cache with the local codec. Neither an
imported parent snapshot nor a native Sprout reply specifies the empty root. -/
def checkProfile (profile : Zcash.Network.Historical.Profile) : Bool :=
  let genesis := profile.consensus.genesis
  emptyMatches genesis.emptySproutRoot genesis.emptySproutFrontier

/-- An erased equation binds the executable result to this exact mixed scope.
There is no way to supply a provider-created current tree or trace in its place. -/
structure Ready (scope : MixedBlockValidation.Prepared) where
  result : SproutConstruction.Result
  construction : SproutConstruction.plan scope = .ok result

def prepare (scope : MixedBlockValidation.Prepared) : Except SproutConstruction.Error (Ready scope) :=
  match h : SproutConstruction.plan scope with
  | .error e => .error e
  | .ok result => .ok ⟨result, h⟩

end Zcash.Validation.Historical.ConcreteSprout
