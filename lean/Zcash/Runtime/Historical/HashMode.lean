module

@[expose] public section

namespace Zcash.Runtime.Historical

/-- The selected SHA implementation for legacy preparation. Local profiles
also select concrete BLAKE and history hashing; legacy BLAKE-only controls
retain the native SHA backend. -/
inductive HashMode where
  | native
  | local
  deriving DecidableEq, BEq

def HashMode.name : HashMode → String
  | .native => "native"
  | .local => "local"

end Zcash.Runtime.Historical
