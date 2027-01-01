module

public import Zcash.Runtime.Historical.HashMode
public import Zcash.Runtime.LegacyIdentity.Sha256
public import Zcash.Primitives.Sha256.Batch.Concrete

@[expose] public section

namespace Zcash.Runtime.Historical.HashBackend

open Zcash.Primitives.Sha256.Batch

/-- The selected local implementation does not preflight, encode or record a
native envelope. Scheduling and the original request coordinates remain in
the caller, not in the backend. -/
def shaExchange {ε : Type} (error : LegacyIdentity.TransportError → ε)
    (mode : HashMode) (path : String) (trace : IO.Ref (List Lean.Json))
    (requests : List Request) : ExceptT ε IO (List Reply) :=
  match mode with
  | .local => pure (localExchange requests)
  | .native => ExceptT.mk do return (← (LegacyIdentity.exchange path trace requests).run).mapError error

@[simp] theorem shaExchange_local {ε : Type} (error : LegacyIdentity.TransportError → ε)
    (path : String) (trace : IO.Ref (List Lean.Json)) (requests : List Request) :
    (shaExchange error .local path trace requests).run = pure (.ok (localExchange requests)) := rfl

end Zcash.Runtime.Historical.HashBackend
