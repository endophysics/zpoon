module

public import Zcash.Pools.Orchard.Recovery.KeyAgreement
public import Zcash.Pools.Orchard.Recovery.Concrete

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery

/-- The selected V3 route also retains the local full hashes. AEAD,
    DiversifyHash and the commitment construction are still interpreted. -/
def keyPrimitives (p : Primitives) : Primitives :=
  { concretePrimitives p with decodePoint := admitBytes, pointMul := mulBytes }

/-- Outer `none` is an unowned operation, not a local refusal. -/
def keyAnswer : Operation → Option (Option ByteArray)
  | .Pkd q => some (admitBytes q)
  | .Shared s q | .Epk s q => some (mulBytes s q)
  | _ => none

/-- Check each reached typed call before constructing the next request. -/
def Plan.replayKeysM [Monad m] (observe : Operation → ByteArray → Option ByteArray → m Unit) :
    Plan α → List Call → m (Except Error α)
  | .done a, [] => pure (.ok a)
  | .failed e, _ => pure (.error e)
  | .request op next, c :: cs => do
    if op.Valid ∧ c.role = op.role ∧ c.input = op.input ∧ c.output.size = op.width then
      let accepted ← match keyAnswer op with
        | some answer => do
          observe op c.output answer
          pure (answer.any (· == c.output))
        | none => pure ((concreteAnswer op).all (· == c.output))
      if accepted then (next c.output).replayKeysM observe cs else pure (.error .transcript)
    else pure (.error .transcript)
  | _, _ => pure (.error .transcript)

def checkKeysM [Monad m] (observe : Operation → ByteArray → Option ByteArray → m Unit)
    (input : Input) (calls : List Call) : m (Except Error Note) :=
  (plan input).replayKeysM observe calls

def checkKeys (input : Input) (calls : List Call) : Except Error Note :=
  checkKeysM (m := Id) (fun _ _ _ => ()) input calls

end Zcash.Pools.Orchard.Recovery
