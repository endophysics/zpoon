module

public import Zcash.Pools.Sapling.Recovery.KeyAgreement
public import Zcash.Pools.Sapling.Recovery.Pedersen

@[expose] public section

namespace Zcash.Pools.Sapling.Recovery

/-- The selected V2 route retains the already local hashes, DiversifyHash and
    commitment. Only authenticated decryption remains external in its plan. -/
def keyPrimitives (p : Primitives) : Primitives :=
  { pedersenPrimitives p with pkd := admitBytes, mul := mulBytes }

/-- Outer `none` is an unowned operation. Inner `none` is an actual refusal
    and must not permit delegation to the provider. -/
def keyAnswer : Operation → Option (Option ByteArray)
  | .Pkd q => some (admitBytes q)
  | .Shared s q | .Epk s q => some (mulBytes s q)
  | _ => none

def recoveryAnswer (op : Operation) : Option (Option ByteArray) :=
  (keyAnswer op).orElse fun _ => localPedersenAnswer op

/-- Check each reached typed call before constructing the next request.
    Observation never supplies a value, including on an owned refusal. -/
def Plan.replayKeysM [Monad m] (observe : Operation → ByteArray → Option ByteArray → m Unit) :
    Plan α → List Call → m (Except Error α)
  | .done a, [] => pure (.ok a)
  | .failed e, _ => pure (.error e)
  | .request op next, c :: cs => do
    if op.Valid ∧ c.role = op.role ∧ c.input = op.input ∧ c.output.size = op.width then
      let accepted ← match recoveryAnswer op with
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

end Zcash.Pools.Sapling.Recovery
