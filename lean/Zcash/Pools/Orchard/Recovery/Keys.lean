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

def Operation.residual : Operation → Bool
  | .Out .. | .Note .. | .Gd .. | .Commit .. => true
  | _ => false

abbrev Answers := Operation → Option (Option ByteArray)

/-- Selection cannot replace local hash, recipient or multiplication checks.
    In particular `some none` is an owned refusal, not delegation. -/
def selectedAnswer (more : Answers) (op : Operation) : Option (Option ByteArray) :=
  if op.residual then more op else keyAnswer op

/-- Check each reached typed call before constructing the next request. -/
def Plan.replayKeysM [Monad m] (observe : Operation → ByteArray → Option ByteArray → m Unit)
    (program : Plan α) (calls : List Call) (more : Answers := fun _ => none) : m (Except Error α) :=
  match program, calls with
  | .done a, [] => pure (.ok a)
  | .failed e, _ => pure (.error e)
  | .request op next, c :: cs => do
    if op.Valid ∧ c.role = op.role ∧ c.input = op.input ∧ c.output.size = op.width then
      let accepted ← match selectedAnswer more op with
        | some answer => do
          observe op c.output answer
          pure (answer.any (· == c.output))
        | none => pure ((concreteAnswer op).all (· == c.output))
      if accepted then (next c.output).replayKeysM observe cs more else pure (.error .transcript)
    else pure (.error .transcript)
  | _, _ => pure (.error .transcript)

def checkKeysM [Monad m] (observe : Operation → ByteArray → Option ByteArray → m Unit)
    (input : Input) (calls : List Call) (more : Answers := fun _ => none) : m (Except Error Note) :=
  (plan input).replayKeysM observe calls more

def checkKeys (input : Input) (calls : List Call) (more : Answers := fun _ => none) : Except Error Note :=
  checkKeysM (m := Id) (fun _ _ _ => ()) input calls more

end Zcash.Pools.Orchard.Recovery
