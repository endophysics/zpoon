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

def Operation.decryption : Operation → Bool
  | .Out .. | .Note .. => true
  | _ => false

abbrev Answers := Operation → Option (Option ByteArray)

/-- Only the previously external sites can be selected. An owned `none`
    remains an answer and does not fall through to a supplied plaintext. -/
def selectedAnswer (more : Answers) (op : Operation) : Option (Option ByteArray) :=
  if op.decryption then more op else recoveryAnswer op

/-- Check each reached typed call before constructing the next request.
    Observation never supplies a value, including on an owned refusal. -/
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

end Zcash.Pools.Sapling.Recovery
