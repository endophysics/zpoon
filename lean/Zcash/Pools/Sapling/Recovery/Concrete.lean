module

public import Zcash.Pools.Sapling.Recovery.Replay
public import Zcash.Primitives.Blake2b512.Exec
public import Zcash.Primitives.Blake2b512.Model

@[expose] public section

namespace Zcash.Pools.Sapling.Recovery

/-- The protocol's exact-width expansion personalization is local; inputs
outside that domain retain the supplied interpretation. -/
def concretePrimitives (p : Primitives) : Primitives :=
  { p with blake512 := fun personal message =>
      if h : personal.size = 16 then (Zcash.Primitives.Blake2b512.Model.hash ⟨personal, h⟩ message).val
      else p.blake512 personal message }

def concreteAnswer : Operation → Option ByteArray
  | .Ock cv cmu epk => some (hash256Exec ockPersonal (zeros 32 ++ cv ++ cmu ++ epk))
  | .Kdf shared epk => some (hash256Exec kdfPersonal (shared ++ epk))
  | .Esk seed => some ((Zcash.Primitives.Blake2b512.hash
      ⟨"Zcash_ExpandSeed".toUTF8, by decide⟩ (seed ++ ByteArray.empty.push 5)).val)
  | .Rcm seed => some ((Zcash.Primitives.Blake2b512.hash
      ⟨"Zcash_ExpandSeed".toUTF8, by decide⟩ (seed ++ ByteArray.empty.push 4)).val)
  | _ => none

/-- The remaining assumptions concern AEAD, point, group and commitment
operations, not either locally checked hash. -/
def NonHashTruthful (p : Primitives) (calls : List Call) : Prop :=
  ∀ c ∈ calls, ∀ op : Operation, concreteAnswer op = none → op.Valid →
    c.role = op.role → c.input = op.input → op.eval (concretePrimitives p) = some c.output

def Plan.replayConcrete : Plan α → List Call → Except Error α
  | .done a, [] => .ok a
  | .failed e, _ => .error e
  | .request op next, c :: cs =>
    if op.Valid ∧ c.role = op.role ∧ c.input = op.input ∧ c.output.size = op.width ∧
        (concreteAnswer op).all (fun expected => expected == c.output) then
      (next c.output).replayConcrete cs
    else .error .transcript
  | _, _ => .error .transcript

def checkConcrete (input : Input) (calls : List Call) : Except Error Note :=
  (plan input).replayConcrete calls

end Zcash.Pools.Sapling.Recovery
