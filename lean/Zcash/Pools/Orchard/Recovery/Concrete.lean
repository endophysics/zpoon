module

public import Zcash.Pools.Orchard.Recovery.Replay
public import Zcash.Primitives.Blake2b256.Exec
public import Zcash.Primitives.Blake2b256.Model
public import Zcash.Primitives.Blake2b512.Exec
public import Zcash.Primitives.Blake2b512.Model

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery

/-- Only exact-width personalizations are interpreted locally; other inputs
retain the caller's interpretation and are not used by recovery operations. -/
def concretePrimitives (p : Primitives) : Primitives :=
  { p with
    blake256 := fun personal message =>
      if h : personal.size = 16 then (Zcash.Primitives.Blake2b256.Model.hash ⟨personal, h⟩ message).val
      else p.blake256 personal message
    blake512 := fun personal message =>
      if h : personal.size = 16 then (Zcash.Primitives.Blake2b512.Model.hash ⟨personal, h⟩ message).val
      else p.blake512 personal message }

/-- Full digest computed at the exact dependent request, before its reply can
be used to construct the next request. -/
def concreteAnswer : Operation → Option ByteArray
  | .Ock cv cmx epk => some ((Zcash.Primitives.Blake2b256.hash
      ⟨"Zcash_Orchardock".toUTF8, by decide⟩ (zeros 32 ++ cv ++ cmx ++ epk)).val)
  | .Kdf shared epk => some ((Zcash.Primitives.Blake2b256.hash
      ⟨"Zcash_OrchardKDF".toUTF8, by decide⟩ (shared ++ epk)).val)
  | .Esk seed rho => some ((Zcash.Primitives.Blake2b512.hash
      ⟨"Zcash_ExpandSeed".toUTF8, by decide⟩ (seed ++ ByteArray.empty.push 4 ++ rho)).val)
  | .Psi seed rho => some ((Zcash.Primitives.Blake2b512.hash
      ⟨"Zcash_ExpandSeed".toUTF8, by decide⟩ (seed ++ ByteArray.empty.push 9 ++ rho)).val)
  | .Rcm seed gd pkd value rho psi => some ((Zcash.Primitives.Blake2b512.hash
      ⟨"Zcash_ExpandSeed".toUTF8, by decide⟩
      (seed ++ ByteArray.empty.push 11 ++ gd ++ pkd ++ value ++ rho ++ psi)).val)
  | _ => none

/-- Only non-hash requests retain provider meaning assumptions. -/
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

end Zcash.Pools.Orchard.Recovery
