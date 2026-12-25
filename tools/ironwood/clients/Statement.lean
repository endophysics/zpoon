import Zcash.Pools.Orchard.Statement.Ironwood

open Zcash.Primitives.Ironwood Zcash.Pools.Orchard.Statement.Ironwood Zcash.Primitives.Pallas
open Zcash.Pools.Orchard.Statement
open Zcash.Circuits.Action (ActionSpec PrivateWitness orchardBases)

/-- Deliberately name the independent primitive equations, Action relation
and source order rather than inheriting an editable bridge-side predicate. -/
theorem downstream {p : Primitives}
    (primitives : Agreement p orchardBases.noteQ orchardBases.ivkQ orchardBases.merkleQ
      (fun a b => Zcash.Circuits.Poseidon.Hash.ConstantLength.value #v[a, b]))
    (xs : List PublicInputs) (domain : ∀ i ∈ xs, i.CircuitDomain .postNu63)
    (w : Fin xs.length → PrivateWitness)
    (satisfied : ∀ i, ActionSpec (statement (xs.get i) (domain _ (List.get_mem xs i))) (w i)) :
    ∃ ws, OrderedActions (ActionRelation group p .postNu63) xs ws ∧
      ∀ i : Fin xs.length, ∃ valid go ak po gn pn,
        ws[i.val]? = some (auxiliary (w i) valid go ak po gn pn) :=
  inventory primitives domain w satisfied
