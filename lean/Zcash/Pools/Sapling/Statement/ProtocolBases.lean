module

public import Zcash.Primitives.Jubjub.GroupHash.Generators
public import Zcash.Primitives.Blake2s256.Proofs

@[expose] public section

namespace Zcash.Primitives.Jubjub.GroupHash

open Zcash.Pools.Sapling.Statement
open Zcash.Pools.Sapling.Statement.Jubjub (group)

/-- For the statement's position-mixing site only; commitment, Merkle CRH
and both PRFs are unchanged interpretations. -/
def specializePosition (p : Primitives) : Primitives := { p with positionBase := positionBase }

/-- Adapter for the older total string interpretation. The configured
relation below uses only five successful calls. Outside the partial byte
operation's successful domain, retain the unrelated original interpretation;
this is not a public claim that arbitrary strings have a generator. -/
def specializeFind (other : String → String → Point) (d m : String) : Point :=
  match (Blake2s256.parsePersonalization d.toUTF8).bind (findGroupHash · m.toUTF8) with
  | some p => p
  | none => other d m

theorem specializeFind_eq (other : String → String → Point) {d m : String}
    {p : Point} (width : d.toUTF8.size = 8)
    (ok : findGroupHash ⟨d.toUTF8, width⟩ m.toUTF8 = some p) :
    specializeFind other d m = p := by
  rw [specializeFind, Blake2s256.parsePersonalization_valid _ width, Option.bind_some, ok]

theorem protocolBases_of_position (p : Primitives) (other : String → String → Point)
    (position : p.positionBase = positionBase) : p.ProtocolBases group (specializeFind other) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (specializeFind_eq other (d := "Zcash_cv") (m := "v") cvDomain.property valueBase_derived).symm
  · exact (specializeFind_eq other (d := "Zcash_cv") (m := "r") cvDomain.property randomnessBase_derived).symm
  · exact (specializeFind_eq other (d := "Zcash_G_") (m := "") spendDomain.property spendBase_derived).symm
  · exact (specializeFind_eq other (d := "Zcash_H_") (m := "") provingDomain.property provingBase_derived).symm
  · exact position.trans
      (specializeFind_eq other (d := "Zcash_J_") (m := "") positionDomain.property positionBase_derived).symm

theorem protocolBases (p : Primitives) (other : String → String → Point) :
    (specializePosition p).ProtocolBases group (specializeFind other) :=
  protocolBases_of_position _ _ rfl

end Zcash.Primitives.Jubjub.GroupHash
