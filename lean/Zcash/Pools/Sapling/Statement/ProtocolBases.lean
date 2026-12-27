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

theorem mix_protocol (p : Primitives) (commitment : Point) (position : UInt32) :
    ∃ base, findGroupHash positionDomain ByteArray.empty = some base ∧
      (specializePosition p).mix group commitment position =
        group.add commitment (group.scale (Int.ofNat position.toNat) base) :=
  ⟨positionBase, positionBase_derived, rfl⟩

theorem domainLaws_of_noteCommit (p : Primitives)
    (note : ∀ r base recipient value, group.InSubgroup (p.noteCommit r base recipient value)) :
    (specializePosition p).DomainLaws group :=
  ⟨positionBase_subgroup, positionBase_nonzero, note⟩

end Zcash.Primitives.Jubjub.GroupHash
