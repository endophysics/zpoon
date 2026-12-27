module

public import Zcash.Primitives.Jubjub.GroupHash.SignatureBases
import Zcash.Encoding.Fields.Proofs
import all Zcash.Primitives.Jubjub.GroupHash
import all Zcash.Pools.Sapling.Statement.JubjubCodec
import all Zcash.Pools.Sapling.Statement.Coordinates
import all Init.Data.Nat.Fold
import all Init.Data.ByteArray.Basic
import all Init.Data.String.Defs

@[expose] public section

namespace Zcash.Primitives.Jubjub.GroupHash

open Zcash.Pools.Sapling.Statement
open Zcash.Pools.Sapling.Statement.Jubjub (group)
open Zcash.Encoding.Fields (appendLE appendLE_size appendLE_value littleEndianValue)

def provingDomain : Domain := ⟨"Zcash_H_".toUTF8, by decide +kernel⟩
def positionDomain : Domain := ⟨"Zcash_J_".toUTF8, by decide +kernel⟩
def pedersenDomain : Domain := ⟨"Zcash_PH".toUTF8, by decide +kernel⟩
def diversifyDomain : Domain := ⟨"Zcash_gd".toUTF8, by decide +kernel⟩

-- Coordinates transcribed from sapling-crypto 0.9.0 src/constants.rs,
-- reversing the order of its little-endian u64 limbs (not their bits).
def positionBase : Point := Coordinates.point
  0x2400c2e2e3362644db56b6db8d8075ede81cee09a561229e2ce33921888d30db
  0x61369d5440bf84a5fc9e8a15a096ba8fe155b8e8ffff2e42a3f7fa36c72b0065

def noteRandomnessBase : Point := Coordinates.point
  0x26eb9f8a9ec72a8ca1409aa1f33bec2cf0919d06ffb1ecdaa5143b34a8e36462
  0x114b7501ad104c57949d77476e262c9596b78beafa9cc44cd4fc6365796c77ac

/-- The SDK's six segment bases, not its window multiplication table.
Index `j` is the LE32 offset; the protocol's segment number is `j + 1`. -/
def segmentBase (j : Fin 6) : Point :=
  (#v[Coordinates.point
      0x73c016a42ded9578b5ea25de7ec0e3782f0c718f6f0fbadd194e42926f661b51
      0x289e87a2d3521b5779c9166b837edc5ef9472e8bc04e463277bfabd432243cca,
    Coordinates.point
      0x15a36d1f0f390d8852a35a8c1908dd87a361ee3fd48fdf77b9819dc82d90607e
      0x015d8c7f5b43fe33f7891142c001d9251f3abeeb98fad3e87b0dc53c4ebf1891,
    Coordinates.point
      0x664321a58246e2f6eb69ae39f5c84210bae8e5c46641ae5c76d6f7c2b67fc475
      0x362e1500d24eee9ee000a46c8e8ce8538bb22a7f1784b49880ed502c9793d457,
    Coordinates.point
      0x323a6548ce9d9876edc5f4a9cff29fd57d02d50e654b87f24c767804c1c4a2cc
      0x2f7ee40c4b56cad891070acbd8d947b75103afa1a11f6a8584714beca33570e9,
    Coordinates.point
      0x3bd2666000b5479689b64b4e03362796efd5931305f2f0bf46809430657f82d1
      0x494bc52103ab9d0a397832381406c9e5b3b9d8095859d14c99968299c3658aef,
    Coordinates.point
      0x63447b2ba31bb28ada049746d76d3ee51d9e5ca21135ff6fcb3c023258d32079
      0x64ec4689e8bfb6e564cdb1070a136a28a80200d2c66b13a7436082119f8d629a] : Vector Point 6)[j]

def segmentMessage (j : Fin (2^32)) : ByteArray := appendLE ByteArray.empty 4 j.val

theorem segmentMessage_read (j : Fin (2^32)) :
    (segmentMessage j).size = 4 ∧ littleEndianValue (segmentMessage j) 0 4 = j.val := by
  refine ⟨appendLE_size _ _ _, ?_⟩
  exact (appendLE_value ByteArray.empty 4 j.val).trans (Nat.mod_eq_of_lt j.isLt)

/-- Index zero and any out-of-width offset are outside the source domain,
not extra entries in the finite table. Representable calls may still fail. -/
abbrev SegmentIndex := { i : Nat // 0 < i ∧ i ≤ 2^32 }

def segmentOffset (i : SegmentIndex) : Fin (2^32) := ⟨i.val - 1, by have := i.property; omega⟩

def segmentHash (d : Domain) (i : SegmentIndex) : Option Point :=
  findGroupHash d (segmentMessage (segmentOffset i))

theorem segmentHash_message (i : SegmentIndex) :
    (segmentMessage (segmentOffset i)).size = 4 ∧
    littleEndianValue (segmentMessage (segmentOffset i)) 0 4 = i.val - 1 :=
  segmentMessage_read (segmentOffset i)

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def provingGenerator : Generator provingDomain ByteArray.empty :=
  ⟨1, group.provingBase, by decide +kernel⟩

def positionGenerator : Generator positionDomain ByteArray.empty :=
  ⟨1, positionBase, by decide +kernel⟩

def noteRandomnessGenerator : Generator pedersenDomain "r".toUTF8 :=
  ⟨4, noteRandomnessBase, by decide +kernel⟩

private def segmentCounter (j : Fin 6) : Counter := if j.val = 0 then 5 else 0

private theorem segmentEvaluated (j : Fin 6) :
    findGroupHashAudited pedersenDomain (segmentMessage ⟨j.val, by have := j.isLt; omega⟩) =
      some (segmentCounter j, segmentBase j) := by
  have range : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases range with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

@[no_expose]
def segmentGenerator (j : Fin 6) : Generator pedersenDomain (segmentMessage ⟨j.val, by have := j.isLt; omega⟩) :=
  ⟨segmentCounter j, segmentBase j, segmentEvaluated j⟩

theorem provingBase_derived : findGroupHash provingDomain ByteArray.empty = some group.provingBase :=
  provingGenerator.derived

theorem positionBase_derived : findGroupHash positionDomain ByteArray.empty = some positionBase :=
  positionGenerator.derived

theorem positionBase_subgroup : group.InSubgroup positionBase := positionGenerator.subgroup

theorem positionBase_nonzero : positionBase ≠ group.identity := positionGenerator.nonzero

theorem noteRandomnessBase_derived : findGroupHash pedersenDomain "r".toUTF8 = some noteRandomnessBase :=
  noteRandomnessGenerator.derived

theorem noteRandomnessBase_subgroup : group.InSubgroup noteRandomnessBase := noteRandomnessGenerator.subgroup

theorem noteRandomnessBase_nonzero : noteRandomnessBase ≠ group.identity := noteRandomnessGenerator.nonzero

theorem segmentBase_derived (j : Fin 6) :
    findGroupHash pedersenDomain (segmentMessage ⟨j.val, by have := j.isLt; omega⟩) = some (segmentBase j) :=
  (segmentGenerator j).derived

theorem segmentBase_subgroup (j : Fin 6) : group.InSubgroup (segmentBase j) := (segmentGenerator j).subgroup

theorem segmentBase_nonzero (j : Fin 6) : segmentBase j ≠ group.identity := (segmentGenerator j).nonzero

end Zcash.Primitives.Jubjub.GroupHash
