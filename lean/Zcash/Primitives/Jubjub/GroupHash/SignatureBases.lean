module

public import Zcash.Primitives.Jubjub.GroupHash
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

/-- A table entry cannot lose its exact call or become an unchecked point.
The counter and literal are retained; minimization is checked against the
real byte API, not assumed for any other call. -/
structure Generator (d : Domain) (m : ByteArray) where
  counter : Counter
  point : Point
  evaluated : findGroupHashAudited d m = some (counter, point)

theorem Generator.selected {d m} (g : Generator d m) : Selected d m g.counter g.point :=
  findGroupHashAudited_iff.mp g.evaluated

theorem Generator.derived {d m} (g : Generator d m) : findGroupHash d m = some g.point :=
  congrArg (Option.map Prod.snd) g.evaluated

theorem Generator.subgroup {d m} (g : Generator d m) : group.InSubgroup g.point :=
  g.selected.1.subgroup

theorem Generator.nonzero {d m} (g : Generator d m) : g.point ≠ group.identity := by
  obtain ⟨_, _, _, h⟩ := g.selected.1.2
  exact h

def Generator.encoding {d m} (g : Generator d m) : ByteArray :=
  Jubjub.encode ⟨g.point, g.subgroup.1⟩

theorem Generator.encoding_exact {d m} (g : Generator d m) :
    g.point.Canonical ∧ (findGroupHash d m).map (fun p => p.representation.toWireBytes) = some g.encoding :=
  ⟨g.subgroup.1.2, by rw [g.derived]; rfl⟩

def cvDomain : Domain := ⟨"Zcash_cv".toUTF8, by decide +kernel⟩
def spendDomain : Domain := ⟨"Zcash_G_".toUTF8, by decide +kernel⟩

-- Keep the existing coordinates. These reductions evaluate BLAKE2s,
-- canonical decoding, clearing and the search in the kernel.
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def valueGenerator : Generator cvDomain "v".toUTF8 :=
  ⟨0, group.valueBase, by decide +kernel⟩

def randomnessGenerator : Generator cvDomain "r".toUTF8 :=
  ⟨0, group.randomnessBase, by decide +kernel⟩

def spendGenerator : Generator spendDomain ByteArray.empty :=
  ⟨2, group.spendBase, by decide +kernel⟩

theorem valueBase_derived : findGroupHash cvDomain "v".toUTF8 = some group.valueBase :=
  valueGenerator.derived

theorem randomnessBase_derived : findGroupHash cvDomain "r".toUTF8 = some group.randomnessBase :=
  randomnessGenerator.derived

theorem spendBase_derived : findGroupHash spendDomain ByteArray.empty = some group.spendBase :=
  spendGenerator.derived

end Zcash.Primitives.Jubjub.GroupHash
