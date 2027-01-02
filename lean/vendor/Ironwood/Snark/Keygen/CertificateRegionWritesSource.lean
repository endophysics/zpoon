import Ironwood.Circuits.Action.Shape.PlannerTrace
import Ironwood.Snark.Keygen.CertificateConstantRowsOperations

namespace Zcash.Snark.Keygen.RegionWritesSource

open Halo2 Zcash.Circuits Zcash.Circuits.Action

abbrev Write := ℕ × ℕ × ℕ

def castWrite : Write → Layout.FixedAssignment Fp
  | (c, r, v) => (c, r, (v : Fp))

private def writeValue : Layout.FixedAssignment Fp → Write
  | (c, r, v) => (c, r, v.val)

private def sourceRegions := (indexedRegions actionReducedOperations 0).1

def regionSlice (offset count : ℕ) : List (ℕ × RegionOperations Fp) :=
  (sourceRegions.drop offset).take count

def sourceSlice (offset count : ℕ) : List (Layout.FixedAssignment Fp) :=
  Layout.regionAssignments actionReducedRegionStarts (regionSlice offset count)

def writeValues (writes : List (Layout.FixedAssignment Fp)) : List Write := writes.map writeValue

/-- Sixteen contiguous indexed regions, with compiler write order unchanged. -/
def sourceBlock (block : ℕ) : List (Layout.FixedAssignment Fp) := sourceSlice (16 * block) 16

theorem eq_cast_of_values_eq (source : List (Layout.FixedAssignment Fp)) (writes : List Write)
    (h : writeValues source = writes) : source = writes.map castWrite := by
  have hcast (w : Layout.FixedAssignment Fp) : castWrite (writeValue w) = w := by
    obtain ⟨c, r, v⟩ := w
    simp only [castWrite, writeValue, ZMod.natCast_zmod_val]
  simpa only [writeValues, List.map_map, Function.comp_def, hcast, List.map_id'] using
    congrArg (List.map castWrite) h

theorem sourceSlice_append (offset first second : ℕ) :
    sourceSlice offset (first + second) =
      sourceSlice offset first ++ sourceSlice (offset + first) second := by
  simp only [sourceSlice, regionSlice, List.take_add, List.drop_drop, Nat.add_comm,
    Layout.regionAssignments, List.flatMap_append]

/-- Concatenation of an initial interval of source blocks, starting at an arbitrary block. -/
def sourceBlocks (offset : ℕ) : ℕ → List (Layout.FixedAssignment Fp)
  | 0 => []
  | n + 1 => sourceBlock offset ++ sourceBlocks (offset + 1) n

private theorem sourceSlice_eq_blocks (offset count : ℕ) :
    sourceSlice (16 * offset) (16 * count) = sourceBlocks offset count := by
  induction count generalizing offset with
  | zero => rfl
  | succ n ih =>
    rw [sourceBlocks, show 16 * (n + 1) = 16 + 16 * n by omega, sourceSlice_append,
      show 16 * offset + 16 = 16 * (offset + 1) by omega, ih]
    rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
/-- The 25 witness blocks cover every indexed region of the reduced Action synthesis. -/
theorem sourceRegions_eq_blocks :
    Layout.regionAssignments actionReducedRegionStarts (indexedRegions actionReducedOperations 0).1 =
      sourceBlocks 0 25 := by
  rw [← sourceSlice_eq_blocks]
  change Layout.regionAssignments actionReducedRegionStarts sourceRegions =
    Layout.regionAssignments actionReducedRegionStarts (sourceRegions.take 400)
  rw [List.take_of_length_le (by decide +kernel : sourceRegions.length ≤ 400)]

end Zcash.Snark.Keygen.RegionWritesSource
