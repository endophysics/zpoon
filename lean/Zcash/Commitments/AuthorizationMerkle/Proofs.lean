module

public import Zcash.Commitments.AuthorizationMerkle.Exec
public import Zcash.Encoding.Words.Proofs

@[expose] public section

namespace Zcash.Commitments.AuthorizationMerkle

open Zcash.Primitives.Blake2b256
open Zcash.Types (Hash32)

/-- The all-FF pre-V5 contribution cannot be confused with a zero padding
leaf. -/
theorem preV5Leaf_ne_zero : preV5Leaf ≠ Hash32.zero := by decide

/-- The allocation-conscious parent builder has the literal source preimage
meaning used by the tree relation. -/
theorem parentInput_eq_ParentInput (left right : Hash32) :
    parentInput left right = ParentInput left right := by
  unfold parentInput
  rw [Hash32.appendWireBytes_eq, Hash32.appendWireBytes_eq,
    show ByteArray.emptyWithCapacity 64 = ByteArray.empty from rfl]
  simp [ParentInput]

/-- Parent preimages always contain exactly two raw 32-byte child digests. -/
theorem ParentInput_size (left right : Hash32) : (ParentInput left right).size = 64 := by
  simp [ParentInput]

theorem parentInput_size (left right : Hash32) : (parentInput left right).size = 64 := by
  rw [parentInput_eq_ParentInput]
  exact ParentInput_size left right

private theorem parentInputs_size_aux : (nodes : List Hash32) → (input : ByteArray) →
    input ∈ parentInputs nodes → input.size = 64
  | [], input, member => by simp [parentInputs] at member
  | [_], input, member => by simp [parentInputs] at member
  | left :: right :: nodes, input, member => by
      simp only [parentInputs, List.mem_cons] at member
      rcases member with rfl | member
      · exact parentInput_size left right
      · exact parentInputs_size_aux nodes input member
termination_by nodes => nodes.length
decreasing_by simp_wf; omega

theorem parentInputs_size (nodes : List Hash32) {input : ByteArray}
    (member : input ∈ parentInputs nodes) : input.size = 64 :=
  parentInputs_size_aux nodes input member

/-- The literal padding builder has the claimed least power-of-two width. -/
theorem padding_paddedLeaves (leaves : List Hash32) (nonempty : leaves ≠ []) :
    Padding leaves (paddedLeaves leaves) := by
  refine ⟨nonempty, rfl, ?_, ?_, ?_⟩
  · simp only [paddedLeaves, paddedLength, List.length_append, List.length_replicate]
    exact Nat.add_sub_of_le (Nat.le_nextPowerOfTwo leaves.length)
  · have width : (paddedLeaves leaves).length = paddedLength leaves := by
      simp only [paddedLeaves, paddedLength, List.length_append, List.length_replicate]
      exact Nat.add_sub_of_le (Nat.le_nextPowerOfTwo leaves.length)
    rw [width]
    exact Nat.isPowerOfTwo_nextPowerOfTwo leaves.length
  · intro width large power
    have paddedWidth : (paddedLeaves leaves).length = paddedLength leaves := by
      simp only [paddedLeaves, paddedLength, List.length_append, List.length_replicate]
      exact Nat.add_sub_of_le (Nat.le_nextPowerOfTwo leaves.length)
    rw [paddedWidth]
    exact Nat.nextPowerOfTwo_le large power

private theorem runtime_parent (hash : Interpretation) (left right : Hash32) :
    Parent hash left right (digestHash (hash parentPersonalization (parentInput left right))) := by
  unfold Parent parent
  rw [parentInput_eq_ParentInput]

/-- Every computed level follows the independent adjacent-pair relation. -/
theorem round_source (hash : Interpretation) : (nodes : List Hash32) →
    Round hash nodes (round hash nodes)
  | [] => by simpa [round, parentInputs] using Round.empty (hash := hash)
  | [node] => by simpa [round, parentInputs] using Round.singleton (hash := hash) (node := node)
  | left :: right :: nodes => by
      simpa [round, parentInputs] using
        Round.pair (runtime_parent hash left right) (round_source hash nodes)

/-- A source round cannot change ordered pairing, children, or parent bytes. -/
theorem Round.eq_round {hash : Interpretation} {nodes parents : List Hash32}
    (source : Round hash nodes parents) : parents = round hash nodes := by
  induction source with
  | empty => rfl
  | singleton => rfl
  | pair parentSource rest ih =>
      unfold Parent parent at parentSource
      simp [round, parentInputs, parentInput_eq_ParentInput, parentSource, ih]

/-- The recursive reducer has an independent tree derivation whenever called
on a nonempty node list. -/
theorem tree_reduceNodes (hash : Interpretation) (nodes : List Hash32) (nonempty : nodes ≠ []) :
    Tree hash nodes (reduceNodes hash nodes) := by
  refine @Nat.strongRecOn (fun length =>
    ∀ current : List Hash32, current.length = length → current ≠ [] →
      Tree hash current (reduceNodes hash current)) nodes.length ?_ nodes rfl nonempty
  intro length ih current lengthEq currentNonempty
  cases current with
  | nil => exact (currentNonempty rfl).elim
  | cons left tail =>
      cases tail with
      | nil =>
          rw [reduceNodes.eq_def]
          exact Tree.singleton (hash := hash) (node := left)
      | cons right rest =>
          let current := left :: right :: rest
          rw [reduceNodes.eq_def]
          exact Tree.step (by simp) (round_source hash current)
            (ih (round hash current).length
              (by rw [← lengthEq]; exact round_shrinks hash current (by simp [current]))
              (round hash current) rfl (by
                simp [round, parentInputs, current]))

/-- Successful pure reduction establishes the independent nonempty padded tree
relation; it does not conflate a resource refusal with a malformed block. -/
theorem reduce_sound (hash : Interpretation) (leaves : List Hash32) (maxPadded : Nat)
    {root : Hash32} (computed : reduce hash leaves maxPadded = .ok root) :
    TreeSpec hash leaves root := by
  by_cases nonempty : leaves = []
  · simp [reduce, nonempty] at computed
  by_cases resource : paddedLength leaves ≤ maxPadded
  · have rootEq : reduceNodes hash (paddedLeaves leaves) = root := by
      simpa [reduce, nonempty, resource] using computed
    subst root
    exact ⟨paddedLeaves leaves, padding_paddedLeaves leaves nonempty,
      tree_reduceNodes hash (paddedLeaves leaves) (by
        intro paddedEmpty
        cases leaves with
        | nil => exact nonempty rfl
        | cons leaf rest => simp [paddedLeaves] at paddedEmpty)⟩
  · simp [reduce, nonempty, resource] at computed

/-- Nonempty leaves within the declared padded allocation bound are always
constructible under the abstract BLAKE2b interpretation. -/
theorem reduce_complete (hash : Interpretation) (leaves : List Hash32) (maxPadded : Nat)
    (nonempty : leaves ≠ []) (resource : paddedLength leaves ≤ maxPadded) :
    ∃ root, reduce hash leaves maxPadded = .ok root ∧ TreeSpec hash leaves root := by
  refine ⟨reduceNodes hash (paddedLeaves leaves), ?_, ?_⟩
  · simp [reduce, nonempty, resource]
  · exact ⟨paddedLeaves leaves, padding_paddedLeaves leaves nonempty,
      tree_reduceNodes hash (paddedLeaves leaves) (by
        intro paddedEmpty
        cases leaves with
        | nil => exact nonempty rfl
        | cons leaf rest => simp [paddedLeaves] at paddedEmpty)⟩

end Zcash.Commitments.AuthorizationMerkle
