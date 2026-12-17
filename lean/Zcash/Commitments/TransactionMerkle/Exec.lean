module

public import Zcash.Commitments.TransactionMerkle.Spec
public import Std.Data.TreeMap
public import Zcash.Transaction.Identity.PreV5.Exec

@[expose] public section

namespace Zcash.Commitments.TransactionMerkle

open Zcash.Primitives.Sha256 (Interpretation)
open Zcash.Types (Hash32)

/-- Build one parent preimage in a single preallocated 64-byte buffer. Its
source meaning is `ParentInput`; the proof of that correspondence is kept in
`Proofs`. -/
def parentInput (left right : Hash32) : ByteArray :=
  Hash32.appendWireBytes
    (Hash32.appendWireBytes (ByteArray.emptyWithCapacity 64) left) right

/-- Ordered pair messages for a round. A terminal singleton is duplicated here,
but callers reducing a tree stop before applying this helper to a root. -/
def parentInputs : List Hash32 → List ByteArray
  | [] => []
  | [node] => [parentInput node node]
  | left :: right :: nodes => parentInput left right :: parentInputs nodes

/-- One parent level, preserving input order and pair multiplicity. -/
def round (sha : Interpretation) (nodes : List Hash32) : List Hash32 :=
  (parentInputs nodes).map (Zcash.Transaction.Identity.PreV5.identify sha)

/-- The executable traversal has its own recursion, while `Proofs` connects it
to the independently named final-real-pair predicate. -/
def mutationAt : List Hash32 → Bool
  | [] => false
  | [_] => false
  | left :: right :: [] => left == right
  | _ :: _ :: nodes => mutationAt nodes

/-- Logarithmic-time duplicate-id detection over the ordered leaves. The map
stores only membership; it deliberately accepts repeated preimage bytes. -/
def duplicateIds.go (seen : Std.TreeMap Hash32 Unit) : List Hash32 → Bool
  | [] => false
  | node :: nodes => seen.contains node || duplicateIds.go (seen.insert node ()) nodes

def duplicateIds (nodes : List Hash32) : Bool :=
  duplicateIds.go ∅ nodes

private theorem parentInputs_le : (nodes : List Hash32) →
    (parentInputs nodes).length ≤ nodes.length
  | [] => by simp [parentInputs]
  | [_] => by simp [parentInputs]
  | left :: right :: nodes => by
      simp only [parentInputs, List.length_cons]
      have tail := parentInputs_le nodes
      omega

private theorem parentInputs_shrinks (nodes : List Hash32) (long : 1 < nodes.length) :
    (parentInputs nodes).length < nodes.length := by
  cases nodes with
  | nil => simp at long
  | cons left tail =>
      cases tail with
      | nil => simp at long
      | cons right nodes =>
          simp only [parentInputs, List.length_cons]
          have bound := parentInputs_le nodes
          omega

/-- Every nonterminal level has strictly fewer parents, providing the
well-founded measure for `reduce`. -/
theorem round_shrinks (sha : Interpretation) (nodes : List Hash32) (long : 1 < nodes.length) :
    (round sha nodes).length < nodes.length := by
  simpa [round] using parentInputs_shrinks nodes long

/-- Total historical reduction. Empty is the explicitly modeled zero root;
singletons stop unchanged, so no synthetic parent is introduced at the root. -/
def reduce (sha : Interpretation) : List Hash32 → Result
  | [] => { root := Hash32.zero, mutated := false }
  | [node] => { root := node, mutated := false }
  | left :: right :: nodes =>
      let below := reduce sha (round sha (left :: right :: nodes))
      { root := below.root
        mutated := mutationAt (left :: right :: nodes) || below.mutated }
termination_by nodes => nodes.length
decreasing_by
  exact round_shrinks sha _ (by simp)

@[simp] theorem reduce_empty (sha : Interpretation) :
    reduce sha [] = { root := Hash32.zero, mutated := false } := by
  rw [reduce.eq_def]

@[simp] theorem reduce_singleton (sha : Interpretation) (node : Hash32) :
    reduce sha [node] = { root := node, mutated := false } := by
  rw [reduce.eq_def]

/-- Exact unrolling equation for a nonterminal reduction, used by batch and
source-refinement proofs. -/
theorem reduce_step (sha : Interpretation) (left right : Hash32) (nodes : List Hash32) :
    reduce sha (left :: right :: nodes) =
      let below := reduce sha (round sha (left :: right :: nodes))
      { root := below.root
        mutated := mutationAt (left :: right :: nodes) || below.mutated } := by
  rw [reduce.eq_def]

/-- The same reduction equation indexed by the semantic nonterminal
condition, convenient when source derivations do not expose list constructors. -/
theorem reduce_nonterminal (sha : Interpretation) (nodes : List Hash32)
    (long : 1 < nodes.length) :
    reduce sha nodes =
      let below := reduce sha (round sha nodes)
      { root := below.root, mutated := mutationAt nodes || below.mutated } := by
  cases nodes with
  | nil => simp at long
  | cons left tail =>
      cases tail with
      | nil => simp at long
      | cons right rest => exact reduce_step sha left right rest

end Zcash.Commitments.TransactionMerkle
