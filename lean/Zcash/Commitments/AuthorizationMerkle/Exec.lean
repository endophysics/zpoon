module

public import Zcash.Commitments.AuthorizationMerkle.Spec

@[expose] public section

namespace Zcash.Commitments.AuthorizationMerkle

open Zcash.Primitives.Blake2b256
open Zcash.Types (Hash32)

/-- Build a parent preimage in one 64-byte buffer. -/
def parentInput (left right : Hash32) : ByteArray :=
  Hash32.appendWireBytes
    (Hash32.appendWireBytes (ByteArray.emptyWithCapacity 64) left) right

/-- Parent preimages for an adjacent-pair level.  This helper deliberately has
no odd-leaf duplication: padded trees reach it only with an even node count. -/
def parentInputs : List Hash32 → List ByteArray
  | [] => []
  | [_] => []
  | left :: right :: nodes => parentInput left right :: parentInputs nodes

/-- One adjacent-pair level under the selected BLAKE2b interpretation. -/
def round (hash : Interpretation) (nodes : List Hash32) : List Hash32 :=
  (parentInputs nodes).map fun input => digestHash (hash parentPersonalization input)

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

/-- Every nonterminal level has strictly fewer parents. -/
theorem round_shrinks (hash : Interpretation) (nodes : List Hash32) (long : 1 < nodes.length) :
    (round hash nodes).length < nodes.length := by
  simpa [round] using parentInputs_shrinks nodes long

/-- Pure reduction after literal leaf padding.  The empty branch is defensive:
`reduce` guards it before reaching this helper. -/
def reduceNodes (hash : Interpretation) : List Hash32 → Hash32
  | [] => Hash32.zero
  | [root] => root
  | left :: right :: nodes => reduceNodes hash (round hash (left :: right :: nodes))
termination_by nodes => nodes.length
decreasing_by
  exact round_shrinks hash _ (by simp)

/-- Reject empty inputs and oversize padded allocations before materializing any
padding.  A singleton remains its original leaf. -/
def reduce (hash : Interpretation) (leaves : List Hash32) (maxPadded : Nat) : Except Error Hash32 :=
  if leaves = [] then .error .empty
  else if paddedLength leaves ≤ maxPadded then
    .ok (reduceNodes hash (paddedLeaves leaves))
  else .error .paddedLimit

end Zcash.Commitments.AuthorizationMerkle
