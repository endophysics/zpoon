module

public import Zcash.Transaction.Identity.PreV5.Spec

@[expose] public section

namespace Zcash.Commitments.TransactionMerkle

open Zcash.Primitives.Sha256 (Interpretation)
open Zcash.Types (Hash32)

/-- The exact 64-byte parent message: two adjacent transaction identities in
wire order, with no length prefix or textual conversion. -/
def ParentInput (left right : Hash32) : ByteArray :=
  left.toWireBytes ++ right.toWireBytes

/-- One SHA-256d parent calculation, stated independently of the reducer. -/
def Parent (sha : Interpretation) (left right parent : Hash32) : Prop :=
  Zcash.Transaction.Identity.PreV5.Identity sha (ParentInput left right) parent

/-- The ordered parent relation for one level. The terminal singleton branch is
canonical padding within a round; it is not a tree root reduction by itself. -/
inductive Round (sha : Interpretation) : List Hash32 → List Hash32 → Prop where
  | empty : Round sha [] []
  | pair {left right parent : Hash32} {nodes parents : List Hash32} :
      Parent sha left right parent →
      Round sha nodes parents →
      Round sha (left :: right :: nodes) (parent :: parents)
  | odd {node parent : Hash32} :
      Parent sha node node parent →
      Round sha [node] [parent]

/-- The final pair of an even real level. An odd terminal singleton has no
final real pair: its duplication belongs only to `Round.odd`. -/
def finalRealPair? : List Hash32 → Option (Hash32 × Hash32)
  | [] => none
  | [_] => none
  | left :: right :: [] => some (left, right)
  | _ :: _ :: nodes => finalRealPair? nodes

/-- A named historical event: the two final nodes of an even real level agree.
This deliberately does not inspect earlier siblings or synthetic odd padding. -/
def LegacyTailMutation (nodes : List Hash32) : Prop :=
  ∃ left right, finalRealPair? nodes = some (left, right) ∧ left = right

/-- The executable observation of `LegacyTailMutation`, kept adjacent to its
source predicate so `TreeSpec` does not depend on the reducer. -/
def legacyTailMutationAt (nodes : List Hash32) : Bool :=
  match finalRealPair? nodes with
  | none => false
  | some (left, right) => left == right

/-- A historical tail-mutation event reached through zero or more real tree
rounds. This names the level at which the event occurred without treating an
odd padding pair as real. -/
inductive LegacyTailMutationOccurs (sha : Interpretation) : List Hash32 → Prop where
  | here {nodes : List Hash32} :
      LegacyTailMutation nodes → LegacyTailMutationOccurs sha nodes
  | next {nodes parents : List Hash32} :
      1 < nodes.length →
      Round sha nodes parents →
      LegacyTailMutationOccurs sha parents →
      LegacyTailMutationOccurs sha nodes

/-- The two observables of a complete transaction-tree reduction. -/
structure Result where
  root : Hash32
  mutated : Bool
  deriving DecidableEq, BEq

/-- Independent ordered-tree semantics. The empty case intentionally models the
historical helper's total zero-root/false result; block nonemptiness is a
separate rule. -/
inductive TreeSpec (sha : Interpretation) : List Hash32 → Result → Prop where
  | empty : TreeSpec sha [] { root := Hash32.zero, mutated := false }
  | singleton {node : Hash32} : TreeSpec sha [node] { root := node, mutated := false }
  | step {nodes parents : List Hash32} {result : Result} :
      1 < nodes.length →
      Round sha nodes parents →
      TreeSpec sha parents result →
      TreeSpec sha nodes
        { root := result.root, mutated := legacyTailMutationAt nodes || result.mutated }

end Zcash.Commitments.TransactionMerkle
