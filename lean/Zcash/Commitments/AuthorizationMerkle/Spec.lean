module

public import Zcash.Primitives.Blake2b256.Batch.Spec
public import Zcash.Types

@[expose] public section

namespace Zcash.Commitments.AuthorizationMerkle

open Zcash.Primitives.Blake2b256
open Zcash.Types (Hash32)

/-- The authorization-tree contribution of every pre-V5 transaction.  This is
not a transaction authorization digest and is deliberately distinct from zero
padding. -/
def preV5Leaf : Hash32 := BitVec.allOnes 256

/-- The ZIP 244 parent personalization belongs to BLAKE2b's parameter block,
not to the 64-byte parent message. -/
def parentPersonalization : Personalization :=
  ⟨ByteArray.mk #[0x5a, 0x63, 0x61, 0x73, 0x68, 0x41, 0x75, 0x74,
    0x68, 0x44, 0x61, 0x74, 0x48, 0x61, 0x73, 0x68], by decide⟩

/-- Two raw child digests in left-to-right tree order. -/
def ParentInput (left right : Hash32) : ByteArray :=
  left.toWireBytes ++ right.toWireBytes

/-- Interpret a raw BLAKE2b digest as a protocol uint256 in wire order. -/
def digestHash (digest : Digest) : Hash32 :=
  Hash32.ofWireBytes32 digest.val digest.property

/-- One exact personalized authorization-tree parent. -/
def parent (hash : Interpretation) (left right : Hash32) : Hash32 :=
  digestHash (hash parentPersonalization (ParentInput left right))

/-- The source meaning of a parent calculation is fixed by the literal raw
preimage and parameter-block personalization. -/
def Parent (hash : Interpretation) (left right result : Hash32) : Prop :=
  result = parent hash left right

/-- The least power-of-two leaf width for a nonempty authorization tree. -/
def paddedLength (leaves : List Hash32) : Nat := leaves.length.nextPowerOfTwo

/-- Literal zero leaves are appended once, before any parent is calculated. -/
def paddedLeaves (leaves : List Hash32) : List Hash32 :=
  leaves ++ List.replicate (paddedLength leaves - leaves.length) Hash32.zero

/-- Independent padding relation.  It records the exact literal-zero suffix,
its power-of-two width, and minimality among all sufficiently large powers of
two. -/
structure Padding (leaves padded : List Hash32) : Prop where
  nonempty : leaves ≠ []
  form : padded = paddedLeaves leaves
  width : padded.length = paddedLength leaves
  power : padded.length.isPowerOfTwo
  minimal : ∀ width, leaves.length ≤ width → width.isPowerOfTwo → padded.length ≤ width

/-- One complete adjacent-pair level.  A singleton has no parent in this
relation; it can occur only as the tree root for padded inputs. -/
inductive Round (hash : Interpretation) : List Hash32 → List Hash32 → Prop where
  | empty : Round hash [] []
  | singleton {node : Hash32} : Round hash [node] []
  | pair {left right result : Hash32} {nodes parents : List Hash32} :
      Parent hash left right result →
      Round hash nodes parents →
      Round hash (left :: right :: nodes) (result :: parents)

/-- A reduction of a nonempty, leaf-padded authorization tree. -/
inductive Tree (hash : Interpretation) : List Hash32 → Hash32 → Prop where
  | singleton {node : Hash32} : Tree hash [node] node
  | step {nodes parents : List Hash32} {root : Hash32} :
      1 < nodes.length →
      Round hash nodes parents →
      Tree hash parents root →
      Tree hash nodes root

/-- ZIP 244 authorization-tree semantics, independent of execution. -/
def TreeSpec (hash : Interpretation) (leaves : List Hash32) (root : Hash32) : Prop :=
  ∃ padded, Padding leaves padded ∧ Tree hash padded root

/-- Operational refusals are separate from the tree relation and do not model
consensus invalidity. -/
inductive Error where
  | empty
  | paddedLimit
  | batch (error : Zcash.Primitives.Blake2b256.Batch.Error)
  | levelLimit
  deriving DecidableEq, Repr

end Zcash.Commitments.AuthorizationMerkle
