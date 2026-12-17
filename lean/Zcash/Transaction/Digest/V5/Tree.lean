module
import all Init.Data.String.Defs

public import Zcash.Primitives.Blake2b256.Batch.Spec

@[expose] public section

namespace Zcash.Transaction.Digest.V5

open Zcash.Primitives.Blake2b256 (Personalization Interpretation)
open Zcash.Primitives.Blake2b256.Batch (Stage)

/-- A named ZIP 244 node. Its preimage is the prefix, the raw child digests in
source-specified order, and the suffix. Personalization is not message data. -/
inductive Node where
  | hash (stage : Stage) (person : Personalization) (leading : ByteArray)
      (children : List Node) (suffix : ByteArray)

/-- An empty-domain hash is a leaf with an empty message, not a zero digest
and not a branch containing hashes of children. -/
def Node.leaf (stage : Stage) (person : Personalization) (message : ByteArray) : Node :=
  .hash stage person message [] ByteArray.empty

def Node.parent (stage : Stage) (person : Personalization) (children : List Node)
    (suffix : ByteArray := ByteArray.empty) (leading : ByteArray := ByteArray.empty) : Node :=
  .hash stage person leading children suffix

def domain (name : String) (width : name.toUTF8.size = 16 := by decide) : Personalization :=
  ⟨name.toUTF8, width⟩

/-- ZIP 244 uses the source word's little-endian bytes after either 12-byte
root prefix, even when contextual admission would reject that word. -/
def branchDomain (name : String) (branch : UInt32)
    (width : name.toUTF8.size = 12 := by decide) : Personalization :=
  ⟨name.toUTF8.push (UInt8.ofNat branch.toNat)
      |>.push (UInt8.ofNat (branch.toNat / 256))
      |>.push (UInt8.ofNat (branch.toNat / 65_536))
      |>.push (UInt8.ofNat (branch.toNat / 16_777_216)), by simpa using width⟩

/-- Digest bytes are in primitive order, never reversed for display. -/
def message (leading : ByteArray) (children : List Zcash.Primitives.Blake2b256.Digest)
    (suffix : ByteArray) : ByteArray :=
  (children.foldl (fun out child => out ++ child.val) leading) ++ suffix

mutual
  def Node.eval (interpret : Interpretation) (node : Node) : Zcash.Primitives.Blake2b256.Digest :=
    match node with
    | .hash _ person leading children suffix =>
      interpret person (message leading (Node.evalChildren interpret children) suffix)
  termination_by structural node

  def Node.evalChildren (interpret : Interpretation) (nodes : List Node) :
      List Zcash.Primitives.Blake2b256.Digest :=
    match nodes with
    | [] => []
    | head :: tail => head.eval interpret :: Node.evalChildren interpret tail
  termination_by structural nodes
end

end Zcash.Transaction.Digest.V5
