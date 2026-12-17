module
import all Init.Data.String.Defs

public import Zcash.Types
public import Zcash.Encoding.Fields.LittleEndian
public import Zcash.Encoding.Fields.Spec
public import Zcash.Header.Compact
public import Zcash.Primitives.Blake2b256.Spec

@[expose] public section

namespace Zcash.Commitments.History

open Zcash.Encoding.Fields Zcash.Types

inductive Format where
  | v1
  | v2
  | v3
  deriving DecidableEq, Repr

/-- The fixed bytes are 32 + 4·4 + 2·32 + 32 = 144, plus two roots per
additional pool. CompactSize contributes one to nine bytes per field. -/
def Format.nodeMinBytes : Format → Nat
  | .v1 => 144 + 3
  | .v2 => 144 + 3 + (64 + 1)
  | .v3 => 144 + 3 + (64 + 1) + (64 + 1)

def Format.nodeMaxBytes : Format → Nat
  | .v1 => 144 + 3 * 9
  | .v2 => 144 + 3 * 9 + (64 + 9)
  | .v3 => 144 + 3 * 9 + (64 + 9) + (64 + 9)

structure Epoch where
  format : Format
  branch : UInt32
  deriving DecidableEq, Repr

/-- ZIP 221 personalizes the BLAKE2b parameter block; it does not prefix the message. -/
def Epoch.personalization (epoch : Epoch) : Zcash.Primitives.Blake2b256.Personalization :=
  ⟨appendLE "ZcashHistory".toUTF8 4 epoch.branch.toNat, by rfl⟩

structure PoolSummary where
  firstRoot : Hash32
  lastRoot : Hash32
  txCount : Nat
  deriving DecidableEq, Repr

structure PoolLeaf where
  root : Hash32
  txCount : Nat
  deriving DecidableEq, Repr

/-- Already projected source header fields and post-block pool data. The
caller binds them to the actual block and the associated pool operations. -/
structure LeafInput where
  blockHash : Hash32
  time : Nat
  bits : Nat
  height : Nat
  sapling : PoolLeaf
  orchard : Option PoolLeaf
  ironwood : Option PoolLeaf
  deriving DecidableEq, Repr

/-- A metadata-bearing node. The subtree commitment is distinct from the
final digest of the root node's complete serialization. -/
structure Node where
  subtreeCommitment : Hash32
  firstTime : Nat
  lastTime : Nat
  firstBits : Nat
  lastBits : Nat
  sapling : PoolSummary
  work : Nat
  firstHeight : Nat
  lastHeight : Nat
  orchard : Option PoolSummary
  ironwood : Option PoolSummary
  deriving DecidableEq, Repr

/-- Representation bounds for the actual encoded fields, not validity of the
represented height range or a claim that the metadata came from a block. -/
def PoolSummary.Fits (pool : PoolSummary) : Prop := pool.txCount ≤ maxCompactSize64

instance (pool : PoolSummary) : Decidable pool.Fits :=
  inferInstanceAs (Decidable (pool.txCount ≤ maxCompactSize64))

def Format.poolsFit (format : Format) (orchard ironwood : Option PoolSummary) : Prop :=
  match format, orchard, ironwood with
  | .v1, none, none => True
  | .v2, some orchard, none => orchard.Fits
  | .v3, some orchard, some ironwood => orchard.Fits ∧ ironwood.Fits
  | _, _, _ => False

instance (format : Format) (orchard ironwood : Option PoolSummary) :
    Decidable (format.poolsFit orchard ironwood) := by
  cases format <;> cases orchard <;> cases ironwood <;> simp only [Format.poolsFit] <;> infer_instance

def Node.Fits (format : Format) (node : Node) : Prop :=
  node.firstTime < 2 ^ 32 ∧ node.lastTime < 2 ^ 32 ∧
  node.firstBits < 2 ^ 32 ∧ node.lastBits < 2 ^ 32 ∧ node.work < 2 ^ 256 ∧
  node.firstHeight ≤ maxCompactSize64 ∧ node.lastHeight ≤ maxCompactSize64 ∧
  node.sapling.Fits ∧ format.poolsFit node.orchard node.ironwood

instance (format : Format) (node : Node) : Decidable (Node.Fits format node) := by
  unfold Node.Fits
  infer_instance

namespace NodeWire

/-- Root pairs stay in internal byte order. The Sapling count is written
later, after work and heights; extension pools write their counts here. -/
def appendRoots (out : ByteArray) (pool : PoolSummary) : ByteArray :=
  Hash32.appendWireBytes (Hash32.appendWireBytes out pool.firstRoot) pool.lastRoot

def appendPool (out : ByteArray) (pool : PoolSummary) : ByteArray :=
  appendCompactSize64 (appendRoots out pool) pool.txCount

@[inline] def appendBeforeWork (out : ByteArray) (node : Node) : ByteArray :=
  let out := Hash32.appendWireBytes out node.subtreeCommitment
  let out := appendLE out 4 node.firstTime
  let out := appendLE out 4 node.lastTime
  let out := appendLE out 4 node.firstBits
  let out := appendLE out 4 node.lastBits
  appendRoots out node.sapling

def appendBase (out : ByteArray) (node : Node) : ByteArray :=
  let out := appendLE (appendBeforeWork out node) 32 node.work
  let out := appendCompactSize64 out node.firstHeight
  let out := appendCompactSize64 out node.lastHeight
  appendCompactSize64 out node.sapling.txCount

end NodeWire

/-- Canonical metadata bytes on `Node.Fits`. This is a structural field
serialization: there are no entry tags, child positions, branch bytes, or
padding. Out-of-domain metadata has no canonical encoding. -/
def sourceBytes (format : Format) (node : Node) : ByteArray :=
  let base := NodeWire.appendBase (ByteArray.emptyWithCapacity format.nodeMaxBytes) node
  match format with
  | .v1 => base
  | .v2 => node.orchard.elim base (NodeWire.appendPool base)
  | .v3 =>
    let withOrchard := node.orchard.elim base (NodeWire.appendPool base)
    node.ironwood.elim withOrchard (NodeWire.appendPool withOrchard)

/-- Ordered pool boundaries and exact, not truncated, counts. -/
def sourcePoolParent (left right : PoolSummary) : PoolSummary :=
  ⟨left.firstRoot, right.lastRoot, left.txCount + right.txCount⟩

private def parentPool? (left right : Option PoolSummary) : Option PoolSummary :=
  left.bind fun l => right.map (sourcePoolParent l)

/-- The digest is supplied by the surrounding source tree relation, which
binds it to the concatenated complete serializations of both children.
For same-format children, pool presence is preserved. -/
@[no_expose]
def sourceParent (left right : Node) (digest : Hash32) : Node where
  subtreeCommitment := digest
  firstTime := left.firstTime
  lastTime := right.lastTime
  firstBits := left.firstBits
  lastBits := right.lastBits
  sapling := sourcePoolParent left.sapling right.sapling
  -- ZIP 221 allows reduction modulo 2^256. The selected Rust U256 `+`
  -- instead panics on overflow; its agreement is restricted to no overflow.
  work := (left.work + right.work) % (2 ^ 256)
  firstHeight := left.firstHeight
  lastHeight := right.lastHeight
  orchard := parentPool? left.orchard right.orchard
  ironwood := parentPool? left.ironwood right.ironwood

def PoolLeaf.summary (pool : PoolLeaf) : PoolSummary :=
  ⟨pool.root, pool.root, pool.txCount⟩

/-- Copy the original compact target word; only its interpreted work is
computed. Both endpoint roots are the final root even with zero pool activity. -/
def sourceLeafFields (input : LeafInput) (work : Nat) : Node where
  subtreeCommitment := input.blockHash
  firstTime := input.time
  lastTime := input.time
  firstBits := input.bits
  lastBits := input.bits
  sapling := input.sapling.summary
  work
  firstHeight := input.height
  lastHeight := input.height
  orchard := input.orchard.map PoolLeaf.summary
  ironwood := input.ironwood.map PoolLeaf.summary

structure SourceLeaf (format : Format) (input : LeafInput) (node : Node) : Prop where
  fields : node = sourceLeafFields input node.work
  work : Header.Compact.SourceCompactWork input.bits node.work
  fits : Node.Fits format node

end Zcash.Commitments.History
