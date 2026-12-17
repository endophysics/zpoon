module

public import Zcash.Commitments.History.NodeSpec
public import Zcash.Encoding.Words.Exec

@[expose] public section

namespace Zcash.Commitments.History

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

/-- Refuse too-wide integers or the wrong pool shape before writing bytes. -/
def encodeNode (format : Format) (node : Node) : Except DecodeError ByteArray :=
  if Node.Fits format node then .ok (sourceBytes format node) else .error .outOfRange

namespace NodeWire

abbrev Reader (α : Type) := Cursor → Except DecodeError (α × Cursor)

@[inline] def readPair (left : Reader α) (right : Reader β) : Reader (α × β) := fun c => do
  let (a, c) ← left c
  let (b, c) ← right c
  pure ((a, b), c)

@[inline] def pack (read : Reader α) (f : α → β) : Reader β := fun cursor => do
  let (value, next) ← read cursor
  pure (f value, next)

/-- The base fields in wire order. Orchard and Ironwood reuse one pool reader. -/
abbrev Base := Hash32 × Nat × Nat × Nat × Nat × Hash32 × Hash32 × Nat × Nat × Nat × Nat
abbrev Pool := Hash32 × Hash32 × Nat

def readBase : Reader Base :=
  readPair readHash32 (readPair (readLE 4) (readPair (readLE 4) (readPair (readLE 4)
    (readPair (readLE 4) (readPair readHash32 (readPair readHash32 (readPair (readLE 32)
    (readPair readCompactSize64 (readPair readCompactSize64 readCompactSize64)))))))))

def readPool : Reader Pool := readPair readHash32 (readPair readHash32 readCompactSize64)

@[inline] def Pool.summary (pool : Pool) : PoolSummary :=
  let (firstRoot, lastRoot, txCount) := pool
  ⟨firstRoot, lastRoot, txCount⟩

@[inline] def Base.node (base : Base) (orchard ironwood : Option PoolSummary) : Node :=
  let (subtreeCommitment, firstTime, lastTime, firstBits, lastBits, firstRoot,
    lastRoot, work, firstHeight, lastHeight, txCount) := base
  ⟨subtreeCommitment, firstTime, lastTime, firstBits, lastBits, ⟨firstRoot, lastRoot, txCount⟩,
    work, firstHeight, lastHeight, orchard, ironwood⟩

end NodeWire

/-- Read exactly one node within a bounded cursor view. A caller interprets
(or rejects) any suffix. Cache height/range geometry is checked separately. -/
def readNode : Format → NodeWire.Reader Node
  | .v1 => NodeWire.pack NodeWire.readBase fun base => base.node none none
  | .v2 => NodeWire.pack (NodeWire.readPair NodeWire.readBase NodeWire.readPool) fun fields =>
    fields.1.node (some fields.2.summary) none
  | .v3 =>
    NodeWire.pack (NodeWire.readPair (NodeWire.readPair NodeWire.readBase NodeWire.readPool)
      NodeWire.readPool) fun fields =>
      fields.1.1.node (some fields.1.2.summary) (some fields.2.summary)

/-- Compute the protocol work quotient without changing the original `nBits`. -/
def makeLeaf (format : Format) (input : LeafInput) : Except DecodeError Node := do
  let some work := Header.Compact.workFor input.bits | throw .outOfRange
  let node := sourceLeafFields input work
  if Node.Fits format node then pure node else throw .outOfRange

end Zcash.Commitments.History
