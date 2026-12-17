module

public import Zcash.Commitments.History.FrontierSpec
public import Zcash.Commitments.History.NodeExec
public import Zcash.Commitments.History.Plan

@[expose] public section

namespace Zcash.Commitments.History

open Zcash.Types (Hash32)

/-- Canonical node bytes, never padded cache entries. -/
def nodeBytesPlan (epoch : Epoch) (node : Node) : Plan ByteArray :=
  Plan.ofExcept ((encodeNode epoch.format node).mapError Error.node)

def parentPlan (epoch : Epoch) (role : HashRole) (start leaves : Nat) (left right : Node) : Plan Node := do
  let leftBytes ← nodeBytesPlan epoch left
  let rightBytes ← nodeBytesPlan epoch right
  let digest ← Plan.request ⟨epoch, role, start, leaves, leftBytes ++ rightBytes⟩
  pure (sourceParent left right (Hash32.ofWireBytes32 digest.val digest.property))

/-- `count` already includes the current right subtree and all remaining older
peaks. A carry adds only its new parent and removes the consumed peak. -/
def carryPlan (epoch : Epoch) (start level count : Nat) (right : Node) :
    List Peak → Plan (Nat × List Peak)
  | [] => finish []
  | left :: older =>
    if left.layout.level = level then do
      let parent ← parentPlan epoch .carry left.layout.start (2 ^ (level + 1)) left.node right
      carryPlan epoch left.layout.start (level + 1) (count + 1) parent older
    else finish (left :: older)
where
  finish (older : List Peak) : Plan (Nat × List Peak) :=
    if Node.Fits epoch.format right then
      pure (count, ⟨⟨start, level, count - 1⟩, right⟩ :: older)
    else .fail (.node .outOfRange)

/-- Extend a typed frontier. Ancestry and exact input geometry are supplied
by construction or by the checked cache adapter (ancestry is proof-only).
The next cache count is checked before issuing any dependent hashes. -/
def appendPlan (epoch : Epoch) (before : Frontier) (leaf : Node) : Plan Frontier := do
  let leaves := before.leafCount + 1
  if !cacheCapacity leaves then .fail .capacity else
    let (count, peaks) ← carryPlan epoch before.leafCount 0 (before.nodeCount + 1) leaf before.peaks.reverse
    pure ⟨leaves, count, peaks.reverse⟩

/-- Bagging is temporary; the frontier and its persistent count are unchanged. -/
def bagPlan (epoch : Epoch) (start : Nat) (accumulator : Node) : List Peak → Plan Node
  | [] => pure accumulator
  | next :: rest => do
    let parent ← parentPlan epoch .bag start (next.layout.start + next.layout.leaves - start)
      accumulator next.node
    bagPlan epoch start parent rest

/-- The nonempty history root also hashes the last node's serialization. -/
def rootPlan (epoch : Epoch) (frontier : Frontier) : Plan Hash32 :=
  match frontier.peaks with
  | [] => .fail .empty
  | first :: rest => do
    let bagged ← bagPlan epoch first.layout.start first.node rest
    let encoded ← nodeBytesPlan epoch bagged
    let digest ← Plan.request ⟨epoch, .root, 0, frontier.leafCount, encoded⟩
    pure (Hash32.ofWireBytes32 digest.val digest.property)

end Zcash.Commitments.History
