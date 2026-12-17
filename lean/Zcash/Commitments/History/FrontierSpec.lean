module

public import Zcash.Commitments.History.NodeSpec

@[expose] public section

namespace Zcash.Commitments.History

open Zcash.Primitives.Blake2b256
open Zcash.Types (Hash32)

/-- The level, first epoch-relative leaf ordinal, and zero-based postorder
position of a persistent perfect subtree. -/
structure PeakLayout where
  start : Nat
  level : Nat
  position : Nat
  deriving DecidableEq, Repr

def PeakLayout.leaves (peak : PeakLayout) : Nat := 2 ^ peak.level

def perfectNodes (level : Nat) : Nat := 2 * 2 ^ level - 1

structure Peak where
  layout : PeakLayout
  node : Node
  deriving DecidableEq

structure Frontier where
  leafCount : Nat
  nodeCount : Nat
  /-- Chronological order, equivalently strictly decreasing levels. -/
  peaks : List Peak
  deriving DecidableEq

def Frontier.empty : Frontier := ⟨0, 0, []⟩

/-- Strictly increasing occupied levels, with an explicit inclusive lower bound. -/
inductive Increasing : Nat → List Nat → Prop where
  | nil : Increasing lower []
  | cons : lower ≤ level → Increasing (level + 1) rest → Increasing lower (level :: rest)

def levelWeight (levels : List Nat) : Nat := (levels.map fun level => 2 ^ level).sum

/-- All occupied levels, least significant first. Dividing by two terminates for
arbitrary naturals; no fixed-width popcount is used. -/
def occupiedLevelsFrom (base n : Nat) : List Nat :=
  if n = 0 then [] else
    let rest := occupiedLevelsFrom (base + 1) (n / 2)
    if n % 2 = 1 then base :: rest else rest
termination_by n

def occupiedLevels (leaves : Nat) : List Nat := occupiedLevelsFrom 0 leaves

/-- Population count without allocating a peak-level list for capacity checks. -/
def occupiedCount (n : Nat) : Nat :=
  if n = 0 then 0 else n % 2 + occupiedCount (n / 2)
termination_by n

def persistentNodes (leaves : Nat) : Nat := 2 * leaves - occupiedCount leaves

/-- A cache representation limit, not a condition on perfect-tree validity. -/
def cacheCapacity (leaves : Nat) : Bool := decide (persistentNodes leaves ≤ 0xffffffff)

/-- Work backwards from the last leaf and node to compute exact peak positions.
For each perfect subtree its postorder root is its final persistent node. -/
def layoutNewest (leaves nodes : Nat) : List Nat → List PeakLayout
  | [] => []
  | level :: rest =>
    let start := leaves - 2 ^ level
    ⟨start, level, nodes - 1⟩ :: layoutNewest start (nodes - perfectNodes level) rest

def peakLayout (leaves : Nat) : List PeakLayout :=
  let levels := occupiedLevels leaves
  (layoutNewest leaves (2 * leaves - levels.length) levels).reverse

def historyDigest (hash : Interpretation) (epoch : Epoch) (message : ByteArray) : Hash32 :=
  let digest := hash epoch.personalization message
  Hash32.ofWireBytes32 digest.val digest.property

/-- Parent semantics applies equally to perfect joins and temporary bagging
nodes. The digest commits to both children's complete canonical node bytes. -/
def parentValue (hash : Interpretation) (epoch : Epoch) (left right : Node) : Node :=
  sourceParent left right
    (historyDigest hash epoch (sourceBytes epoch.format left ++ sourceBytes epoch.format right))

/-- A perfect subtree covers its chronological leaves exactly. No frontier
algorithm, cache limit, index arithmetic or encoded-byte checks define its shape. -/
inductive Perfect (hash : Interpretation) (epoch : Epoch) : Nat → List Node → Node → Prop where
  | leaf : Perfect hash epoch 0 [leaf] leaf
  | join : Perfect hash epoch level older left → Perfect hash epoch level newer right →
      Perfect hash epoch (level + 1) (older ++ newer) (parentValue hash epoch left right)

/-- Exact source decomposition, newest peak first. The inductive order uses a
strict lower bound on each next (older) peak; each node occupies precisely its
perfect-subtree interval in the persistent postorder stream. -/
inductive SourcePeaks (hash : Interpretation) (epoch : Epoch) :
    Nat → List Node → Nat → List Peak → Prop where
  | nil : SourcePeaks hash epoch lower [] 0 []
  | cons : lower ≤ level → Perfect hash epoch level newer node →
      SourcePeaks hash epoch (level + 1) older count peaks →
      SourcePeaks hash epoch lower (older ++ newer) (count + perfectNodes level)
        (⟨⟨older.length, level, count + perfectNodes level - 1⟩, node⟩ :: peaks)

/-- Ancestry is a premise about an ordered sequence, not a property inferred from
self-consistent supplied cache bytes. Leaf metadata binding is a separate relation. -/
structure SourceFrontier (hash : Interpretation) (epoch : Epoch) (leaves : List Node)
    (frontier : Frontier) : Prop where
  leafCount : frontier.leafCount = leaves.length
  peaks : SourcePeaks hash epoch 0 leaves frontier.nodeCount frontier.peaks.reverse

/-- The bag step is left associated. The accumulator is always the older child. -/
inductive SourceBag (hash : Interpretation) (epoch : Epoch) : Node → List Peak → Node → Prop where
  | nil : SourceBag hash epoch accumulator [] accumulator
  | cons : SourceBag hash epoch (parentValue hash epoch accumulator next.node) rest result →
      SourceBag hash epoch accumulator (next :: rest) result

/-- No empty root; hash the serialized bagged node once more. This relation
checks the root of the given peaks but makes no claim about their ancestry. -/
def SourceRoot (hash : Interpretation) (epoch : Epoch) (frontier : Frontier) (root : Hash32) : Prop :=
  ∃ first rest bagged, frontier.peaks = first :: rest ∧
    SourceBag hash epoch first.node rest bagged ∧
    root = historyDigest hash epoch (sourceBytes epoch.format bagged)

/-- A sufficient compact-size domain for a new append: every perfect subtree
ending at the new leaf is representable. Work arithmetic is in `sourceParent`;
this premise concerns serialized metadata, not mathematical tree validity. -/
def AppendFits (hash : Interpretation) (epoch : Epoch) (leaves : List Node) (leaf : Node) : Prop :=
  ∀ (earlier segment : List Node) (level : Nat) (node : Node),
    earlier ++ segment = leaves ++ [leaf] → Perfect hash epoch level segment node →
    Node.Fits epoch.format node

/-- Compact-size domain for left bagging and final node serialization. -/
inductive BagFits (hash : Interpretation) (epoch : Epoch) : Node → List Peak → Prop where
  | nil : Node.Fits epoch.format accumulator → BagFits hash epoch accumulator []
  | cons : Node.Fits epoch.format accumulator → Node.Fits epoch.format next.node →
      BagFits hash epoch (parentValue hash epoch accumulator next.node) rest →
      BagFits hash epoch accumulator (next :: rest)

end Zcash.Commitments.History
