module

public import Zcash.Chain.Historical.BranchSpec

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical Zcash.Primitives Zcash.Types

/-- Canonically ordered key/value enumerations are used for maps, not the
representation of their balanced trees. In particular values are significant. -/
def SproutEq (a b : SproutState) : Prop :=
  a.current = b.current ∧ a.anchors.toList = b.anchors.toList ∧
  a.nullifiers.toList = b.nullifiers.toList ∧ a.valueBalance = b.valueBalance

instance (a b : SproutState) : Decidable (SproutEq a b) := by
  unfold SproutEq
  infer_instance

def NotePoolEq (a b : NotePoolState) : Prop :=
  a.active = b.active ∧ a.current = b.current ∧
  a.anchors.toList = b.anchors.toList ∧
  a.nullifiers.toList = b.nullifiers.toList ∧ a.valueBalance = b.valueBalance

instance (a b : NotePoolState) : Decidable (NotePoolEq a b) := by
  unfold NotePoolEq
  infer_instance

/-- Equality of these ordered enumerations is exactly the library's
representation-independent finite-map equivalence, including all values. -/
theorem mapEnumeration_iff_equiv {α β : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] (a b : Std.TreeMap α β cmp) :
    a.toList = b.toList ↔ Std.TreeMap.Equiv a b :=
  Std.TreeMap.equiv_iff_toList_eq.symm

/-- Complete consensus observation. The stored history and trees are compared
in full, including serialized frontier and peak bytes; the prefix retains both
block identity and original-byte digest. Operational generations are separate. -/
def ConsensusEq (a b : State) : Prop :=
  a.profile = b.profile ∧ a.height = b.height ∧ a.tip = b.tip ∧
  a.chainWork = b.chainWork ∧ a.headers = b.headers ∧
  a.utxos.toList = b.utxos.toList ∧ SproutEq a.sprout b.sprout ∧
  NotePoolEq a.sapling b.sapling ∧ NotePoolEq a.orchard b.orchard ∧
  NotePoolEq a.ironwood b.ironwood ∧ a.history = b.history ∧
  a.transparentValueBalance = b.transparentValueBalance ∧
  a.deferredValueBalance = b.deferredValueBalance ∧
  a.nsmValueBalance = b.nsmValueBalance ∧ a.prefix.toList = b.prefix.toList

instance (a b : State) : Decidable (ConsensusEq a b) := by
  unfold ConsensusEq
  infer_instance

theorem ConsensusEq.refl (s : State) : ConsensusEq s s := by
  simp [ConsensusEq, SproutEq, NotePoolEq]

theorem ConsensusEq.profile {a b : State} (h : ConsensusEq a b) : a.profile = b.profile := h.1

def sameState (a b : State) : Bool := decide (ConsensusEq a b)

@[simp] theorem sameState_iff {a b : State} : sameState a b = true ↔ ConsensusEq a b := by
  simp [sameState]

/-- The two actual values at a coordinate. This also retains noninvertible
before-images such as a truncated header window or a replaced history epoch. -/
def images {α : Type} (field : State → α) (e : Edge) : α × α :=
  (field e.before, field e.after)

/-- Pointwise finite-map image, including absence and the entire stored value.
A key belongs to the exact net footprint iff its two options differ. -/
def mapImages {κ ν : Type} (lookup : State → κ → Option ν) (e : Edge) (key : κ) :
    Option ν × Option ν := (lookup e.before key, lookup e.after key)

def changed {κ ν : Type} (lookup : State → κ → Option ν) (e : Edge) (key : κ) : Prop :=
  (mapImages lookup e key).1 ≠ (mapImages lookup e key).2

theorem unchanged_iff {κ ν : Type} (lookup : State → κ → Option ν) (e : Edge) (key : κ) :
    ¬ changed lookup e key ↔ lookup e.before key = lookup e.after key := by
  simp [changed, mapImages]

theorem images_before {α : Type} (field : State → α) (e : Edge) :
    (images field e).1 = field e.before := rfl

theorem images_after {α : Type} (field : State → α) (e : Edge) :
    (images field e).2 = field e.after := rfl

theorem mapImages_before {κ ν : Type} (lookup : State → κ → Option ν) (e : Edge) (key : κ) :
    (mapImages lookup e key).1 = lookup e.before key := rfl

theorem mapImages_after {κ ν : Type} (lookup : State → κ → Option ν) (e : Edge) (key : κ) :
    (mapImages lookup e key).2 = lookup e.after key := rfl

def utxoAt (s : State) (k : OutPoint) := s.utxos[k]?
def sproutAnchorAt (s : State) (k : Hash32) := s.sprout.anchors[k]?
def sproutNullifierAt (s : State) (k : Hash32) := s.sprout.nullifiers[k]?
def saplingAnchorAt (s : State) (k : Hash32) := s.sapling.anchors[k]?
def saplingNullifierAt (s : State) (k : Hash32) := s.sapling.nullifiers[k]?
def orchardAnchorAt (s : State) (k : Hash32) := s.orchard.anchors[k]?
def orchardNullifierAt (s : State) (k : Hash32) := s.orchard.nullifiers[k]?
def ironwoodAnchorAt (s : State) (k : Hash32) := s.ironwood.anchors[k]?
def ironwoodNullifierAt (s : State) (k : Hash32) := s.ironwood.nullifiers[k]?
def prefixAt (s : State) (k : Nat) := s.prefix[k]?

/-- An accepted event is retained intact, including original bytes, generation,
receipts and completion. The source relation binds both state images to the real
checked transition. A journal is not evidence that an imported snapshot is
trusted, nor does the net footprint replace the ordered transaction events. -/
structure Journal (sha : Sha256.Interpretation) (hash : Blake2b256.Interpretation)
    (edge : Edge) : Prop where
  source : SourceEdge sha hash edge

theorem journal_of_source {sha hash edge} (h : SourceEdge sha hash edge) :
    Journal sha hash edge := ⟨h⟩

/-- The journal's after image satisfies the validator's independent completion
rules, not merely an equation between two caller-supplied states. -/
theorem Journal.completion {sha hash edge} (j : Journal sha hash edge) :
    SourceCompletionRules edge.result.checked.scope.prepared edge.result.completion edge.after :=
  j.source.2.2.2.2

/-- The parent image is exactly the state used by checked preparation. -/
theorem Journal.parent {sha hash edge} (j : Journal sha hash edge) :
    edge.result.checked.scope.prepared.before = edge.before :=
  j.source.1.binding.1

/-- The original validator's installation laws govern the full observed pair;
the pool laws remain independent even when root bytes coincide. -/
theorem Journal.effects {sha hash edge} (j : Journal sha hash edge) :
    SourceCompletionEffects edge.result.prepared edge.result.completion edge.after ∧
    SourceOrchardEffects edge.result.prepared edge.result.completion edge.after ∧
    SourceIronwoodEffects edge.result.prepared edge.result.completion edge.after := by
  rcases j.completion with ⟨_, _, _, _, _, _, _, _, _, effects, orchard,
    _, _, _, _, _, ironwood, _⟩
  exact ⟨effects, orchard, ironwood⟩

theorem Journal.profile_preserved {sha hash edge} (j : Journal sha hash edge) :
    edge.after.profile = edge.before.profile := by
  have h := j.effects.1.1
  change edge.after.profile = edge.result.checked.scope.prepared.before.profile at h
  rw [j.parent] at h
  exact h

/-- No unaffected field or map key is dropped: every projection is read from
the same two source-bound states, including all noninvertible before-images. -/
theorem Journal.fieldImages {sha hash edge} (_j : Journal sha hash edge)
    {α : Type} (field : State → α) :
    images field edge = (field edge.before, field edge.after) := rfl

theorem Journal.keyImages {sha hash edge} (_j : Journal sha hash edge)
    {κ ν : Type} (lookup : State → κ → Option ν) (key : κ) :
    mapImages lookup edge key = (lookup edge.before key, lookup edge.after key) := rfl

/-- Net images are determined by the accepted preparation, not by set
subtraction. In particular, even a repeated Sprout root has an old *value*.
The full ordered transaction stream remains in the source projection. -/
theorem Journal.mapEffects {sha hash edge} (j : Journal sha hash edge)
    (out : OutPoint) (key : Hash32) (height : Nat) :
    let p := edge.result.prepared
    let c := edge.result.completion
    let s := edge.before
    let next : PrefixEntry := ⟨s.height + 1, p.block.hash, p.block.rawSha256⟩
    mapImages utxoAt edge out = (s.utxos[out]?, p.candidateUtxos[out]?) ∧
    mapImages sproutAnchorAt edge key =
      (s.sprout.anchors[key]?, (s.sprout.anchors.insert c.sprout.root c.sprout)[key]?) ∧
    mapImages sproutNullifierAt edge key = (s.sprout.nullifiers[key]?, p.candidateSproutNullifiers[key]?) ∧
    mapImages saplingAnchorAt edge key =
      (s.sapling.anchors[key]?, (s.sapling.anchors.insert c.sapling.root c.sapling.root)[key]?) ∧
    mapImages saplingNullifierAt edge key = (s.sapling.nullifiers[key]?, p.candidateSaplingNullifiers[key]?) ∧
    mapImages orchardAnchorAt edge key = (s.orchard.anchors[key]?, if p.era.hasOrchard then
      (s.orchard.anchors.insert c.orchard.root c.orchard.root)[key]? else s.orchard.anchors[key]?) ∧
    mapImages orchardNullifierAt edge key = (s.orchard.nullifiers[key]?,
      if p.era.hasOrchard then p.candidateOrchardNullifiers[key]? else s.orchard.nullifiers[key]?) ∧
    mapImages ironwoodAnchorAt edge key = (s.ironwood.anchors[key]?, if p.era.hasIronwood then
      (s.ironwood.anchors.insert c.ironwood.root c.ironwood.root)[key]? else s.ironwood.anchors[key]?) ∧
    mapImages ironwoodNullifierAt edge key = (s.ironwood.nullifiers[key]?,
      if p.era.hasIronwood then p.candidateIronwoodNullifiers[key]? else s.ironwood.nullifiers[key]?) ∧
    mapImages prefixAt edge height = (s.prefix[height]?, (s.prefix.insert (s.height + 1) next)[height]?) := by
  obtain ⟨effects, orchard, ironwood⟩ := j.effects
  obtain ⟨_, _, _, _, _, coins, _, sa, sn, _, _, _, za, zn, _, _, _, ancestry, _⟩ := effects
  have parent : edge.result.prepared.before = edge.before := j.parent
  obtain ⟨_, _, o⟩ := orchard
  obtain ⟨_, _, i⟩ := ironwood
  dsimp only
  simp only [mapImages, utxoAt, sproutAnchorAt, sproutNullifierAt, saplingAnchorAt, saplingNullifierAt,
    orchardAnchorAt, orchardNullifierAt, ironwoodAnchorAt, ironwoodNullifierAt, prefixAt,
    coins, sa, sn, za, zn, ancestry, parent, true_and]
  split at o <;> split at i <;> simp_all only [↓reduceIte, true_and, and_true, Prod.mk.injEq, and_self] <;> grind

/-- An ordered edit keeps both images; unlike a net map difference it retains
intermediate create/consume and repeated-key occurrences. -/
structure Edit (α : Type) where
  before : α
  after : α

/-- Consecutive edits must agree at the shared boundary. -/
inductive EditChain {α : Type} : α → List (Edit α) → α → Prop where
  | nil (value : α) : EditChain value [] value
  | cons {start middle finish : α} {rest : List (Edit α)} :
      EditChain middle rest finish →
      EditChain start (⟨start, middle⟩ :: rest) finish

/-- Concatenation is an exact consolidation: the boundary is checked while
the original ordered events remain available in the list. -/
theorem EditChain.append {α : Type} {a b c : α} {xs ys : List (Edit α)}
    (left : EditChain a xs b) (right : EditChain b ys c) :
    EditChain a (xs ++ ys) c := by
  induction left with
  | nil => simpa using right
  | cons _ ih => simpa using EditChain.cons (ih right)

end Zcash.Chain.Historical.Branch
