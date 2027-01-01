module

public import Zcash.Validation.Historical.SproutConstructionProofs

@[expose] public section

namespace Zcash.Validation.Historical.SproutConstruction

open Zcash.Types (Hash32)
open Zcash.Pools.Sprout
open Zcash.Pools.Orchard.NoteTree (Tip interval capacity)
open SproutSource (Occurrence)

/-- Root and count independently describe the same ordered prefix as the
structural frontier. Neither metadata field is obtained by reading a cache. -/
structure FrontierModel (value : TreeValue) (leaves : List Hash32) : Prop where
  represents : NoteTree.Represents value.tree leaves
  root : value.state.root = NoteTree.referenceRoot leaves
  count : value.state.leafCount = leaves.length

theorem FrontierModel.of_tree (tree : NoteTree.Tree) {leaves : List Hash32}
    (represented : NoteTree.Represents tree leaves) : FrontierModel ⟨treeState tree, tree⟩ leaves :=
  ⟨represented, NoteTree.root_represents represented, NoteTree.represents_count represented⟩

private theorem FrontierModel.interprets {value leaves} (model : FrontierModel value leaves)
    (readable : NoteTree.Codec.Readable value.state.frontier value.tree) : TreeInterprets value.state leaves :=
  ⟨value.tree, readable, model.represents, model.root, model.count⟩

/-- Input caches may use any admitted encoding; the successor uses the
canonical grammar. The old and new paths represent the same ordered prefix
before and after the specified suffix, not the result of an append call. -/
structure FrontierExtension (input : TreeValue) (leaves : List Hash32) (output : TreeValue) : Prop where
  readable : NoteTree.Codec.Readable input.state.frontier input.tree
  canonical : NoteTree.Codec.Canonical output.state.frontier output.tree
  ordered : ∃ earlier, FrontierModel input earlier ∧ FrontierModel output (earlier ++ leaves)

theorem FrontierExtension.room {input leaves output} (source : FrontierExtension input leaves output) :
    input.state.leafCount + leaves.length ≤ NoteTree.capacity := by
  obtain ⟨earlier, start, finish⟩ := source.ordered
  simpa only [start.count, List.length_append] using NoteTree.represents_capacity finish.represents

/-- A fixed ordered prefix determines the rightmost path, without assuming
injectivity of the compression function or of the root. -/
private theorem rightParts {merge : Nat → α → α → α} {unfilled : α} {h : Nat}
    {sibling : α} {child : Tip α h} {leaves : List α}
    (rep : (Tip.right sibling child).Represents merge unfilled leaves) :
    sibling = interval merge unfilled h (leaves.take (capacity h)) ∧
      child.Represents merge unfilled (leaves.drop (capacity h)) := by
  cases rep with
  | right full tail =>
      rw [List.take_left' full, List.drop_left' full]
      exact ⟨rfl, tail⟩

private theorem tipUnique {merge : Nat → α → α → α} {unfilled : α} {h : Nat}
    {first second : Tip α h} {leaves : List α} (a : first.Represents merge unfilled leaves)
    (b : second.Represents merge unfilled leaves) : first = second := by
  induction h generalizing leaves with
  | zero => cases a; cases b; rfl
  | succ h ih =>
      cases first with
      | left l =>
          cases second with
          | left r =>
              cases a with
              | left a =>
                  cases b with
                  | left b => exact congrArg Tip.left (ih a b)
          | right _ r =>
              have sizes := a.length.symm.trans b.length
              have within := l.position_lt
              simp only [Tip.position] at sizes
              omega
      | right _ l =>
          cases second with
          | left r =>
              have sizes := a.length.symm.trans b.length
              have within := r.position_lt
              simp only [Tip.position] at sizes
              omega
          | right _ r =>
              obtain ⟨eqA, a⟩ := rightParts a
              obtain ⟨eqB, b⟩ := rightParts b
              rw [eqA, eqB, ih a b]

private theorem frontierUnique {first second : NoteTree.Tree} {leaves : List Hash32}
    (a : NoteTree.Represents first leaves) (b : NoteTree.Represents second leaves) : first = second := by
  cases first <;> cases second
  · rfl
  · have sizes := (NoteTree.represents_count a).trans (NoteTree.represents_count b).symm
    change 0 = _ + 1 at sizes
    omega
  · have sizes := (NoteTree.represents_count a).trans (NoteTree.represents_count b).symm
    change _ + 1 = 0 at sizes
    omega
  · exact congrArg some (tipUnique a b)

/-- Capacity suffices to obtain the independent successor relation for any
represented input. In particular no caller must exhibit a successful append. -/
theorem FrontierExtension.progress {input earlier leaves} (model : FrontierModel input earlier)
    (readable : NoteTree.Codec.Readable input.state.frontier input.tree)
    (room : input.state.leafCount + leaves.length ≤ NoteTree.capacity) :
    ∃ output, FrontierExtension input leaves output := by
  have space : NoteTree.count input.tree + leaves.length ≤ NoteTree.capacity := by
    rwa [NoteTree.represents_count model.represents, ← model.count]
  obtain ⟨next, written, _⟩ := NoteTree.append_progress space
  exact ⟨⟨treeState next, next⟩, readable, NoteTree.Codec.encode_canonical next,
    earlier, model, FrontierModel.of_tree next (NoteTree.append_represents model.represents written)⟩

theorem FrontierExtension.realize {input leaves output} (source : FrontierExtension input leaves output) :
    TreeExtension input leaves output := by
  obtain ⟨earlier, start, finish⟩ := source.ordered
  have count : NoteTree.count input.tree = input.state.leafCount :=
    (NoteTree.represents_count start.represents).trans start.count.symm
  have space : NoteTree.count input.tree + leaves.length ≤ NoteTree.capacity := count.symm ▸ source.room
  obtain ⟨next, written, _⟩ := NoteTree.append_progress space
  have equal := frontierUnique (NoteTree.append_represents start.represents written) finish.represents
  rw [equal] at written
  have root := finish.root.trans (NoteTree.root_represents finish.represents).symm
  have bytes := (NoteTree.Codec.encode_of_canonical source.canonical).symm
  have size := finish.count.trans (NoteTree.represents_count finish.represents).symm
  have encoded : output.state = treeState output.tree := by
    rcases output with ⟨⟨_, _, _⟩, _⟩
    simp only [treeState, TreeState.mk.injEq]
    exact ⟨root, bytes, size⟩
  exact ⟨⟨NoteTree.Codec.read_iff.mpr source.readable,
      (NoteTree.root_represents start.represents).trans start.root.symm, count⟩, encoded,
    written, by rw [finish.count, start.count, List.length_append],
    by rw [finish.count]; exact NoteTree.represents_capacity finish.represents,
    fun _ rep => NoteTree.append_represents rep written⟩

/-- In a transaction, the newest earlier output at the root shadows the
retained anchor. Snapshots and the selected producer ordinal are exact. -/
inductive AnchorChoice (parent : SproutState) (active : Intermediates) (source : Occurrence) :
    InputOrigin → TreeValue → Prop where
  | retained {input : TreeValue} :
      active[source.description.scalars.anchor]? = none →
      parent.anchors[source.description.scalars.anchor]? = some input.state →
      input.state.root = source.description.scalars.anchor → AnchorChoice parent active source .parent input
  | earlier {index : Nat} {input : TreeValue} :
      active[source.description.scalars.anchor]? = some (index, input) →
      AnchorChoice parent active source (.intermediate index) input

/-- Chronological anchor choice and ordered two-leaf extension on the original
occurrences. Transaction changes reset the map; only previous rows fill it. -/
inductive FrontierTrace (parent : SproutState) :
    Option Nat → Intermediates → List Occurrence → List TraceRow → Prop where
  | nil : FrontierTrace parent tx saved [] []
  | cons {tx saved source sources input origin output rows} :
      AnchorChoice parent (activeFor tx source.txIndex saved) source origin input →
      FrontierExtension input source.leaves output →
      FrontierTrace parent (some source.txIndex)
        ((activeFor tx source.txIndex saved).insert output.state.root (source.joinSplitIndex, output)) sources rows →
      FrontierTrace parent tx saved (source :: sources) (⟨source, origin, input, output⟩ :: rows)

theorem FrontierTrace.realize {parent tx saved sources rows} (trace : FrontierTrace parent tx saved sources rows) :
    TraceSource parent tx saved sources rows := by
  induction trace with
  | nil => exact .nil
  | cons choice step _ tail =>
      have extension := step.realize
      exact .cons (by
        cases choice with
        | retained absent found root => exact .parent absent found root extension.inputReadback
        | earlier found => exact .intermediate found extension.inputReadback) extension tail

/-- The global ordered stream extends the current tree, not an anchor. With
no occurrences, preserve the original bytes; its interpretation also admits
the subsequent writer boundary. -/
inductive FrontierCurrent (before : TreeState) : List Occurrence → TreeState → Prop where
  | unchanged {earlier} : TreeInterprets before earlier → FrontierCurrent before [] before
  | extended {source sources input output} :
      input.state = before → FrontierExtension input (SproutSource.leaves (source :: sources)) output →
      FrontierCurrent before (source :: sources) output.state

theorem FrontierCurrent.parent {before sources after} (current : FrontierCurrent before sources after) :
    ∃ earlier, TreeInterprets before earlier := by
  cases current with
  | unchanged known => exact ⟨_, known⟩
  | extended base step =>
      obtain ⟨earlier, start, _⟩ := step.ordered
      exact ⟨earlier, base ▸ start.interprets step.readable⟩

theorem FrontierCurrent.realize {before sources after} (current : FrontierCurrent before sources after) :
    CurrentSource before sources after := by
  cases current with
  | unchanged => exact .unchanged
  | extended base step => exact .extended base step.realize

theorem CurrentSource.execute {before after sources} (current : CurrentSource before sources after) :
    appendCurrent before sources = .ok after := by
  cases current with
  | unchanged => rfl
  | @extended source sources input output parent step =>
    have checked : readTree before = .ok input.tree := by
      rw [← parent]
      exact NoteTree.checked_iff.mpr ⟨NoteTree.Codec.read_iff.mp step.inputReadback.read,
        step.inputReadback.count, step.inputReadback.root⟩
    simp [appendCurrent, checked, step.append, step.encoded, bind, Except.bind, pure, Except.pure,
      Except.mapError]

/-- Independent global and interstitial Sprout frontiers, indexed by the
original occurrence manifest and by the proposed successor. -/
structure FrontierSource (parent : SproutState) (sources : List Occurrence) (result : Result) : Prop where
  current : FrontierCurrent parent.current sources result.current
  trace : FrontierTrace parent none ∅ sources result.rows

/-- Lower the independent frontiers to the existing operational proof. The
original preparation and fold supply the manifest and count guards. -/
theorem FrontierSource.planSource {sha blake state cursor time scope result}
    (source : FrontierSource scope.prepared.before.sprout
      (SproutSource.fromOriginal scope.commitments.projection) result)
    (original : MixedBlockValidation.PreparedSource sha blake state cursor time scope)
    (fold : SourcePreparedFold scope.prepared.before scope.prepared.block scope.prepared) :
    PlanSource scope result := by
  have fields := SproutSource.mixed_fieldsAgree original.commitments.projection
  rw [← original.binding.2.1] at fields
  exact ⟨original.binding.2.1, SproutSource.triples_of_fieldsAgree fields,
    SproutSource.prepared_count original (original.binding.1 ▸ fold), source.current.realize, source.trace.realize⟩

end Zcash.Validation.Historical.SproutConstruction
