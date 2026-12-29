module

public import Zcash.Validation.Historical.SproutConstructionProofs

@[expose] public section

namespace Zcash.Chain.Historical.SproutLifecycle

open Zcash.Types (Hash32)
open Zcash.Validation.Historical
open SproutConstruction
open SproutSource (Occurrence)

/-- Replay only the map updates, using the exact typed outputs of the rows.
At a transaction boundary the previous map is discarded before insertion. -/
def saveRow (prev : Option Nat × Intermediates) (row : TraceRow) : Option Nat × Intermediates :=
  (some row.source.txIndex,
    (activeFor prev.1 row.source.txIndex prev.2).insert row.output.state.root
      (row.source.joinSplitIndex, row.output))

def savedRows (rows : List TraceRow) : Option Nat × Intermediates :=
  rows.foldl saveRow (none, ∅)

/-- Intermediate lookup is tested before parent lookup and uses the latest
stored value, including when a root repeats. -/
def SelectedAt (parent : SproutState) (rows : List TraceRow) (index : Nat) (row : TraceRow) : Prop :=
  let saved := savedRows (rows.take index)
  Selected parent (activeFor saved.1 row.source.txIndex saved.2) row.source row.origin row.input

/-- Follow the exact selected input, not a reconstruction from all preceding
outputs. Each intermediate step refers to a strictly earlier original row in
this transaction and extends its lineage by that row's own two outputs. -/
inductive TraceInput {α : Type} (parent : SproutState) (retained : TreeState → List α → Prop)
    (pair : Nat → Occurrence → List α) (rows : List TraceRow) : Nat → TraceRow → List α → Prop where
  | parent {index row tags} :
      SelectedAt parent rows index row → row.origin = .parent →
      parent.anchors[row.source.description.scalars.anchor]? = some row.input.state →
      row.input.state.root = row.source.description.scalars.anchor →
      retained row.input.state tags → TraceInput parent retained pair rows index row tags
  | intermediate {index row j producer tags} :
      SelectedAt parent rows index row →
      row.origin = .intermediate producer.source.joinSplitIndex →
      rows[j]? = some producer → j < index → producer.source.txIndex = row.source.txIndex →
      producer.output.state.root = row.source.description.scalars.anchor → producer.output = row.input →
      TreeExtension producer.input producer.source.leaves producer.output →
      TraceInput parent retained pair rows j producer tags →
      TraceInput parent retained pair rows index row (tags ++ pair j producer.source)

theorem TraceInput.selected {α parent retained pair rows index row tags}
    (lineage : @TraceInput α parent retained pair rows index row tags) :
    SelectedAt parent rows index row := by
  cases lineage <;> assumption

theorem TraceInput.parentBase {α parent retained pair rows index row tags}
    (lineage : @TraceInput α parent retained pair rows index row tags) (origin : row.origin = .parent) :
    retained row.input.state tags := by
  cases lineage with
  | parent _ _ _ _ base => exact base
  | intermediate _ picked _ _ _ _ _ _ _ =>
      rw [origin] at picked
      contradiction

theorem TraceInput.root {α parent retained pair rows index row tags}
    (lineage : @TraceInput α parent retained pair rows index row tags) :
    row.input.state.root = row.source.description.scalars.anchor := by
  cases lineage with
  | parent _ _ _ root _ => exact root
  | intermediate _ _ _ _ _ root eq _ _ => exact eq ▸ root

theorem TraceInput.interprets {α parent retained pair rows index row tags}
    (lineage : @TraceInput α parent retained pair rows index row tags) (commitment : α → Hash32)
    (retainedTree : ∀ {state tags}, retained state tags → TreeInterprets state (tags.map commitment))
    (pairLeaves : ∀ index site, (pair index site).map commitment = site.leaves) :
    TreeInterprets row.input.state (tags.map commitment) := by
  induction lineage with
  | parent _ _ _ _ base => exact retainedTree base
  | intermediate _ _ _ _ _ _ same step _ ih =>
      rw [← same, List.map_append, pairLeaves]
      exact step.interprets ih

/-- Each local position came from the selected retained base or from an
ancestor on the same-transaction trace. Membership in the global stream (even
in the same transaction) is not sufficient for membership in this lineage. -/
theorem TraceInput.provenance {α parent retained pair rows index row tags}
    (lineage : @TraceInput α parent retained pair rows index row tags) {tag : α} (member : tag ∈ tags) :
    (∃ state base, retained state base ∧ tag ∈ base) ∨
      ∃ j producer, rows[j]? = some producer ∧ j < index ∧ producer.source.txIndex = row.source.txIndex ∧
        tag ∈ pair j producer.source := by
  induction lineage with
  | parent _ _ _ _ base => exact .inl ⟨_, _, base, member⟩
  | intermediate _ _ atProducer earlier same _ _ _ _ ih =>
      rcases List.mem_append.mp member with fromInput | fresh
      · rcases ih fromInput with base | ⟨k, ancestor, atAncestor, before, sameTx, original⟩
        · exact .inl base
        · exact .inr ⟨k, ancestor, atAncestor, Nat.lt_trans before earlier, sameTx.trans same, original⟩
      · exact .inr ⟨_, _, atProducer, earlier, same, fresh⟩

private def SavedLineage {α : Type} (parent : SproutState) (retained : TreeState → List α → Prop)
    (pair : Nat → Occurrence → List α) (rows : List TraceRow) (next : Nat)
    (tx : Option Nat) (saved : Intermediates) : Prop :=
  ∀ key ordinal value, saved[key]? = some (ordinal, value) →
    ∃ j producer tags, rows[j]? = some producer ∧ j < next ∧ some producer.source.txIndex = tx ∧
      producer.source.joinSplitIndex = ordinal ∧ producer.output.state.root = key ∧ producer.output = value ∧
      TreeExtension producer.input producer.source.leaves producer.output ∧
      TraceInput parent retained pair rows j producer tags

private theorem SavedLineage.active {α parent retained pair rows next tx saved}
    (known : @SavedLineage α parent retained pair rows next tx saved) (current : Nat) :
    SavedLineage parent retained pair rows next (some current) (activeFor tx current saved) := by
  by_cases same : tx = some current
  · subst tx
    simpa [activeFor] using known
  · intro key ordinal value found
    simp [activeFor, same] at found

private theorem SavedLineage.insert {α parent retained pair rows next tx saved}
    (known : @SavedLineage α parent retained pair rows next (some tx) saved)
    {row : TraceRow} {tags : List α} (same : row.source.txIndex = tx) (indexed : rows[next]? = some row)
    (extension : TreeExtension row.input row.source.leaves row.output)
    (input : TraceInput parent retained pair rows next row tags) :
    SavedLineage parent retained pair rows (next + 1) (some tx)
      (saved.insert row.output.state.root (row.source.joinSplitIndex, row.output)) := by
  intro key ordinal value found
  rw [Std.TreeMap.getElem?_insert] at found
  split at found
  · rename_i equal
    obtain rfl := Std.LawfulEqCmp.eq_of_compare equal
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
    exact ⟨next, row, tags, indexed, Nat.lt_succ_self _, congrArg some same, rfl, rfl, rfl, extension, input⟩
  · obtain ⟨j, producer, tags, atProducer, before, rest⟩ := known key ordinal value found
    exact ⟨j, producer, tags, atProducer, Nat.lt_succ_of_lt before, rest⟩

private theorem traceInput_go {α parent tx saved sources rows}
    (trace : TraceSource parent tx saved sources rows)
    {retained : TreeState → List α → Prop} {pair : Nat → Occurrence → List α}
    (lookup : ∀ (key : Hash32) state, parent.anchors[key]? = some state → ∃ tags, retained state tags)
    {full : List TraceRow} {priorRows : List TraceRow} (decompose : full = priorRows ++ rows)
    (replay : savedRows priorRows = (tx, saved))
    (known : SavedLineage parent retained pair full priorRows.length tx saved)
    {index : Nat} {row : TraceRow} (indexed : rows[index]? = some row) :
    ∃ tags, TraceInput parent retained pair full (priorRows.length + index) row tags := by
  induction trace generalizing priorRows index row with
  | nil => simp at indexed
  | @cons tx saved source sources input origin output rows selected extension tail ih =>
      let first : TraceRow := ⟨source, origin, input, output⟩
      have atFirst : full[priorRows.length]? = some first := by
        rw [decompose, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      have exactSelection : SelectedAt parent full priorRows.length first := by
        have cut : full.take priorRows.length = priorRows := by simp [decompose]
        simpa [SelectedAt, cut, replay, first] using selected
      have active := known.active source.txIndex
      have localInput : ∃ tags, TraceInput parent retained pair full priorRows.length first tags := by
        cases selected with
        | parent _ found root _ =>
            obtain ⟨tags, base⟩ := lookup _ _ found
            exact ⟨tags, .parent exactSelection rfl found root base⟩
        | intermediate found _ =>
            obtain ⟨j, producer, tags, atProducer, earlier, sameTx, ordinal, root, value, step, ancestry⟩ :=
              active _ _ _ found
            exact ⟨_, .intermediate exactSelection (congrArg InputOrigin.intermediate ordinal.symm)
              atProducer earlier (Option.some.inj sameTx) root value step ancestry⟩
      cases index with
      | zero =>
          have eq : first = row := by simpa [first] using indexed
          simpa only [Nat.add_zero, ← eq] using localInput
      | succ index =>
          obtain ⟨tags, inputLineage⟩ := localInput
          have shifted : full = (priorRows ++ [first]) ++ rows := by simpa [List.append_assoc, first] using decompose
          have savedNext : savedRows (priorRows ++ [first]) = (some source.txIndex,
              (activeFor tx source.txIndex saved).insert output.state.root (source.joinSplitIndex, output)) := by
            rw [show savedRows (priorRows ++ [first]) = saveRow (savedRows priorRows) first by
              simp [savedRows, List.foldl_append], replay]
            rfl
          have next := active.insert rfl atFirst extension inputLineage
          have shiftedKnown : SavedLineage parent retained pair full (priorRows ++ [first]).length
              (some source.txIndex)
              ((activeFor tx source.txIndex saved).insert output.state.root (source.joinSplitIndex, output)) := by
            simpa [first] using next
          simpa [Nat.add_assoc, Nat.add_comm index 1] using
            ih shifted savedNext shiftedKnown (by simpa using indexed)

/-- Lift the actual operational trace to tagged lineage without modifying its
state, trusting a native adapter, or comparing tree roots for identity. -/
theorem traceInput_at {α parent sources rows} (trace : TraceSource parent none ∅ sources rows)
    {retained : TreeState → List α → Prop} (pair : Nat → Occurrence → List α)
    (lookup : ∀ (key : Hash32) state, parent.anchors[key]? = some state → ∃ tags, retained state tags)
    {index : Nat} {row : TraceRow} (indexed : rows[index]? = some row) :
    ∃ tags, TraceInput parent retained pair rows index row tags := by
  simpa using traceInput_go trace (pair := pair) lookup (priorRows := []) (full := rows) rfl rfl
    (by intro key ordinal value found; simp at found) indexed

end Zcash.Chain.Historical.SproutLifecycle
