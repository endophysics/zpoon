module

public import Zcash.Chain.Historical.Monetary.SproutInventoryCore
public import Zcash.Chain.Historical.SproutLifecycle.InventorySource

@[expose] public section

namespace Zcash.Chain.Historical.Monetary.SproutInventory

open Branch Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open MixedBlockValidation
open Zcash.Pools.Sprout Zcash.Pools.Sprout.Statement

variable {p : Interpreters} {script : ScriptLocal.Profile} {native : HistoricalPrimitives}
  {circuit : JoinSplitPlan.CircuitModel} {sha512 : Ed25519.Sha512} {path : Path}

/-- The accounting inventory tracks openings at immutable tree occurrences;
spending does not remove a leaf from any tree or anchor. -/
def Tracked (path : Path) (inventory : SproutInventory) : Prop :=
  ∀ held ∈ inventory, held.origin.Created path ∧ held.note.commitment = held.origin.commitment

/-- Every live note was created before this global insertion index. -/
def BeforePosition (position : Nat) (inventory : SproutInventory) : Prop :=
  ∀ held ∈ inventory, held.origin.globalIndex < position

private theorem BeforePosition.excludes {position : Nat} {inventory : SproutInventory} {tag : TaggedLeaf}
    (past : BeforePosition position inventory) (later : position ≤ tag.globalIndex) :
    tag ∉ inventory.map SproutHolding.origin := by
  intro member
  obtain ⟨held, atInventory, same⟩ := List.mem_map.mp member
  exact Nat.not_lt_of_ge later (same ▸ past held atInventory)

/-- Binds both monetary and non-monetary old slots to their selected witness,
original serial number, and actual local path position when enforced. -/
structure InputAt {path i edge j site} (lineage : SelectedLineage path i edge j site)
    (old : OldNote) (serial : Hash32) (input : Input) : Prop where
  note : input.note = old.note
  nullifier : input.nullifier = serial
  origin : (input.origin = none ∧ SproutPathWaiver old) ∨
    ∃ tag, input.origin = some tag ∧ old.enforcePath = true ∧ SproutCreatorAt lineage old tag

theorem InputAt.positive_origin {path i edge j site} {lineage : SelectedLineage path i edge j site}
    {old serial input} (source : InputAt lineage old serial input) (valued : old.note.value ≠ 0) :
    ∃ tag, input.origin = some tag ∧ SproutCreatorAt lineage old tag := by
  rcases source.origin with ⟨_, zero, _⟩ | ⟨tag, selected, _, found⟩
  · exact (valued zero).elim
  · exact ⟨tag, selected, found⟩

theorem InputAt.onPrefix {path : Path} {i edge j site} {lineage : SelectedLineage path i edge j site}
    {old serial input} (source : InputAt lineage old serial input) {other : Path}
    (history : SproutHistory p script other) (atEdge : other.records.reverse[i]? = some edge)
    (prefixEq : other.records.reverse.take i = path.records.reverse.take i) :
    InputAt (lineage.onPrefix history atEdge prefixEq) old serial input := by
  refine ⟨source.note, source.nullifier, ?_⟩
  rcases source.origin with waived | ⟨tag, origin, required, found⟩
  · exact .inl waived
  · exact .inr ⟨tag, origin, required, ⟨found.position, found.commitment⟩⟩

/-- A trusted cut opening and a selected creator opening are compared the
same way: identical commitments give equality or a specific collision. -/
theorem InputAt.opening_or_collision {path i edge j site} {lineage : SelectedLineage path i edge j site}
    {old serial input} (source : InputAt lineage old serial input) {held : SproutHolding}
    (origin : input.origin = some held.origin) (opens : held.note.commitment = held.origin.commitment) :
    input.note = held.note ∨ input.note.CommitmentCollision held.note := by
  rcases source.origin with ⟨waived, _⟩ | ⟨tag, atTag, _, found⟩
  · rw [origin] at waived
    contradiction
  · have same := Option.some.inj (atTag.symm.trans origin)
    rw [source.note]
    exact Note.eq_or_commitment_collision (found.commitment.trans ((same.symm ▸ opens).symm))

/-- The only alternatives to a source-bound selected input are the exact
path compression event or an uncommitted-leaf preimage. Waiving a path is
permitted only for zero value and still records the original nullifier. -/
theorem resolveInput {i j} (selected : SproutAssignment native circuit sha512 p.blake path i j)
    (lineage : SelectedLineage path i selected.call.edge j selected.call.row.site) (slot : Slot) :
    let old := selected.witness.old slot
    (∃ input, InputAt lineage old (nullifierAt selected.call.row.input.inputs slot) input) ∨
      PathCollision old.path old.note.commitment (lineage.tags.map TaggedLeaf.commitment) ∨
      old.note.commitment = NoteTree.uncommitted := by
  cases enforced : (selected.witness.old slot).enforcePath with
  | false =>
    have zero : (selected.witness.old slot).note.value = 0 := by
      by_contra valued
      have must := selected.holds.enforcement slot valued
      simp [enforced] at must
    exact .inl ⟨⟨_, _, none⟩, rfl, rfl, .inl ⟨rfl, zero, enforced⟩⟩
  | true =>
    cases selected.origin lineage slot enforced with
    | creator found => exact .inl ⟨⟨_, _, some _⟩, rfl, rfl, .inr ⟨_, rfl, enforced, found⟩⟩
    | collision bad => exact .inr (.inl bad)
    | unfilled _ bad => exact .inr (.inr bad)

/-- There is no independent output opening or caller-selected provenance
here. Both outputs are projections of the one reached row's assignment. -/
def output (edge : Edge) (site : SproutSource.Occurrence) (j : Nat) (w : Witness) (slot : Slot) : SproutHolding :=
  ⟨edge.outputTag j site slot, w.new slot⟩

/-- A row is checked against the exact manifest lookup and selected family.
An output produced by this row cannot be used as an input to this row. -/
structure RowStep (ctx : SproutInventoryContext p script native circuit sha512 path)
    {edge : Edge} {i j : Nat} {site : SproutSource.Occurrence}
    (edgeAt : ctx.EdgeAt i edge) (siteAt : edge.sproutSites[j]? = some site)
    (before after : SproutInventory) : Prop where
  checked : ∃ (lineage : SelectedLineage path i edge j site) (inputs : Slot → Input),
    let picked := ctx.selection edgeAt siteAt
    (∀ slot, InputAt lineage (picked.witness.old slot) (nullifierAt picked.call.row.input.inputs slot) (inputs slot)) ∧
      Update inputs (output edge site j picked.witness 0) (output edge site j picked.witness 1) before after

variable {ctx : SproutInventoryContext p script native circuit sha512 path} {edge : Edge} {i j : Nat}
  {site : SproutSource.Occurrence} {edgeAt : ctx.EdgeAt i edge}
  {siteAt : edge.sproutSites[j]? = some site} {before after : SproutInventory}

theorem RowStep.of_inputs (lineage : SelectedLineage path i edge j site) {inputs : Slot → Input}
    (source : ∀ slot, InputAt lineage ((ctx.selection edgeAt siteAt).witness.old slot)
      (nullifierAt (ctx.selection edgeAt siteAt).call.row.input.inputs slot) (inputs slot))
    {middle remaining : SproutInventory} (old₀ : Consume (inputs 0) before middle)
    (old₁ : Consume (inputs 1) middle remaining)
    (past : BeforePosition (edge.before.sprout.current.leafCount + 2 * j) before) :
    RowStep ctx edgeAt siteAt before (remaining ++
      [output edge site j (ctx.selection edgeAt siteAt).witness 0,
       output edge site j (ctx.selection edgeAt siteAt).witness 1]) := by
  refine ⟨lineage, inputs, source, Update.of_inputs old₀ old₁ ?_ ?_ ?_⟩
  · intro same
    have slots := congrArg TaggedLeaf.slot same
    change (0 : Slot) = 1 at slots
    exact (by decide : (0 : Slot) ≠ 1) slots
  · apply past.excludes
    simp [output, Edge.outputTag]
  · apply past.excludes
    simp [output, Edge.outputTag]

theorem RowStep.valid (step : RowStep ctx edgeAt siteAt before after) (valid : before.Valid) : after.Valid :=
  let ⟨_, _, _, update⟩ := step.checked
  update.valid valid

theorem RowStep.tracked (step : RowStep ctx edgeAt siteAt before after) (tracked : before.Tracked path) :
    after.Tracked path := by
  obtain ⟨_, _, _, update⟩ := step.checked
  obtain ⟨_, _, old₀, old₁, _, _, rfl⟩ := update.checked
  intro held live
  rcases List.mem_append.mp live with previous | new
  · exact tracked held ((old₁.sublist.trans old₀.sublist).subset previous)
  · have installed (slot : Slot) :
        let held := output edge site j (ctx.selection edgeAt siteAt).witness slot
        held.origin.Created path ∧ held.note.commitment = held.origin.commitment := by
      refine ⟨ctx.history.createdTag edgeAt.indexed siteAt slot, ?_⟩
      have atCreator : SproutCreatorAssignment (edge.outputTag j site slot) (ctx.selection edgeAt siteAt) :=
        ⟨ctx.selection_edge edgeAt siteAt, ctx.selection_site edgeAt siteAt⟩
      exact ((ctx.selection edgeAt siteAt).holds.newCommitment slot).symm.trans atCreator.commitment
    simp only [List.mem_cons, List.not_mem_nil, or_false] at new
    rcases new with rfl | rfl
    · exact installed 0
    · exact installed 1

theorem RowStep.beforePosition (step : RowStep ctx edgeAt siteAt before after)
    (past : BeforePosition (edge.before.sprout.current.leafCount + 2 * j) before) :
    BeforePosition (edge.before.sprout.current.leafCount + 2 * (j + 1)) after := by
  obtain ⟨_, _, _, update⟩ := step.checked
  obtain ⟨_, _, old₀, old₁, _, _, rfl⟩ := update.checked
  intro held live
  rcases List.mem_append.mp live with earlier | new
  · have lt := past held ((old₁.sublist.trans old₀.sublist).subset earlier)
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at new
    rcases new with rfl | rfl
    · simp [output, Edge.outputTag]
    · simp [output, Edge.outputTag]
      omega

theorem RowStep.value_change (step : RowStep ctx edgeAt siteAt before after) :
    after.value - before.value = site.description.fields.vpubOld - site.description.fields.vpubNew := by
  obtain ⟨_, inputs, source, update⟩ := step.checked
  have changed := update.value_change
  change after.value - before.value = _ at changed
  rw [(source 0).note, (source 1).note] at changed
  have delta := ((ctx.selection edgeAt siteAt).effects ctx.history).hiddenDelta
  rw [ctx.selection_site edgeAt siteAt] at delta
  unfold Witness.hiddenDelta Witness.oldValue Witness.newValue at delta
  simp only [output, Int.natCast_add] at changed delta
  omega

/-- The consumed serial (including for a waived zero slot) is the original
installed serial, with authority and MAC supplied by the same assignment. -/
theorem RowStep.oldSlot (step : RowStep ctx edgeAt siteAt before after) (slot : Slot) :
    let picked := ctx.selection edgeAt siteAt
    ∃ (lineage : SelectedLineage path i edge j site) (inputs : Slot → Input),
      (∀ s, InputAt lineage (picked.witness.old s) (nullifierAt picked.call.row.input.inputs s) (inputs s)) ∧
      Update inputs (output edge site j picked.witness 0) (output edge site j picked.witness 1) before after ∧
      SproutOldSlotEffects picked slot ∧
      SproutNullifierInsertion edge.before edge.result (SproutNullifiers.index j slot) (inputs slot).nullifier := by
  obtain ⟨lineage, inputs, source, update⟩ := step.checked
  have inserted := (ctx.selection edgeAt siteAt).insertion ctx.history slot
  rw [ctx.selection_edge edgeAt siteAt, ← (source slot).nullifier] at inserted
  exact ⟨lineage, inputs, source, update, (ctx.selection edgeAt siteAt).oldSlot slot, inserted⟩

/-- Same full source prefix and same selected row/witness: reuse the entire
checked update, including the identical input origins and carried openings. -/
theorem RowStep.onPrefix (step : RowStep ctx edgeAt siteAt before after)
    {other : Path} (next : SproutInventoryContext p script native circuit sha512 other)
    (otherAt : next.EdgeAt i edge)
    (prefixEq : other.records.reverse.take i = path.records.reverse.take i)
    (rowEq : (next.selection otherAt siteAt).call.row = (ctx.selection edgeAt siteAt).call.row)
    (witnessEq : (next.selection otherAt siteAt).witness = (ctx.selection edgeAt siteAt).witness) :
    RowStep next otherAt siteAt before after := by
  obtain ⟨lineage, inputs, source, update⟩ := step.checked
  refine ⟨lineage.onPrefix next.history otherAt.indexed prefixEq, inputs, ?_, ?_⟩
  · intro slot
    rw [rowEq, witnessEq]
    exact (source slot).onPrefix next.history otherAt.indexed prefixEq
  · rwa [witnessEq]

end Zcash.Chain.Historical.Monetary.SproutInventory
