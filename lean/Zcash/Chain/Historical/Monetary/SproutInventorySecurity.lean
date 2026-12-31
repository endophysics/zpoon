module

public import Zcash.Chain.Historical.Monetary.SproutInventoryEdge

@[expose] public section

namespace Zcash.Chain.Historical.Monetary.SproutInventory

open Branch Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Pools.Sprout Zcash.Pools.Sprout.Statement

variable {p : Interpreters} {script : ScriptLocal.Profile} {native : HistoricalPrimitives}
  {circuit : JoinSplitPlan.CircuitModel} {sha512 : Ed25519.Sha512} {path : Path}
  {ctx : SproutInventoryContext p script native circuit sha512 path} {i : Nat} {edge : Edge}
  {edgeAt : ctx.EdgeAt i edge} {before after : SproutInventory}

/-- A historical opening with its declared spending authority. It is not
recovered from the historical proof or inferred from the public pool. -/
structure CutOpening where
  note : Note
  secret : SpendingSecret

abbrev CutOpenings := TaggedLeaf → Option CutOpening

def CutOpening.nullifier (opening : CutOpening) : Hash32 := prfNf opening.secret opening.note.rho

/-- Classify the exact selected cut holdings using their original tree
occurrences and the installed nullifiers. An omitted opening represents
unopened ancestry, not a proof of absence. -/
structure CutBoundary (path : Path) (inventory : SproutInventory) (openings : CutOpenings) : Prop where
  indexed : ∀ {tag opening}, openings tag = some opening →
    tag.Created path ∧ opening.note.commitment = tag.commitment ∧
      opening.note.addressKey = prfAddr opening.secret 0
  live : ∀ held, held ∈ inventory ↔ ∃ opening,
    openings held.origin = some opening ∧ opening.note = held.note ∧
      path.state.sprout.nullifiers[opening.nullifier]? = none

theorem CutBoundary.spent {path inventory openings} (boundary : CutBoundary path inventory openings)
    {held : SproutHolding} {opening : CutOpening} {serial : Hash32}
    (selected : openings held.origin = some opening)
    (prior : path.state.sprout.nullifiers[opening.nullifier]? = some serial) : held ∉ inventory := by
  intro member
  obtain ⟨selectedOpening, chosen, _, fresh⟩ := (boundary.live held).mp member
  have same := Option.some.inj (chosen.symm.trans selected)
  subst selectedOpening
  rw [prior] at fresh
  contradiction

/-- Full coverage is extra; relative conservation does not assume it. -/
def CutBoundary.Complete (path : Path) (openings : CutOpenings) : Prop :=
  ∀ tag, tag.Created path → ∃ opening, openings tag = some opening

/-- The only two opening sources an accounting proof can compare against:
the fixed cut family or the output of the one selected creator. -/
inductive CarriedOpening (ctx : SproutInventoryContext p script native circuit sha512 path)
    (base : Path) (openings : CutOpenings) : TaggedLeaf → Note → Prop where
  | cut {tag opening} (selected : openings tag = some opening) :
      CarriedOpening ctx base openings tag opening.note
  | created {k j edge site} (afterCut : base.records.reverse.length ≤ k)
      (atEdge : ctx.EdgeAt k edge) (atRow : edge.sproutSites[j]? = some site) (slot : Slot) :
      CarriedOpening ctx base openings (edge.outputTag j site slot) ((ctx.selection atEdge atRow).witness.new slot)

theorem CarriedOpening.commitment {base initial openings tag note}
    (opening : CarriedOpening ctx base openings tag note) (boundary : CutBoundary base initial openings) :
    note.commitment = tag.commitment := by
  cases opening with
  | cut selected => exact (boundary.indexed selected).2.1
  | @created k j edge site _ atEdge atRow slot =>
    have creator : SproutCreatorAssignment (edge.outputTag j site slot) (ctx.selection atEdge atRow) :=
      ⟨ctx.selection_edge atEdge atRow, ctx.selection_site atEdge atRow⟩
    exact ((ctx.selection atEdge atRow).holds.newCommitment slot).symm.trans creator.commitment

/-- A positive reached slot naming one exact original creator tag. Neither
waived zero slots nor potential openings of other commitments enter this type. -/
structure ReachedSpend (ctx : SproutInventoryContext p script native circuit sha512 path)
    (tag : TaggedLeaf) where
  block : Nat
  edge : Edge
  atEdge : ctx.EdgeAt block edge
  row : Nat
  site : SproutSource.Occurrence
  atRow : edge.sproutSites[row]? = some site
  slot : Slot
  lineage : SelectedLineage path block edge row site
  valued : ((ctx.selection atEdge atRow).witness.old slot).note.value ≠ 0
  creator : SproutCreatorAt lineage ((ctx.selection atEdge atRow).witness.old slot) tag

def ReachedSpend.assignment {tag} (spend : ReachedSpend ctx tag) :=
  ctx.selection spend.atEdge spend.atRow

def ReachedSpend.old {tag} (spend : ReachedSpend ctx tag) : OldNote :=
  spend.assignment.witness.old spend.slot

def ReachedSpend.coordinate {tag} (spend : ReachedSpend ctx tag) : Nat × Nat × Slot :=
  (spend.block, spend.row, spend.slot)

/-- Order by the installation coordinate, including slot order for two
inputs of one row. The repeated-tag comparison never looks ahead. -/
def ReachedSpend.Precedes {tag} (earlier spend : ReachedSpend ctx tag) : Prop :=
  earlier.block < spend.block ∨ earlier.block = spend.block ∧
    (earlier.row < spend.row ∨ earlier.row = spend.row ∧ earlier.slot.val < spend.slot.val)

theorem ReachedSpend.Precedes.distinct {tag} {earlier spend : ReachedSpend ctx tag}
    (order : earlier.Precedes spend) : spend.coordinate ≠ earlier.coordinate := by
  intro same
  rcases order with block | ⟨_, row | ⟨_, slot⟩⟩
  · exact (Nat.ne_of_lt block) (congrArg Prod.fst same).symm
  · exact (Nat.ne_of_lt row) (congrArg (fun c : Nat × Nat × Slot => c.2.1) same).symm
  · exact (Nat.ne_of_lt slot) (congrArg (fun c : Nat × Nat × Slot => c.2.2.val) same).symm

def ReachedSpend.onOrigin {tag other : TaggedLeaf} (spend : ReachedSpend ctx tag) (same : tag = other) :
    ReachedSpend ctx other := same ▸ spend

@[simp] theorem ReachedSpend.onOrigin_block {tag other : TaggedLeaf}
    (spend : ReachedSpend ctx tag) (same : tag = other) : (spend.onOrigin same).block = spend.block := by
  cases same
  rfl

@[simp] theorem ReachedSpend.onOrigin_row {tag other : TaggedLeaf}
    (spend : ReachedSpend ctx tag) (same : tag = other) : (spend.onOrigin same).row = spend.row := by
  cases same
  rfl

@[simp] theorem ReachedSpend.onOrigin_old {tag other : TaggedLeaf}
    (spend : ReachedSpend ctx tag) (same : tag = other) : (spend.onOrigin same).old = spend.old := by
  cases same
  rfl

/-- Distinct positive spends of one occurrence incur a binding or address
event relative to the carried opening, by exact installed serial freshness. -/
theorem ReachedSpend.repeat_event {tag note} (left right : ReachedSpend ctx tag)
    (opening : note.commitment = tag.commitment) (distinct : left.coordinate ≠ right.coordinate) :
    SameCreatorCollision left.old right.old note := by
  let leftLineage := left.lineage.castSource (ctx.selection_edge left.atEdge left.atRow).symm
    (ctx.selection_site left.atEdge left.atRow).symm
  let rightLineage := right.lineage.castSource (ctx.selection_edge right.atEdge right.atRow).symm
    (ctx.selection_site right.atEdge right.atRow).symm
  have firstAt : SproutCreatorAt leftLineage left.old tag :=
    ⟨by simpa [leftLineage, ReachedSpend.old, ReachedSpend.assignment] using left.creator.position,
      left.creator.commitment⟩
  have secondAt : SproutCreatorAt rightLineage right.old tag :=
    ⟨by simpa [rightLineage, ReachedSpend.old, ReachedSpend.assignment] using right.creator.position,
      right.creator.commitment⟩
  exact left.assignment.repeat_event right.assignment ctx.history left.slot right.slot tag note firstAt secondAt
    opening distinct

theorem Consume.holding_or_spent {input : Input} {held : SproutHolding}
    (step : Consume input before after) (live : held ∈ before) :
    held ∈ after ∨ (input.note.value ≠ 0 ∧ input.origin = some held.origin ∧ input.note = held.note) := by
  cases step with
  | zero => exact .inl live
  | @positive origin left right valued equal =>
    simp only [List.mem_append, List.mem_cons] at live ⊢
    rcases live with inLeft | rfl | inRight
    · exact .inl (.inl inLeft)
    · exact .inr ⟨valued, equal, rfl⟩
    · exact .inl (.inr inRight)

theorem InputAt.creator_of_eq {lineage : SelectedLineage path i edge j site} {old serial input tag}
    (source : InputAt lineage old serial input) (atTag : input.origin = some tag) :
    SproutCreatorAt lineage old tag := by
  rcases source.origin with ⟨none, _⟩ | ⟨_, someTag, _, found⟩
  · rw [atTag] at none
    contradiction
  · exact Option.some.inj (someTag.symm.trans atTag) ▸ found

/-- A removed occurrence is accounted for by a source-authenticated spend
of its *exact opening*, not merely another old note carrying its tag. -/
theorem RowStep.holding_or_spent {j site} {atRow : edge.sproutSites[j]? = some site} {held : SproutHolding}
    (step : RowStep ctx edgeAt atRow before after) (live : held ∈ before) :
    held ∈ after ∨ ∃ spend : ReachedSpend ctx held.origin,
      spend.block = i ∧ spend.row = j ∧ spend.old.note = held.note := by
  obtain ⟨lineage, inputs, source, update⟩ := step.checked
  obtain ⟨_, _, first, second, _, _, rfl⟩ := update.checked
  have spent (slot : Slot) (positive : (inputs slot).note.value ≠ 0)
      (tagEq : (inputs slot).origin = some held.origin) (same : (inputs slot).note = held.note) :
      ∃ spend : ReachedSpend ctx held.origin, spend.block = i ∧ spend.row = j ∧ spend.old.note = held.note :=
    ⟨⟨i, edge, edgeAt, j, site, atRow, slot, lineage, (source slot).note ▸ positive,
      (source slot).creator_of_eq tagEq⟩, rfl, rfl, (source slot).note.symm.trans same⟩
  rcases first.holding_or_spent live with still | ⟨positive, tagEq, same⟩
  · rcases second.holding_or_spent still with left | ⟨positive, tagEq, same⟩
    · exact .inl (List.mem_append_left _ left)
    · exact .inr (spent 1 positive tagEq same)
  · exact .inr (spent 0 positive tagEq same)

theorem RowStep.output_mem {j site} {atRow : edge.sproutSites[j]? = some site}
    (step : RowStep ctx edgeAt atRow before after) (slot : Slot) :
    output edge site j (ctx.selection edgeAt atRow).witness slot ∈ after := by
  obtain ⟨_, _, _, update⟩ := step.checked
  obtain ⟨_, _, _, _, _, _, rfl⟩ := update.checked
  refine Fin.cases ?_ (fun tail => ?_) slot
  · simp
  · have eq : tail = 0 := Subsingleton.elim _ _
    subst tail
    simp

theorem Rows.holding_or_spent {j sites} (steps : Rows ctx edgeAt j sites before after)
    {held : SproutHolding} (live : held ∈ before) :
    held ∈ after ∨ ∃ spend : ReachedSpend ctx held.origin,
      spend.block = i ∧ j ≤ spend.row ∧ spend.row < j + sites.length ∧ spend.old.note = held.note := by
  induction steps with
  | nil => exact .inl live
  | @cons j site sites _ _ _ _ first _ ih =>
    rcases first.holding_or_spent live with kept | ⟨used, block, row, same⟩
    · rcases ih kept with still | ⟨used, block, lower, upper, same⟩
      · exact .inl still
      · exact .inr ⟨used, block, by omega, by simpa [Nat.add_assoc, Nat.add_comm 1] using upper, same⟩
    · exact .inr ⟨used, block, row.ge, by simp [row], same⟩

/-- A newly created holding either remains or was consumed by one of the
actual later rows with the same opening. -/
theorem Rows.created_or_spent {j sites k site absolute} (steps : Rows ctx edgeAt j sites before after)
    (listed : sites[k]? = some site) (offset : absolute = j + k)
    (atRow : edge.sproutSites[absolute]? = some site) (slot : Slot) :
    let held := output edge site absolute (ctx.selection edgeAt atRow).witness slot
    held ∈ after ∨ ∃ spend : ReachedSpend ctx held.origin,
      spend.block = i ∧ absolute < spend.row ∧ spend.row < j + sites.length ∧ spend.old.note = held.note := by
  induction steps generalizing k with
  | nil => simp at listed
  | @cons j head sites _ _ _ _ first tail ih =>
    cases k with
    | zero =>
      have eq : head = site := by simpa using listed
      subst site
      have position : absolute = j := by simpa using offset
      subst absolute
      rcases tail.holding_or_spent (first.output_mem slot) with live | ⟨used, block, lower, upper, same⟩
      · exact .inl live
      · exact .inr ⟨used, block, by omega, by simpa [Nat.add_assoc, Nat.add_comm 1] using upper, same⟩
    | succ k =>
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih (by simpa using listed) (by omega)

/-- Conditions concern reached occurrences, never arbitrary note openings
or membership in a current live inventory. Cut coverage only supplies the
opening of an authenticated pre-cut creation. -/
structure EdgeSecurity (ctx : SproutInventoryContext p script native circuit sha512 path)
    (edgeAt : ctx.EdgeAt i edge) (base : Path) (openings : CutOpenings) : Prop where
  paths : ∀ {j site} (atRow : edge.sproutSites[j]? = some site)
    (lineage : SelectedLineage path i edge j site) (slot : Slot),
    let old := (ctx.selection edgeAt atRow).witness.old slot
    old.enforcePath = true → ¬ PathCollision old.path old.note.commitment (lineage.tags.map TaggedLeaf.commitment) ∧
      old.note.commitment ≠ NoteTree.uncommitted
  coverage : ∀ {tag} (spend : ReachedSpend ctx tag), spend.block = i → tag.Created base →
    ∃ opening, openings tag = some opening
  binding : ∀ {tag note} (spend : ReachedSpend ctx tag), spend.block = i →
    CarriedOpening ctx base openings tag note → ¬ spend.old.note.CommitmentCollision note
  cutAuthority : ∀ {tag opening} (spend : ReachedSpend ctx tag), spend.block = i →
    openings tag = some opening → ¬ AddressPrfCollision spend.old.secret opening.secret
  repeatAuthority : ∀ {tag} (spend earlier : ReachedSpend ctx tag), spend.block = i →
    earlier.Precedes spend → ¬ AddressPrfCollision spend.old.secret earlier.old.secret

theorem EdgeSecurity.empty {base openings} (empty : edge.sproutSites = []) : EdgeSecurity ctx edgeAt base openings := by
  have unreachable {tag} (spend : ReachedSpend ctx tag) (current : spend.block = i) : False := by
    have same := Option.some.inj ((current ▸ spend.atEdge.indexed).symm.trans edgeAt.indexed)
    have atRow := spend.atRow
    rw [same, empty] at atRow
    simp at atRow
  exact ⟨fun atRow _ _ => by simp [empty] at atRow, fun spend current _ => (unreachable spend current).elim,
    fun spend current _ => (unreachable spend current).elim, fun spend current _ => (unreachable spend current).elim,
    fun spend _ current _ => (unreachable spend current).elim⟩

theorem EdgeSecurity.input {base openings j site} (security : EdgeSecurity ctx edgeAt base openings)
    (atRow : edge.sproutSites[j]? = some site) (lineage : SelectedLineage path i edge j site) (slot : Slot) :
    ∃ input, InputAt lineage ((ctx.selection edgeAt atRow).witness.old slot)
      (nullifierAt (ctx.selection edgeAt atRow).call.row.input.inputs slot) input := by
  let picked := ctx.selection edgeAt atRow
  have atEdge : picked.call.edge = edge := ctx.selection_edge edgeAt atRow
  have sameSite : picked.call.row.site = site := ctx.selection_site edgeAt atRow
  let exactLineage := lineage.castSource atEdge.symm sameSite.symm
  by_cases required : (picked.witness.old slot).enforcePath = true
  · obtain ⟨compression, occupied⟩ := security.paths atRow lineage slot required
    obtain ⟨tag, found⟩ := picked.creator exactLineage slot required
      (by simpa [exactLineage] using compression) occupied
    exact ⟨⟨_, _, some tag⟩, rfl, rfl, .inr ⟨tag, rfl, required,
      ⟨by simpa [exactLineage] using found.position, found.commitment⟩⟩⟩
  · have zero : (picked.witness.old slot).note.value = 0 := by
      by_contra valued
      exact required (picked.holds.enforcement slot valued)
    exact ⟨⟨_, _, none⟩, rfl, rfl, .inl ⟨rfl, zero, Bool.eq_false_of_not_eq_true required⟩⟩

/-- A prior checked consumption supplies the same carried note, so the
second binding alternative is impossible without another assumption. -/
theorem EdgeSecurity.no_repeat {base initial openings tag note}
    (security : EdgeSecurity ctx edgeAt base openings) (boundary : CutBoundary base initial openings)
    (opening : CarriedOpening ctx base openings tag note) (spend earlier : ReachedSpend ctx tag)
    (current : spend.block = i) (matched : earlier.old.note = note) (order : earlier.Precedes spend) :
    False := by
  rcases spend.repeat_event earlier (opening.commitment boundary) order.distinct with binding | binding | authority
  · exact security.binding spend current opening binding
  · exact binding.distinctMessages (congrArg Note.commitmentMessage matched)
  · exact security.repeatAuthority spend earlier current order authority

/-- Resolve the original source coordinates from the selected trace. A
parent-anchor leaf comes from an earlier block; an intermediate leaf
comes from an actual earlier row of this transaction. -/
theorem ReachedSpend.creator_source {tag : TaggedLeaf} (spend : ReachedSpend ctx tag) :
    (∃ (k j : Nat) (producer : Edge) (site : SproutSource.Occurrence) (slot : Slot),
      k < spend.block ∧ path.records.reverse[k]? = some producer ∧ producer.sproutSites[j]? = some site ∧
        tag = producer.outputTag j site slot) ∨
    (∃ (j : Nat) (site : SproutSource.Occurrence) (slot : Slot), j < spend.row ∧
      spend.edge.sproutSites[j]? = some site ∧ tag = spend.edge.outputTag j site slot) := by
  let lineage := spend.lineage
  rcases lineage.lineage.provenance (List.mem_of_getElem? spend.creator.position) with
    ⟨_, _, anchor, atBase⟩ | ⟨j, row, atRow, earlier, _, atPair⟩
  · obtain ⟨parent, history, state, records⟩ := ctx.history.edgeParentAt lineage.edgeAt
    have same : parent = lineage.parent :=
      Path.sproutEq (state.trans lineage.parentState.symm) (records.trans lineage.parentRecords.symm)
    obtain ⟨_, indexed⟩ := List.getElem?_of_mem atBase
    obtain ⟨created, _⟩ := anchor.creatorAt (same ▸ history) indexed
    obtain ⟨k, j, atBlock, atRow, position⟩ := created.original
    have bound := (List.getElem?_eq_some_iff.mp atBlock).1
    rw [lineage.parentRecords, List.length_take] at bound
    have earlier : k < spend.block := Nat.lt_of_lt_of_le bound (Nat.min_le_left _ _)
    have onPath : path.records.reverse[k]? = some tag.edge := by
      simpa [lineage.parentRecords, earlier] using atBlock
    have shape : tag = tag.edge.outputTag j tag.site tag.slot := by
      cases tag
      simp_all [Edge.outputTag]
    exact .inl ⟨k, j, tag.edge, tag.site, tag.slot, earlier, onPath, atRow, shape⟩
  · have atSource : spend.edge.sproutSites[j]? = some row.source := lineage.model.source_at atRow
    simp only [Edge.localTagPair, tagPair, List.mem_cons, List.not_mem_nil, or_false] at atPair
    rcases atPair with first | second
    · exact .inr ⟨j, row.source, 0, earlier, atSource, first⟩
    · exact .inr ⟨j, row.source, 1, earlier, atSource, second⟩

end Zcash.Chain.Historical.Monetary.SproutInventory
