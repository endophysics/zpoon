module

public import Zcash.Chain.Historical.Monetary.SproutInventoryEdge

@[expose] public section

namespace Zcash.Chain.Historical.Monetary.SproutInventory

open Branch Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Pools.Sprout Zcash.Pools.Sprout.Statement

variable {p : Interpreters} {script : ScriptLocal.Profile} {native : HistoricalPrimitives}
  {circuit : JoinSplitPlan.CircuitModel} {sha512 : Ed25519.Sha512} {path : Path}
  {ctx : SproutInventoryContext p script native circuit sha512 path} {i : Nat} {edge : Edge}
  {edgeAt : ctx.EdgeAt i edge} {before after : SproutInventory}

private theorem Consume.kept_or_spent {input : Input} {before after : SproutInventory} {tag : TaggedLeaf}
    (step : Consume input before after) (live : tag ∈ before.map SproutHolding.origin) :
    tag ∈ after.map SproutHolding.origin ∨ (input.note.value ≠ 0 ∧ input.origin = some tag) := by
  cases step with
  | zero => exact .inl live
  | @positive origin left right valued equal =>
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at live ⊢
    rcases live with inLeft | same | inRight
    · exact .inl (.inl inLeft)
    · exact .inr ⟨valued, same.symm ▸ equal⟩
    · exact .inl (.inr inRight)

/-- A positive, source-authenticated spend of one original tree tag. -/
def SpentAt (ctx : SproutInventoryContext p script native circuit sha512 path)
    (edgeAt : ctx.EdgeAt i edge) (j : Nat) (tag : TaggedLeaf) : Prop :=
  ∃ (site : SproutSource.Occurrence) (atRow : edge.sproutSites[j]? = some site)
    (slot : Slot) (lineage : SelectedLineage path i edge j site),
    let old := (ctx.selection edgeAt atRow).witness.old slot
    old.note.value ≠ 0 ∧ SproutCreatorAt lineage old tag

private theorem InputAt.creator_of_eq {lineage : SelectedLineage path i edge j site} {old serial input tag}
    (source : InputAt lineage old serial input) (atTag : input.origin = some tag) :
    SproutCreatorAt lineage old tag := by
  rcases source.origin with ⟨none, _⟩ | ⟨_, someTag, _, found⟩
  · rw [atTag] at none
    contradiction
  · exact Option.some.inj (someTag.symm.trans atTag) ▸ found

theorem RowStep.kept_or_spent {j site tag} {atRow : edge.sproutSites[j]? = some site}
    (step : RowStep ctx edgeAt atRow before after) (live : tag ∈ before.map SproutHolding.origin) :
    tag ∈ after.map SproutHolding.origin ∨ SpentAt ctx edgeAt j tag := by
  obtain ⟨lineage, inputs, source, update⟩ := step.checked
  obtain ⟨_, _, first, second, _, _, rfl⟩ := update.checked
  have spent (slot : Slot) (positive : (inputs slot).note.value ≠ 0) (tagEq : (inputs slot).origin = some tag) :
      SpentAt ctx edgeAt j tag :=
    ⟨site, atRow, slot, lineage, (source slot).note ▸ positive, (source slot).creator_of_eq tagEq⟩
  rcases first.kept_or_spent live with still | ⟨positive, tagEq⟩
  · rcases second.kept_or_spent still with left | ⟨positive, tagEq⟩
    · exact .inl (by simp [left])
    · exact .inr (spent 1 positive tagEq)
  · exact .inr (spent 0 positive tagEq)

theorem RowStep.output_mem {j site} {atRow : edge.sproutSites[j]? = some site}
    (step : RowStep ctx edgeAt atRow before after) (slot : Slot) :
    edge.outputTag j site slot ∈ after.map SproutHolding.origin := by
  obtain ⟨_, _, _, update⟩ := step.checked
  obtain ⟨_, _, _, _, _, _, rfl⟩ := update.checked
  refine Fin.cases ?_ (fun tail => ?_) slot
  · simp [output]
  · have eq : tail = 0 := Subsingleton.elim _ _
    subst tail
    simp [output]

theorem Rows.kept_or_spent {j sites tag} (steps : Rows ctx edgeAt j sites before after)
    (live : tag ∈ before.map SproutHolding.origin) :
    tag ∈ after.map SproutHolding.origin ∨ ∃ k, j ≤ k ∧ k < j + sites.length ∧ SpentAt ctx edgeAt k tag := by
  induction steps with
  | nil => exact .inl live
  | @cons j site sites _ _ _ _ first _ ih =>
    rcases first.kept_or_spent live with kept | spent
    · rcases ih kept with still | ⟨k, lower, upper, used⟩
      · exact .inl still
      · exact .inr ⟨k, by omega, by simpa [Nat.add_assoc, Nat.add_comm 1] using upper, used⟩
    · exact .inr ⟨j, Nat.le_refl _, by simp, spent⟩

theorem Rows.output_or_spent {j sites k site} (steps : Rows ctx edgeAt j sites before after)
    (listed : sites[k]? = some site) (slot : Slot) :
    let tag := edge.outputTag (j + k) site slot
    tag ∈ after.map SproutHolding.origin ∨ ∃ n, j + k < n ∧ n < j + sites.length ∧ SpentAt ctx edgeAt n tag := by
  induction steps generalizing k with
  | nil => simp at listed
  | @cons j head sites _ _ _ _ first tail ih =>
    cases k with
    | zero =>
      have eq : head = site := by simpa using listed
      subst site
      rcases tail.kept_or_spent (first.output_mem slot) with live | ⟨n, lower, upper, spent⟩
      · exact .inl (by simpa using live)
      · exact .inr ⟨n, by simpa using lower, by simpa [Nat.add_assoc, Nat.add_comm 1] using upper,
          by simpa using spent⟩
    | succ k =>
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih (by simpa using listed)

/-- Only narrow primitive exclusions on the reached slots, and coverage of
older occurrences by the *entering* inventory. Presence of an interstitial
output, availability after earlier rows, and distinct old slots are all
proved by the checked chronology. -/
structure EdgeSecurity (ctx : SproutInventoryContext p script native circuit sha512 path)
    (edgeAt : ctx.EdgeAt i edge) (initial : SproutInventory) : Prop where
  paths : ∀ {j site} (atRow : edge.sproutSites[j]? = some site)
    (lineage : SelectedLineage path i edge j site) (slot : Slot),
    let old := (ctx.selection edgeAt atRow).witness.old slot
    old.enforcePath = true → ¬ PathCollision old.path old.note.commitment (lineage.tags.map TaggedLeaf.commitment) ∧
      old.note.commitment ≠ NoteTree.uncommitted
  openings : ∀ {j site} (atRow : edge.sproutSites[j]? = some site) (slot : Slot) (note : Note),
    let old := (ctx.selection edgeAt atRow).witness.old slot
    old.note.commitment = note.commitment → ¬ old.note.CommitmentCollision note
  authority : ∀ {j k site producer} (left : edge.sproutSites[j]? = some site)
    (right : edge.sproutSites[k]? = some producer) (a b : Slot),
    ¬ AddressPrfCollision ((ctx.selection edgeAt left).witness.old a).secret
      ((ctx.selection edgeAt right).witness.old b).secret
  inherited : ∀ {j site tag} (atRow : edge.sproutSites[j]? = some site)
    {lineage : SelectedLineage path i edge j site} (slot : Slot),
    let old := (ctx.selection edgeAt atRow).witness.old slot
    SproutCreatorAt lineage old tag → old.note.value ≠ 0 →
      (∃ older, older < i ∧ path.records.reverse[older]? = some tag.edge) →
      tag ∈ initial.map SproutHolding.origin

private theorem EdgeSecurity.input {initial j site} (security : EdgeSecurity ctx edgeAt initial)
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

/-- Both origins name the same tagged creator. In the absence of the named
opening and address events, distinct slots have identical preimages and
would have inserted the same original serial, contrary to source freshness. -/
theorem EdgeSecurity.no_repeat {initial j k site producer tag}
    (security : EdgeSecurity ctx edgeAt initial)
    (left : edge.sproutSites[j]? = some site) (right : edge.sproutSites[k]? = some producer)
    {source : SelectedLineage path i edge j site} {earlier : SelectedLineage path i edge k producer}
    (a b : Slot) (fromLeft : SproutCreatorAt source ((ctx.selection edgeAt left).witness.old a) tag)
    (fromRight : SproutCreatorAt earlier ((ctx.selection edgeAt right).witness.old b) tag)
    (different : (j, a) ≠ (k, b)) : False := by
  let picked := ctx.selection edgeAt left
  let other := ctx.selection edgeAt right
  have cm := fromLeft.commitment.trans fromRight.commitment.symm
  rcases Note.eq_or_commitment_collision cm with agrees | collision
  · rcases picked.holds.secret_eq_or_collision other.holds a b (congrArg Note.addressKey agrees) with key | event
    · exact picked.no_repeat other ctx.history a b
        (fun same => different (congrArg Prod.snd same)) key (congrArg Note.rho agrees)
    · exact security.authority left right a b event
  · exact security.openings left a _ cm collision

/-- A local input dictated by the selected trace either comes from the
entering ancestry or is a specific slot of an earlier row of this transaction. -/
private theorem exact_origin {j site tag old} {lineage : SelectedLineage path i edge j site}
    (history : SproutHistory p script path) (found : SproutCreatorAt lineage old tag) :
    (∃ older, older < i ∧ path.records.reverse[older]? = some tag.edge) ∨
    ∃ (k : Nat) (producer : SproutSource.Occurrence) (slot : Slot), k < j ∧
      edge.sproutSites[k]? = some producer ∧ tag = edge.outputTag k producer slot := by
  have member := List.mem_of_getElem? found.position
  rcases lineage.lineage.provenance member with ⟨_, _, anchor, atBase⟩ | ⟨k, row, atRow, lt, _, atPair⟩
  · obtain ⟨parent, history, state, records⟩ := history.edgeParentAt lineage.edgeAt
    have same : parent = lineage.parent :=
      Path.sproutEq (state.trans lineage.parentState.symm) (records.trans lineage.parentRecords.symm)
    obtain ⟨_, indexed⟩ := List.getElem?_of_mem atBase
    obtain ⟨created, _⟩ := anchor.creatorAt (same ▸ history) indexed
    obtain ⟨k, _, lt, atBlock, _⟩ := (created.liftBefore lineage.parentRecords).2
    exact .inl ⟨k, lt, atBlock⟩
  · have atSource : edge.sproutSites[k]? = some row.source := lineage.model.source_at atRow
    simp only [Edge.localTagPair, tagPair, List.mem_cons, List.not_mem_nil, or_false] at atPair
    rcases atPair with first | second
    · exact .inr ⟨k, row.source, 0, lt, atSource, first⟩
    · exact .inr ⟨k, row.source, 1, lt, atSource, second⟩

/-- Check the whole edge from a certified entering inventory and row-local
security/coverage conditions. All intervening inventories are constructed. -/
theorem EdgeStepAt.of_security {initial : SproutInventory} (security : EdgeSecurity ctx edgeAt initial)
    (_valid : initial.Valid) (tracked : Tracked path initial)
    (past : BeforePosition edge.before.sprout.current.leafCount initial) :
    ∃ after, EdgeStepAt ctx edgeAt initial after := by
  apply EdgeStep.of_rows ctx edgeAt initial past
  intro j site live atRow prior priorPos
  obtain ⟨lineage⟩ := ctx.history.selectedLineage edgeAt.indexed atRow
  let inputs : Slot → Input := fun slot => Classical.choose (security.input atRow lineage slot)
  have source (slot : Slot) := Classical.choose_spec (security.input atRow lineage slot)
  have available (slot : Slot) (valued : (inputs slot).note.value ≠ 0) :
      ∃ tag, (inputs slot).origin = some tag ∧ SproutCreatorAt lineage ((ctx.selection edgeAt atRow).witness.old slot) tag ∧
        (⟨tag, (inputs slot).note⟩ : SproutHolding) ∈ live := by
    have oldValued : ((ctx.selection edgeAt atRow).witness.old slot).note.value ≠ 0 := (source slot).note ▸ valued
    obtain ⟨tag, origin, found⟩ := (source slot).positive_origin oldValued
    have finish (alts : tag ∈ live.map SproutHolding.origin ∨ ∃ k, k < j ∧ SpentAt ctx edgeAt k tag) :
        tag ∈ live.map SproutHolding.origin := by
      rcases alts with live | ⟨k, before, previous, atPrevious, oldSlot, earlier, _, victim⟩
      · exact live
      · exact (security.no_repeat atRow atPrevious slot oldSlot found victim
          (fun eq => (Nat.ne_of_lt before) (congrArg Prod.fst eq).symm)).elim
    have member : tag ∈ live.map SproutHolding.origin := by
      rcases exact_origin ctx.history found with inherited | ⟨k, producer, createdSlot, lt, atProducer, rfl⟩
      · have casesLive := prior.kept_or_spent (security.inherited atRow slot found oldValued inherited)
        exact finish (casesLive.imp_right fun ⟨k, _, upper, yes⟩ =>
          ⟨k, Nat.lt_of_lt_of_le (by simpa using upper) (List.length_take_le j _), yes⟩)
      · have atPrefix : (edge.sproutSites.take j)[k]? = some producer := by simp [lt, atProducer]
        have casesLive := prior.output_or_spent atPrefix createdSlot
        exact finish (by
          rcases casesLive with live | ⟨_, _, upper, yes⟩
          · exact .inl (by simpa using live)
          · exact .inr ⟨_, Nat.lt_of_lt_of_le (by simpa using upper) (List.length_take_le j _), by simpa using yes⟩)
    obtain ⟨held, atLive, same⟩ := List.mem_map.mp member
    have opens := (prior.tracked tracked held atLive).2
    have commit := opens.trans (congrArg TaggedLeaf.commitment same)
    have cm := found.commitment.trans commit.symm
    rcases Note.eq_or_commitment_collision cm with note | event
    · refine ⟨tag, origin, found, ?_⟩
      have equal : (⟨tag, (inputs slot).note⟩ : SproutHolding) = held := by
        cases held
        simp only [SproutHolding.mk.injEq]
        exact ⟨same.symm, (source slot).note.trans note⟩
      simpa only [equal] using atLive
    · exact (security.openings atRow slot _ cm event).elim
  have first : ∃ middle, Consume (inputs 0) live middle := by
    by_cases zero : (inputs 0).note.value = 0
    · exact ⟨live, .zero zero⟩
    · obtain ⟨tag, atTag, _, member⟩ := available 0 zero
      exact Consume.of_mem zero atTag member
  obtain ⟨middle, first⟩ := first
  have second : ∃ remaining, Consume (inputs 1) middle remaining := by
    by_cases zero : (inputs 1).note.value = 0
    · exact ⟨middle, .zero zero⟩
    · obtain ⟨tag, atTag, found, member⟩ := available 1 zero
      cases first with
      | zero => exact Consume.of_mem zero atTag member
      | @positive old left right positive origin =>
        have different : tag ≠ old := by
          intro same
          subst old
          exact security.no_repeat atRow atRow 0 1 ((source 0).creator_of_eq origin) found
            (fun eq => (by decide : (0 : Slot) ≠ 1) (congrArg Prod.snd eq))
        have still : (⟨tag, (inputs 1).note⟩ : SproutHolding) ∈ left ++ right := by
          simp only [List.mem_append, List.mem_cons] at member ⊢
          exact member.elim Or.inl (fun h => h.elim
            (fun eq => (different (congrArg SproutHolding.origin eq)).elim) Or.inr)
        exact Consume.of_mem zero atTag still
  obtain ⟨_, second⟩ := second
  exact ⟨_, RowStep.of_inputs lineage source first second priorPos⟩

end Zcash.Chain.Historical.Monetary.SproutInventory
