module

import Zcash.Chain.Historical.Monetary.SproutInventory

namespace Zcash.Chain.Historical.Monetary.SproutInventory

open Branch Zcash.Types Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Sprout.Statement Zcash.Validation.Historical
open Zcash.Chain.Historical.SproutLifecycle (TraceInput)
open SproutConstruction (TraceRow)

private def exampleSite (tx row : Nat) : SproutSource.Occurrence :=
  ⟨tx, row, .phgr ⟨⟨row * 1802, (row + 1) * 1802⟩, 0, 0, 0,
    (BitVec.ofNat 256 (2 * row + 1), BitVec.ofNat 256 (2 * row + 2)), (1, 1), 0, 0, (0, 0)⟩⟩

private def note (amount : UInt64) : Note := ⟨0, amount, 0, 0⟩
private def dummy (serial : Hash32) : Input := ⟨serial, note 0, none⟩

/-- The accounting model (not a proof-system execution). Both outputs have
identical commitment bytes and the same value; removing the first cannot
remove the second. The next installed outputs include zero-valued change. -/
example (edge : Edge) :
    let first : SproutHolding := ⟨edge.outputTag 0 (exampleSite 0 0) 0, note 7⟩
    let second : SproutHolding := ⟨edge.outputTag 0 (exampleSite 0 0) 1, note 7⟩
    let change : SproutHolding := ⟨edge.outputTag 1 (exampleSite 0 1) 0, note 3⟩
    let zero : SproutHolding := ⟨edge.outputTag 1 (exampleSite 0 1) 1, note 0⟩
    let old : Slot → Input := fun s => if s = 0 then ⟨13, note 7, some first.origin⟩ else dummy 29
    first.origin.commitment = second.origin.commitment ∧
      Update (fun s => if s = 0 then dummy 31 else dummy 37) first second [] [first, second] ∧
      Update old change zero [first, second] [second, change, zero] ∧
      value [second, change, zero] = 10 ∧ (old 1).nullifier = 29 := by
  dsimp only
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩
  · apply Update.of_inputs (Consume.zero (by decide)) (Consume.zero (by decide))
    · intro same
      exact (by decide : (0 : Slot) ≠ 1) (congrArg TaggedLeaf.slot same)
    · simp
    · simp
  · let retained : SproutHolding := ⟨edge.outputTag 0 (exampleSite 0 0) 1, note 7⟩
    refine Update.of_inputs (middle := [retained]) (remaining := [retained]) ?_ ?_ ?_ ?_ ?_
    · apply Consume.positive (left := [])
      · change (7 : UInt64) ≠ 0
        decide
      · rfl
    · exact Consume.zero rfl
    · intro same
      exact (by decide : (0 : Slot) ≠ 1) (congrArg TaggedLeaf.slot same)
    · simp only [Edge.outputTag, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro (_ | _) <;> rename_i eq <;> have index := congrArg TaggedLeaf.globalIndex eq <;> simp at index
    · simp only [Edge.outputTag, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro (_ | _) <;> rename_i eq <;> have index := congrArg TaggedLeaf.globalIndex eq <;> simp at index
      omega

/-- A row cannot spend the same positive occurrence in both slots, even
with different supplied serials. Zero slots remain monetary no-ops. -/
example (tag : TaggedLeaf) (first second : SproutHolding) (after : SproutInventory)
    (step : Update (fun s => if s = 0 then ⟨1, note 7, some tag⟩ else ⟨2, note 7, some tag⟩)
      first second [⟨tag, note 7⟩] after) : False :=
  step.no_double_input (by simp [Valid])
    (by change (7 : UInt64) ≠ 0; decide) (by change (7 : UInt64) ≠ 0; decide) rfl rfl

/-- Relative accounting carries a signed boundary; an inherited shortfall
is not clipped to zero or regarded as newly opened value. -/
example (state : State) (tag : TaggedLeaf) (zero : state.sprout.valueBalance = 0) :
    discrepancy state [⟨tag, note 7⟩] = -7 := by
  rw [discrepancy, zero]
  rfl

section Interstitial

variable {p : Interpreters} {script : ScriptLocal.Profile} {native : HistoricalPrimitives}
  {circuit : JoinSplitPlan.CircuitModel} {sha512 : Ed25519.Sha512}
  {path : Path} {ctx : SproutInventoryContext p script native circuit sha512 path} {i : Nat} {edge : Edge}

/-- As in the trace fixture, an intermediate follows the *selected* parent,
not the globally preceding row. -/
private theorem intermediateInput {α parent retained pair rows k row tags ordinal}
    (trace : @TraceInput α parent retained pair rows k row tags) (chosen : row.origin = .intermediate ordinal) :
    ∃ j producer base, rows[j]? = some producer ∧ j < k ∧ producer.source.joinSplitIndex = ordinal ∧
      TraceInput parent retained pair rows j producer base ∧ tags = base ++ pair j producer.source := by
  cases trace with
  | parent _ ordinary _ _ _ => rw [chosen] at ordinary; contradiction
  | intermediate _ picked atProducer earlier _ _ _ _ ancestry =>
      exact ⟨_, _, _, atProducer, earlier, SproutConstruction.InputOrigin.intermediate.inj (picked.symm.trans chosen),
        ancestry, rfl⟩

private theorem selectedFirstPair {first hidden consumer : SproutSource.Occurrence}
    (lineage : SelectedLineage path i edge 2 consumer)
    (atFirst : edge.sproutSites[0]? = some first) (atHidden : edge.sproutSites[1]? = some hidden)
    (ordinal : first.joinSplitIndex ≠ hidden.joinSplitIndex) (parentEmpty : lineage.parent.sproutTags = [])
    (chosen : lineage.row.origin = .intermediate first.joinSplitIndex)
    (firstFromParent : ∀ row : TraceRow, lineage.built.rows[0]? = some row → row.origin = .parent) :
    lineage.tags = edge.localTagPair 0 first := by
  obtain ⟨j, producer, base, atProducer, earlier, order, ancestry, tags⟩ :=
    intermediateInput lineage.lineage chosen
  have source : edge.sproutSites[j]? = some producer.source := lineage.model.source_at atProducer
  have jZero : j = 0 := by
    rcases (show j = 0 ∨ j = 1 by omega) with same | same
    · exact same
    · rw [same, atHidden] at source
      exact (ordinal (order.symm.trans (congrArg SproutSource.Occurrence.joinSplitIndex
        (Option.some.inj source).symm))).elim
  subst j
  have producerSite := Option.some.inj (source.symm.trans atFirst)
  have anchor := ancestry.parentBase (firstFromParent producer atProducer)
  have emptyTags : base = [] := by simp [anchor.tags_eq_take, parentEmpty]
  simpa [emptyTags, producerSite] using tags

private def selectedInput {j : Nat} {site : SproutSource.Occurrence} (block : ctx.EdgeAt i edge)
    (atRow : edge.sproutSites[j]? = some site)
    (slot : Slot) (origin : Option TaggedLeaf) : Input :=
  let assigned := ctx.selection block atRow
  ⟨nullifierAt assigned.call.row.input.inputs slot, (assigned.witness.old slot).note, origin⟩

private theorem dummyInputRow {j site} (block : ctx.EdgeAt i edge) (atRow : edge.sproutSites[j]? = some site)
    (before : SproutInventory) (past : BeforePosition (edge.before.sprout.current.leafCount + 2 * j) before)
    (waived : ∀ s, SproutPathWaiver ((ctx.selection block atRow).witness.old s)) :
    RowStep ctx block atRow before (before ++
      [output edge site j (ctx.selection block atRow).witness 0,
       output edge site j (ctx.selection block atRow).witness 1]) := by
  obtain ⟨lineage⟩ := ctx.history.selectedLineage block.indexed atRow
  exact RowStep.of_inputs (inputs := fun s => selectedInput block atRow s none) lineage
    (fun s => ⟨rfl, rfl, .inl ⟨rfl, waived s⟩⟩) (.zero (waived 0).1) (.zero (waived 1).1) past

private theorem missingFromInput {j site old serial tag} {lineage : SelectedLineage path i edge j site}
    (absent : tag ∉ lineage.tags) : ¬ InputAt lineage old serial ⟨serial, old.note, some tag⟩ :=
  fun input => absent (List.mem_of_getElem? (input.creator_of_eq rfl).position)

private theorem laterTagMissing {n : Nat} {later first : SproutSource.Occurrence} (strict : 0 < n) :
    edge.outputTag n later 0 ∉ edge.localTagPair 0 first := by
  simp only [Edge.localTagPair, tagPair, List.mem_cons, List.not_mem_nil, or_false]
  rintro (same | same)
  · have index := congrArg TaggedLeaf.globalIndex same
    simp [Edge.outputTag] at index
    omega
  · have index := congrArg TaggedLeaf.globalIndex same
    simp [Edge.outputTag] at index

/-- Rows 0 and 1 both install outputs in transaction 1. Row 2 selects row
0's intermediate, not row 1's. The selected, authenticated old slot
actually consumes row 0's seven-zatoshi output in the ordered inventory;
row 1's holdings remain. Row 3 is forward, row 4 belongs to another
transaction, and a sibling edge is not this edge. All are rejected as
origins by the same `InputAt` check, including the invisible row 1.
The accepted source and witness selections are model inputs, not generated
proofs; the serials are those of the reached calls. -/
example (block : ctx.EdgeAt i edge) (sibling : Edge) (otherEdge : sibling ≠ edge)
    (creatorWire hiddenWire spenderWire forwardWire unrelatedWire : SproutSource.Description) :
    let first : SproutSource.Occurrence := ⟨1, 0, creatorWire⟩
    let hidden : SproutSource.Occurrence := ⟨1, 1, hiddenWire⟩
    let spend : SproutSource.Occurrence := ⟨1, 2, spenderWire⟩
    let forward : SproutSource.Occurrence := ⟨1, 3, forwardWire⟩
    let unrelated : SproutSource.Occurrence := ⟨2, 0, unrelatedWire⟩
    ∀ (layout : edge.sproutSites = [first, hidden, spend, forward, unrelated])
      (lineage : SelectedLineage path i edge 2 spend),
    let firstAt : edge.sproutSites[0]? = some first := by simp [layout]
    let hiddenAt : edge.sproutSites[1]? = some hidden := by simp [layout]
    let spendAt : edge.sproutSites[2]? = some spend := by simp [layout]
    let creator := ctx.selection block firstAt
    let unselected := ctx.selection block hiddenAt
    let consumer := ctx.selection block spendAt
    let held := output edge first 0 creator.witness 0
    let retained := [output edge first 0 creator.witness 1, output edge hidden 1 unselected.witness 0,
      output edge hidden 1 unselected.witness 1]
    let after := retained ++ [output edge spend 2 consumer.witness 0, output edge spend 2 consumer.witness 1]
    let validOrigin := fun tag => InputAt lineage (consumer.witness.old 0)
      (nullifierAt consumer.call.row.input.inputs 0) (selectedInput block spendAt 0 (some tag))
    lineage.parent.sproutTags = [] →
    lineage.row.origin = .intermediate 0 →
    (∀ row : TraceRow, lineage.built.rows[0]? = some row → row.origin = .parent) →
    (∀ s, SproutPathWaiver (creator.witness.old s)) →
    (∀ s, SproutPathWaiver (unselected.witness.old s)) →
    held.note.value = 7 →
    (consumer.witness.old 0).note = held.note →
    (consumer.witness.old 0).path.position.val = 0 →
    SproutPathWaiver (consumer.witness.old 1) →
    validOrigin held.origin ∧
      (consumer.witness.old 0).path.root held.note.commitment = spend.description.scalars.anchor ∧
      nullifierAt consumer.call.row.input.inputs 0 ≠ nullifierAt consumer.call.row.input.inputs 1 ∧
      Rows ctx block 0 [first, hidden, spend] [] after ∧ held ∉ after ∧
      ¬ validOrigin (edge.outputTag 3 forward 0) ∧
      ¬ validOrigin (edge.outputTag 4 unrelated 0) ∧
      ¬ validOrigin (sibling.outputTag 0 first 0) ∧
      ¬ validOrigin (edge.outputTag 1 hidden 0) := by
  dsimp only
  intro layout lineage parentEmpty chosen firstFromParent creatorWaived hiddenWaived positive opened position waived
  let first : SproutSource.Occurrence := ⟨1, 0, creatorWire⟩
  let hidden : SproutSource.Occurrence := ⟨1, 1, hiddenWire⟩
  let spend : SproutSource.Occurrence := ⟨1, 2, spenderWire⟩
  have firstAt : edge.sproutSites[0]? = some first := by simp [layout, first]
  have hiddenAt : edge.sproutSites[1]? = some hidden := by simp [layout, hidden]
  have spendAt : edge.sproutSites[2]? = some spend := by simp [layout, spend]
  let creator := ctx.selection block firstAt
  let consumer := ctx.selection block spendAt
  let held := output edge first 0 creator.witness 0
  have tags := selectedFirstPair lineage firstAt hiddenAt (by change 0 ≠ 1; decide) parentEmpty chosen firstFromParent
  have atCreator : SproutCreatorAssignment held.origin creator :=
    ⟨ctx.selection_edge block firstAt, ctx.selection_site block firstAt⟩
  have commit : (consumer.witness.old 0).note.commitment = held.origin.commitment :=
    (congrArg Note.commitment opened).trans ((creator.holds.newCommitment 0).symm.trans atCreator.commitment)
  have valued : (consumer.witness.old 0).note.value ≠ 0 := by
    rw [opened, positive]
    decide
  have enforced := consumer.holds.enforcement 0 valued
  have found : SproutCreatorAt lineage (consumer.witness.old 0) held.origin := by
    refine ⟨?_, commit⟩
    rw [position, tags]
    rfl
  have authenticated : (consumer.witness.old 0).path.root held.note.commitment = spend.description.scalars.anchor := by
    have root := consumer.holds.membership 0 enforced
    rw [opened, consumer.call.checked.source.2.1, ctx.selection_site block spendAt] at root
    exact root
  have freshSlots : nullifierAt consumer.call.row.input.inputs 0 ≠ nullifierAt consumer.call.row.input.inputs 1 := by
    intro same
    have slots := consumer.slot_eq_of_nullifier consumer ctx.history 0 1 same
    exact (by decide : (0 : Slot) ≠ 1) (congrArg (fun coordinate => coordinate.2.2) slots)
  let inputs : Slot → Input := Fin.cases (selectedInput block spendAt 0 (some held.origin))
    (fun _ => selectedInput block spendAt 1 none)
  have source (s : Slot) : InputAt lineage (consumer.witness.old s)
      (nullifierAt consumer.call.row.input.inputs s) (inputs s) := by
    refine Fin.cases ?_ (fun tail => ?_) s
    · exact ⟨rfl, rfl, .inr ⟨held.origin, rfl, enforced, found⟩⟩
    · have eq : tail = 0 := Subsingleton.elim _ _
      subst tail
      exact ⟨rfl, rfl, .inl ⟨rfl, waived⟩⟩
  have empty : BeforePosition (edge.before.sprout.current.leafCount + 2 * 0) [] := by simp [BeforePosition]
  have created := dummyInputRow block firstAt [] empty creatorWaived
  have afterFirst := created.beforePosition empty
  have other := dummyInputRow block hiddenAt _ afterFirst hiddenWaived
  have consumed := RowStep.of_inputs (inputs := inputs) lineage source
    (middle := [output edge first 0 creator.witness 1,
      output edge hidden 1 (ctx.selection block hiddenAt).witness 0,
      output edge hidden 1 (ctx.selection block hiddenAt).witness 1])
    (before := held :: [output edge first 0 creator.witness 1,
      output edge hidden 1 (ctx.selection block hiddenAt).witness 0,
      output edge hidden 1 (ctx.selection block hiddenAt).witness 1])
    (by
      change Consume ⟨_, (consumer.witness.old 0).note, some held.origin⟩ (held :: _) _
      rw [opened]
      exact Consume.positive (left := []) (by rw [positive]; decide) rfl)
    (Consume.zero waived.1) (other.beforePosition afterFirst)
  refine ⟨source 0, authenticated, freshSlots, .cons firstAt created (.cons hiddenAt other (.cons spendAt consumed .nil)),
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro ((eq | eq | eq) | (eq | eq)) <;>
      have coord := congrArg (fun n : SproutHolding => n.origin.globalIndex) eq <;>
      simp [output, Edge.outputTag] at coord
    all_goals omega
  · apply missingFromInput
    rw [tags]
    exact laterTagMissing (by decide)
  · apply missingFromInput
    rw [tags]
    exact laterTagMissing (by decide)
  · apply missingFromInput
    rw [tags]
    simp only [Edge.localTagPair, tagPair, List.mem_cons, List.not_mem_nil, or_false]
    rintro (same | same) <;> exact otherEdge (congrArg TaggedLeaf.edge same)
  · apply missingFromInput
    rw [tags]
    exact laterTagMissing (by decide)

end Interstitial

section CrossBlock

variable {p : Interpreters} {script : ScriptLocal.Profile} {native : HistoricalPrimitives}
  {circuit : JoinSplitPlan.CircuitModel} {sha512 : Ed25519.Sha512}
  {full base : Path} {ctx : SproutInventoryContext p script native circuit sha512 full}
  {initial : SproutInventory} {openings : CutOpenings}
  {k j : Nat} {producer : Edge} {site : SproutSource.Occurrence}

/-- Creation in A, removal after B, and an authenticated reuse in C. The
absence after B must produce evidence of the actual spend; the security
premises supply no liveness of a post-cut output at C. -/
example {throughB : Path} {afterB : SproutInventory} {consumer : Edge}
    (prior : History ctx base initial openings throughB afterB)
    (start : base.records.reverse.length ≤ k)
    (ordered : throughB.records.reverse.length = k + 2)
    (atProducer : ctx.EdgeAt k producer) (atRow : producer.sproutSites[j]? = some site) (slot : Slot)
    (removed : output producer site j (ctx.selection atProducer atRow).witness slot ∉ afterB)
    (atC : ctx.EdgeAt throughB.records.reverse.length consumer)
    (reused : ReachedSpend ctx (producer.outputTag j site slot))
    (current : reused.block = throughB.records.reverse.length)
    (security : EdgeSecurity ctx atC base openings) : False := by
  rcases prior.creator_kept_or_spent start (by omega) atProducer atRow slot with live |
    ⟨earlier, block, exactNote⟩
  · exact removed live
  · exact security.no_repeat prior.opening.boundary (.created start atProducer atRow slot)
      reused earlier current exactNote (.inl (current.symm ▸ block))

/-- The abandoned suffix consumed this note. Rewinding to its creator
recovers the exact selected note, not a new opening with matching bytes.
Fresh assignment choices are supplied only for the replacement suffix. -/
example {common next : Path} {abandoned fresh : List Edge} {oldInventory : SproutInventory}
    (old : History ctx base initial openings full oldInventory)
    (oldCut : Suffix common abandoned full) (newCut : Suffix common fresh next)
    (newHistory : SproutHistory p script next)
    (freshChoices : ∀ i j, common.records.reverse.length ≤ i → SproutOriginalAt next i j →
      SproutAssignment native circuit sha512 p.blake next i j)
    (afterCut : base.records.reverse.length ≤ k)
    (lastBlock : k + 1 = common.records.reverse.length) (lastRow : j + 1 = producer.sproutSites.length)
    (atCommon : common.records.reverse[k]? = some producer)
    (atProducer : ctx.EdgeAt k producer) (atRow : producer.sproutSites[j]? = some site) (slot : Slot)
    (removed : output producer site j (ctx.selection atProducer atRow).witness slot ∉ oldInventory) :
    let nextCtx : SproutInventoryContext p script native circuit sha512 next :=
      ⟨ctx.start, newHistory, (ctx.assignments.restrict oldCut).extend newCut freshChoices⟩
    let held := output producer site j (ctx.selection atProducer atRow).witness slot
    SpentBeforeBlock ctx full.records.reverse.length held ∧ ∃ retained,
      History nextCtx base initial openings common retained ∧ held ∈ retained := by
  dsimp only
  let nextCtx : SproutInventoryContext p script native circuit sha512 next :=
    ⟨ctx.start, newHistory, (ctx.assignments.restrict oldCut).extend newCut freshChoices⟩
  have reached : k < full.records.reverse.length := by
    have length := oldCut.sproutLength
    omega
  have spent := (old.creator_kept_or_spent afterCut reached atProducer atRow slot).resolve_left removed
  obtain ⟨retained, prior⟩ := old.at_prefix oldCut (by omega)
  have inherited {i j} (scope : ctx.start ≤ i) (original : SproutOriginalAt common i j) :
      let left := ctx.assignments i j scope (oldCut.sproutOriginalInTip original)
      let right := nextCtx.assignments i j scope (newCut.sproutOriginalInTip original)
      left.call.row = right.call.row ∧ left.witness = right.witness := by
    have exactFamily := (ctx.assignments.restrict oldCut).extend_retained newCut freshChoices scope original
    exact ⟨exactFamily.1.symm, exactFamily.2.2.symm⟩
  have still := prior.onPrefix nextCtx oldCut newCut rfl inherited
  have newAt : nextCtx.EdgeAt k producer := ⟨by
    rw [newCut.sproutChronology, List.getElem?_append_left (show k < common.records.reverse.length by omega)]
    exact atCommon, atProducer.inScope⟩
  have same := (inherited (i := k) (j := j) atProducer.inScope ⟨producer, site, atCommon, atRow⟩).2
  have member := still.last_row_output afterCut lastBlock lastRow newAt atRow slot
  change (ctx.selection atProducer atRow).witness = (nextCtx.selection newAt atRow).witness at same
  rw [← same] at member
  exact ⟨spent, retained, still, member⟩

end CrossBlock

end Zcash.Chain.Historical.Monetary.SproutInventory
