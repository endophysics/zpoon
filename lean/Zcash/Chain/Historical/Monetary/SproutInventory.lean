module

public import Zcash.Chain.Historical.Monetary.SproutInventorySecurity

@[expose] public section

namespace Zcash.Chain.Historical.Monetary.SproutInventory

open Branch Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Pools.Sprout.Statement

variable {p : Interpreters} {script : ScriptLocal.Profile} {native : HistoricalPrimitives}
  {circuit : JoinSplitPlan.CircuitModel} {sha512 : Ed25519.Sha512}

structure Cut (p : Interpreters) (script : ScriptLocal.Profile) (path : Path)
    (inventory : SproutInventory) (openings : CutOpenings) : Prop where
  history : SproutHistory p script path
  valid : inventory.Valid
  boundary : CutBoundary path inventory openings

theorem Cut.tracked {path inventory openings} (cut : Cut p script path inventory openings) : Tracked path inventory := by
  intro held live
  obtain ⟨_, chosen, same, _⟩ := (cut.boundary.live held).mp live
  obtain ⟨created, commitment, _⟩ := cut.boundary.indexed chosen
  exact ⟨created, same ▸ commitment⟩

theorem Cut.beforePosition {path inventory openings} (cut : Cut p script path inventory openings) :
    BeforePosition path.state.sprout.current.leafCount inventory := by
  intro held live
  rw [cut.history.sproutTags_count]
  exact (List.getElem?_eq_some_iff.mp (cut.tracked held live).1.indexed).1

/-- Ancestry supplies the exact current commitment stream and the complete
installed nullifier namespace, independently of opening coverage. -/
theorem Cut.installed {path inventory openings} (cut : Cut p script path inventory openings) :
    SproutConstruction.TreeInterprets path.state.sprout.current (path.sproutTags.map TaggedLeaf.commitment) ∧
    ShieldedInventory.Exact path.state.sprout.nullifiers path.sproutNullifiers ∧ path.sproutNullifiers.Nodup :=
  ⟨cut.history.currentTagLineage, cut.history.nullifier_inventory⟩

theorem Tracked.extend {base full : Path} {added : List Edge} {inventory : SproutInventory}
    (tracked : Tracked base inventory) (suffix : Suffix base added full) : Tracked full inventory :=
  fun held live => let ⟨created, same⟩ := tracked held live; ⟨created.extend suffix, same⟩

/-- One branch-wide selected family, with the exact source ordinal of every
step. This history starts at a labelled (possibly only partially opened)
cut, not at an assumed knowledge-sound historical genesis. -/
inductive History {full : Path} (ctx : SproutInventoryContext p script native circuit sha512 full)
    (base : Path) (initial : SproutInventory) (openings : CutOpenings) : Path → SproutInventory → Prop where
  | cut (opening : Cut p script base initial openings) (kept : ∃ rest, Suffix base rest full)
      (inScope : ctx.start ≤ base.records.reverse.length) :
      History ctx base initial openings base initial
  | next {parent before after issued source result rest}
      (prior : History ctx base initial openings parent before)
      (kept : Suffix ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩ rest full)
      (inScope : ctx.start ≤ parent.records.reverse.length)
      (step : EdgeStepAt ctx ⟨kept.sproutLastAt, inScope⟩ before after) :
      History ctx base initial openings ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩ after

variable {full base tip : Path} {ctx : SproutInventoryContext p script native circuit sha512 full}
  {initial live : SproutInventory} {openings : CutOpenings}

theorem History.inPath (proof : History ctx base initial openings tip live) : ∃ rest, Suffix tip rest full := by
  cases proof with
  | cut _ kept _ => exact kept
  | next _ kept _ _ => exact ⟨_, kept⟩

theorem History.opening (proof : History ctx base initial openings tip live) : Cut p script base initial openings := by
  induction proof with
  | cut cut _ _ => exact cut
  | next _ _ _ _ ih => exact ih

theorem History.value_change (proof : History ctx base initial openings tip live) :
    live.value - initial.value = tip.state.sprout.valueBalance - base.state.sprout.valueBalance := by
  induction proof with
  | cut => simp
  | @next parent before after _ _ result _ _ _ _ step ih =>
    have delta := EdgeStepAt.value_change step
    change after.value - initial.value = result.after.sprout.valueBalance - base.state.sprout.valueBalance
    change after.value - before.value = result.after.sprout.valueBalance - parent.state.sprout.valueBalance at delta
    omega

theorem History.discrepancy (proof : History ctx base initial openings tip live) :
    live.discrepancy tip.state = initial.discrepancy base.state := by
  have delta := proof.value_change
  unfold SproutInventory.discrepancy
  omega

theorem History.valid (proof : History ctx base initial openings tip live) : live.Valid := by
  induction proof with
  | cut cut _ _ => exact cut.valid
  | next _ _ _ step ih => exact (EdgeStepAt.step step).valid ih

theorem History.tracked (proof : History ctx base initial openings tip live) : Tracked full live := by
  induction proof with
  | cut cut kept _ =>
    obtain ⟨_, retainedPart⟩ := kept
    exact cut.tracked.extend retainedPart
  | next _ _ _ step ih => exact (EdgeStepAt.step step).tracked ih

/-- No re-opening of a surviving holding: its note is exactly a chosen
cut item or the selected creator proof's own output projection. -/
theorem History.live_origin (proof : History ctx base initial openings tip live) {held : SproutHolding}
    (member : held ∈ live) : held ∈ initial ∨ SelectedHolding ctx held := by
  induction proof with
  | cut => exact .inl member
  | next _ _ _ step ih =>
    rcases Rows.originating step member with older | created
    · exact ih older
    · exact .inr created

theorem History.beforePosition (proof : History ctx base initial openings tip live) :
    BeforePosition tip.state.sprout.current.leafCount live := by
  induction proof with
  | cut cut _ _ => exact cut.beforePosition
  | next _ _ _ step ih => exact (EdgeStepAt.step step).beforePosition ih

theorem History.suffix (proof : History ctx base initial openings tip live) : ∃ added, Suffix base added tip := by
  induction proof with
  | cut => exact ⟨[], .here⟩
  | next _ _ _ _ ih =>
    obtain ⟨_, retainedPart⟩ := ih
    exact ⟨_, .next retainedPart⟩

theorem History.inScope (proof : History ctx base initial openings tip live) :
    ctx.start ≤ tip.records.reverse.length := by
  induction proof with
  | cut _ _ scope => exact scope
  | next _ _ _ _ ih => simpa using Nat.le_succ_of_le ih

private theorem History.baseScope (proof : History ctx base initial openings tip live) :
    ctx.start ≤ base.records.reverse.length := by
  induction proof with
  | cut _ _ scope => exact scope
  | next _ _ _ _ ih => exact ih

/-- Exact inventory at an earlier chronological length, with its checked
history and structural connection to the old tip. -/
theorem History.at_length (proof : History ctx base initial openings tip live) {n : Nat}
    (lower : base.records.reverse.length ≤ n) (upper : n ≤ tip.records.reverse.length) :
    ∃ (middle : Path) (left : SproutInventory) (suffix : List Edge), Suffix middle suffix tip ∧
      middle.records.reverse.length = n ∧ History ctx base initial openings middle left := by
  induction proof with
  | cut opening kept scope => exact ⟨base, initial, [], .here, Nat.le_antisymm lower upper, .cut opening kept scope⟩
  | @next parent before after issued source result rest previous kept scope step ih =>
    by_cases inParent : n ≤ parent.records.reverse.length
    · obtain ⟨middle, left, _, older, length, retainedPart⟩ := ih inParent
      exact ⟨middle, left, _, .next older, length, retainedPart⟩
    · have length : (Path.mk result.after (⟨issued, source, parent.state, result⟩ :: parent.records)).records.reverse.length = n := by
        simp at upper ⊢
        simp at inParent
        omega
      exact ⟨_, after, [], .here, length, .next previous kept scope step⟩

theorem History.at_prefix (proof : History ctx base initial openings tip live) {shared : Path} {removed : List Edge}
    (retained : Suffix shared removed tip) (inDomain : base.records.reverse.length ≤ shared.records.reverse.length) :
    ∃ middle, History ctx base initial openings shared middle := by
  obtain ⟨earlier, middle, _, reaches, same, kept⟩ := proof.at_length inDomain (by
    have := retained.sproutLength
    omega)
  exact ⟨middle, Suffix.sproutSameCut reaches retained same ▸ kept⟩

/-- Move a checked prefix to another retained tip with the identical proof
and witness selections on that prefix. No fresh opening is requested for
any of its holdings or consumed slots. -/
theorem History.onPrefix (proof : History ctx base initial openings tip live)
    {other : Path} (next : SproutInventoryContext p script native circuit sha512 other)
    {dropped added : List Edge} (old : Suffix tip dropped full) (new : Suffix tip added other)
    (startEq : next.start = ctx.start)
    (same : ∀ {i j} (scope : ctx.start ≤ i) (original : SproutOriginalAt tip i j),
      let left := ctx.assignments i j scope (old.sproutOriginalInTip original)
      let right := next.assignments i j (startEq.symm ▸ scope) (new.sproutOriginalInTip original)
      left.call.row = right.call.row ∧ left.witness = right.witness) :
    History next base initial openings tip live := by
  induction proof generalizing added dropped with
  | cut opening _ scope => exact .cut opening ⟨_, new⟩ (startEq.symm ▸ scope)
  | @next parent before after issued source result rest previous kept scope step ih =>
    let edge : Edge := ⟨issued, source, parent.state, result⟩
    let current : Path := ⟨result.after, edge :: parent.records⟩
    have localSuffix : Suffix parent [edge] current := .next .here
    have prefixEq : other.records.reverse.take parent.records.reverse.length = full.records.reverse.take parent.records.reverse.length := by
      exact ((localSuffix.sproutAppend new).sproutTake (Nat.le_refl _)).trans
        ((localSuffix.sproutAppend old).sproutTake (Nat.le_refl _)).symm
    apply History.next (ih (localSuffix.sproutAppend old) (localSuffix.sproutAppend new) (fun scope original =>
      same scope (localSuffix.sproutOriginalInTip original))) new (startEq.symm ▸ scope)
    apply Rows.onPrefix step next ⟨new.sproutLastAt, startEq.symm ▸ scope⟩ prefixEq
    intro j site siteAt
    have original : SproutOriginalAt current parent.records.reverse.length j :=
      ⟨edge, site, Suffix.sproutLastAt (.here : Suffix current [] current), siteAt⟩
    exact ⟨(same scope original).1.symm, (same scope original).2.symm⟩

/-- The selected common ancestor carries the actual inventory of the old
history and exactly its restricted family. -/
theorem History.restrict (proof : History ctx base initial openings tip live)
    {shared : Path} {removed rest : List Edge} (retained : Suffix shared removed tip)
    (old : Suffix shared rest full) (sharedHistory : SproutHistory p script shared)
    (inDomain : base.records.reverse.length ≤ shared.records.reverse.length) :
    ∃ inventory, History ctx base initial openings shared inventory ∧
      History (ctx.restrict old sharedHistory) base initial openings shared inventory := by
  obtain ⟨inventory, earlier⟩ := proof.at_prefix retained inDomain
  refine ⟨inventory, earlier, earlier.onPrefix (ctx.restrict old sharedHistory) old .here rfl ?_⟩
  intro i j scope original
  exact ⟨rfl, rfl⟩

/-- The accounting occurrence was removed by an authenticated earlier
spend, with precisely its carried opening. -/
def SpentBeforeBlock (ctx : SproutInventoryContext p script native circuit sha512 full)
    (limit : Nat) (held : SproutHolding) : Prop :=
  ∃ spend : ReachedSpend ctx held.origin, spend.block < limit ∧ spend.old.note = held.note

private theorem EdgeStepAt.carry {i limit : Nat} {edge : Edge} {atEdge : ctx.EdgeAt i edge}
    {before after : SproutInventory} {held : SproutHolding} (rows : EdgeStepAt ctx atEdge before after)
    (lt : i < limit) (status : held ∈ before ∨ SpentBeforeBlock ctx i held) :
    held ∈ after ∨ SpentBeforeBlock ctx limit held := by
  rcases status with member | ⟨prior, earlier, same⟩
  · rcases Rows.holding_or_spent rows member with kept | ⟨used, block, _, _, same⟩
    · exact .inl kept
    · exact .inr ⟨used, block ▸ lt, same⟩
  · exact .inr ⟨prior, earlier.trans lt, same⟩

/-- Only the initial membership is needed for an inherited holding.
Every disappearance is explained by an actual checked earlier row. -/
theorem History.initial_kept_or_spent (proof : History ctx base initial openings tip live)
    {held : SproutHolding} (member : held ∈ initial) :
    held ∈ live ∨ SpentBeforeBlock ctx tip.records.reverse.length held := by
  induction proof with
  | cut => exact .inl member
  | next _ _ _ rows ih => exact EdgeStepAt.carry rows (by simp) ih

/-- At the original creator coordinate, both slots enter the inventory.
Propagate that exact opening through the checked block and all later
blocks; no live-membership assertion is supplied by the caller. -/
theorem History.creator_kept_or_spent (proof : History ctx base initial openings tip live)
    {k j : Nat} {producer : Edge} {site : SproutSource.Occurrence}
    (afterCut : base.records.reverse.length ≤ k) (reached : k < tip.records.reverse.length)
    (atProducer : ctx.EdgeAt k producer) (atRow : producer.sproutSites[j]? = some site) (slot : Slot) :
    let held := output producer site j (ctx.selection atProducer atRow).witness slot
    held ∈ live ∨ SpentBeforeBlock ctx tip.records.reverse.length held := by
  induction proof with
  | cut => omega
  | @next parent before after issued source result rest previous kept scope rows ih =>
    by_cases earlier : k < parent.records.reverse.length
    · exact EdgeStepAt.carry rows (by simp) (ih earlier)
    · have last : k = parent.records.reverse.length := by
        have upper : k < parent.records.reverse.length + 1 := by simpa using reached
        exact Nat.le_antisymm (Nat.le_of_lt_succ upper) (Nat.le_of_not_gt earlier)
      subst k
      have same := Option.some.inj (atProducer.indexed.symm.trans kept.sproutLastAt)
      subst producer
      rcases Rows.created_or_spent rows atRow (Nat.zero_add j).symm atRow slot with member |
        ⟨used, block, _, _, opening⟩
      · exact .inl member
      · exact .inr ⟨used, by rw [block]; simp, opening⟩

/-- At the boundary immediately after its creating row, the output's
exact opening is live. This also applies to a retained branch cut, even
if the abandoned suffix went on to consume it. -/
theorem History.last_row_output (proof : History ctx base initial openings tip live)
    {k j : Nat} {producer : Edge} {site : SproutSource.Occurrence}
    (afterCut : base.records.reverse.length ≤ k) (lastBlock : k + 1 = tip.records.reverse.length)
    (lastRow : j + 1 = producer.sproutSites.length) (atProducer : ctx.EdgeAt k producer)
    (atRow : producer.sproutSites[j]? = some site) (slot : Slot) :
    output producer site j (ctx.selection atProducer atRow).witness slot ∈ live := by
  cases proof with
  | cut => omega
  | @next parent before after issued source result rest previous kept scope rows =>
    have last : k = parent.records.reverse.length := by simpa using lastBlock
    subst k
    have same := Option.some.inj (atProducer.indexed.symm.trans kept.sproutLastAt)
    subst producer
    rcases Rows.created_or_spent rows atRow (Nat.zero_add j).symm atRow slot with member |
      ⟨_, _, later, bound, _⟩
    · exact member
    · omega

private theorem parentHistory (ctx : SproutInventoryContext p script native circuit sha512 full)
    {issued source result rest}
    (kept : Suffix ⟨result.after, ⟨issued, source, tip.state, result⟩ :: tip.records⟩ rest full) :
    SproutHistory p script tip := by
  obtain ⟨parent, history, state, records⟩ := ctx.history.edgeParentAt kept.sproutLastAt
  have chronology : full.records.reverse =
      tip.records.reverse ++ (⟨issued, source, tip.state, result⟩ : Edge) :: rest := by
    simpa [List.append_assoc] using kept.sproutChronology
  rw [chronology, List.take_left] at records
  exact Path.sproutEq state records ▸ history

private theorem History.cut_fresh {issued source result rest tag}
    (previous : History ctx base initial openings tip live)
    (kept : Suffix ⟨result.after, ⟨issued, source, tip.state, result⟩ :: tip.records⟩ rest full)
    (spend : ReachedSpend ctx tag) (current : spend.block = tip.records.reverse.length) :
    base.state.sprout.nullifiers[nullifierAt spend.assignment.call.row.input.inputs spend.slot]? = none := by
  let serial := nullifierAt spend.assignment.call.row.input.inputs spend.slot
  have block : full.records.reverse[tip.records.reverse.length]? = some spend.edge :=
    current ▸ spend.atEdge.indexed
  have same := Option.some.inj (block.symm.trans kept.sproutLastAt)
  have fresh := (spend.assignment.insertion ctx.history spend.slot).parentFresh
  change spend.assignment.call.edge.before.sprout.nullifiers[serial]? = none at fresh
  change (ctx.selection spend.atEdge spend.atRow).call.edge.before.sprout.nullifiers[serial]? = none at fresh
  rw [ctx.selection_edge spend.atEdge spend.atRow, same] at fresh
  obtain ⟨added, fromCut⟩ := previous.suffix
  have intoTip : tip.sproutNullifiers = base.sproutNullifiers ++ added.flatMap (fun e => e.result.sproutNullifiers) := by
    simp [Path.sproutNullifiers, fromCut.sproutChronology, List.flatMap_append]
  apply (previous.opening.history.nullifier_inventory.1.absent_iff serial).2
  intro member
  exact ((parentHistory ctx kept).nullifier_inventory.1.absent_iff serial).1 fresh
    (intoTip.symm ▸ List.mem_append_left _ member)

private theorem History.cut_holding {issued source result rest tag}
    (previous : History ctx base initial openings tip live)
    (kept : Suffix ⟨result.after, ⟨issued, source, tip.state, result⟩ :: tip.records⟩ rest full)
    (security : EdgeSecurity ctx ⟨kept.sproutLastAt, previous.inScope⟩ base openings)
    (spend : ReachedSpend ctx tag) (current : spend.block = tip.records.reverse.length)
    (created : tag.Created base) :
    ∃ opening, openings tag = some opening ∧ (⟨tag, opening.note⟩ : SproutHolding) ∈ initial := by
  obtain ⟨opening, selected⟩ := security.coverage spend current created
  let boundary := previous.opening.boundary
  obtain ⟨_, commitment, authority⟩ := boundary.indexed selected
  have note : spend.old.note = opening.note := by
    rcases Note.eq_or_commitment_collision (spend.creator.commitment.trans commitment.symm) with same | event
    · exact same
    · exact (security.binding spend current (.cut selected) event).elim
  have oldAuthority := spend.assignment.holds.spendAuthority spend.slot
  change spend.old.note.addressKey = prfAddr spend.old.secret 0 at oldAuthority
  have key : spend.old.secret = opening.secret := by
    have same := oldAuthority.symm.trans ((congrArg Note.addressKey note).trans authority)
    rcases secret_eq_or_addressPrf_collision same with key | event
    · exact key
    · exact (security.cutAuthority spend current selected event).elim
  have serial := spend.assignment.holds.nullifierIntegrity spend.slot
  change nullifierAt spend.assignment.call.row.input.inputs spend.slot = prfNf spend.old.secret spend.old.note.rho at serial
  rw [key, note] at serial
  refine ⟨opening, selected, (boundary.live _).2 ⟨opening, selected, rfl, ?_⟩⟩
  change base.state.sprout.nullifiers[prfNf opening.secret opening.note.rho]? = none
  rw [← serial]
  exact previous.cut_fresh kept spend current

private theorem History.earlier_holding {issued source result rest tag k j producer site slot}
    (previous : History ctx base initial openings tip live)
    (kept : Suffix ⟨result.after, ⟨issued, source, tip.state, result⟩ :: tip.records⟩ rest full)
    (security : EdgeSecurity ctx ⟨kept.sproutLastAt, previous.inScope⟩ base openings)
    (spend : ReachedSpend ctx tag) (current : spend.block = tip.records.reverse.length)
    (earlier : k < tip.records.reverse.length) (atProducer : full.records.reverse[k]? = some producer)
    (atRow : producer.sproutSites[j]? = some site) (shape : tag = producer.outputTag j site slot) :
    ∃ note, CarriedOpening ctx base openings tag note ∧
      let held : SproutHolding := ⟨tag, note⟩
      held ∈ live ∨ SpentBeforeBlock ctx tip.records.reverse.length held := by
  subst tag
  by_cases inherited : k < base.records.reverse.length
  · obtain ⟨_, baseToTip⟩ := previous.suffix
    obtain ⟨_, tipToFull⟩ := previous.inPath
    have atCut : base.records.reverse[k]? = some producer := by
      simpa [(baseToTip.sproutAppend tipToFull).sproutChronology, List.getElem?_append_left inherited] using atProducer
    have created := previous.opening.history.createdTag atCut atRow slot
    obtain ⟨opening, selected, member⟩ := previous.cut_holding kept security spend current created
    exact ⟨opening.note, .cut selected, previous.initial_kept_or_spent member⟩
  · have inScope := previous.baseScope.trans (Nat.le_of_not_gt inherited)
    let indexed : ctx.EdgeAt k producer := ⟨atProducer, inScope⟩
    exact ⟨_, .created (Nat.le_of_not_gt inherited) indexed atRow slot,
      previous.creator_kept_or_spent (Nat.le_of_not_gt inherited) earlier indexed atRow slot⟩

/-- Check the next installed edge. Earlier outputs are found by replaying
the checked chronological prefix; only the initial cut may need coverage.
A spent alternative is discharged by the same-origin repeat event. -/
theorem EdgeStepAt.of_security {issued source result rest}
    (previous : History ctx base initial openings tip live)
    (kept : Suffix ⟨result.after, ⟨issued, source, tip.state, result⟩ :: tip.records⟩ rest full)
    (security : EdgeSecurity ctx ⟨kept.sproutLastAt, previous.inScope⟩ base openings) :
    ∃ after, EdgeStepAt ctx ⟨kept.sproutLastAt, previous.inScope⟩ live after := by
  let i := tip.records.reverse.length
  let edge : Edge := ⟨issued, source, tip.state, result⟩
  let atEdge : ctx.EdgeAt i edge := ⟨kept.sproutLastAt, previous.inScope⟩
  let boundary := previous.opening.boundary
  apply EdgeStep.of_rows ctx atEdge live previous.beforePosition
  intro j site current atRow rows past
  obtain ⟨lineage⟩ := ctx.history.selectedLineage atEdge.indexed atRow
  let inputs : Slot → Input := fun slot => Classical.choose (security.input atRow lineage slot)
  have checked (slot : Slot) := Classical.choose_spec (security.input atRow lineage slot)
  let reached (slot : Slot) (valued : (inputs slot).note.value ≠ 0) (tag : TaggedLeaf)
      (origin : (inputs slot).origin = some tag) : ReachedSpend ctx tag :=
    ⟨i, edge, atEdge, j, site, atRow, slot, lineage, (checked slot).note ▸ valued, (checked slot).creator_of_eq origin⟩
  have available (slot : Slot) (valued : (inputs slot).note.value ≠ 0) :
      ∃ (tag : TaggedLeaf) (_ : (inputs slot).origin = some tag) (note : Note),
        CarriedOpening ctx base openings tag note ∧ (inputs slot).note = note ∧
        (⟨tag, (inputs slot).note⟩ : SproutHolding) ∈ current := by
    obtain ⟨tag, origin, _⟩ := (checked slot).positive_origin ((checked slot).note ▸ valued)
    let spend := reached slot valued tag origin
    have noBlockRepeat {note : Note} (opening : CarriedOpening ctx base openings tag note)
        (spent : SpentBeforeBlock ctx i ⟨tag, note⟩) : False := by
      obtain ⟨earlier, block, same⟩ := spent
      exact security.no_repeat boundary opening spend earlier rfl same (.inl block)
    have noRowRepeat {note : Note} (opening : CarriedOpening ctx base openings tag note)
        (spent : ∃ earlier : ReachedSpend ctx tag,
          earlier.block = i ∧ earlier.row < j ∧ earlier.old.note = note) : False := by
      obtain ⟨earlier, block, row, same⟩ := spent
      exact security.no_repeat boundary opening spend earlier rfl same (.inr ⟨block, .inl row⟩)
    obtain ⟨note, opening, member⟩ :
        ∃ note, CarriedOpening ctx base openings tag note ∧ (⟨tag, note⟩ : SproutHolding) ∈ current := by
      rcases spend.creator_source with ⟨k, r, producer, creatorSite, creatorSlot, older, atProducer, atCreator, shape⟩ |
        ⟨r, creatorSite, creatorSlot, older, atCreator, shape⟩
      · obtain ⟨note, opening, wasLive | wasSpent⟩ :=
          previous.earlier_holding kept security spend rfl older atProducer atCreator shape
        · rcases rows.holding_or_spent wasLive with now | ⟨earlier, block, _, bound, same⟩
          · exact ⟨note, opening, now⟩
          · exact (noRowRepeat opening ⟨earlier, block,
              Nat.lt_of_lt_of_le (by simpa using bound) (List.length_take_le j _), same⟩).elim
        · exact (noBlockRepeat opening wasSpent).elim
      · have atCreator' : edge.sproutSites[r]? = some creatorSite := atCreator
        have listed : (edge.sproutSites.take j)[r]? = some creatorSite := by simp [show r < j from older, atCreator']
        let note := (ctx.selection atEdge atCreator').witness.new creatorSlot
        have fromCut : base.records.reverse.length ≤ i := by
          obtain ⟨_, actual⟩ := previous.suffix
          have length := actual.sproutLength
          exact Nat.le.intro length.symm
        have opening : CarriedOpening ctx base openings tag note :=
          shape.symm ▸ CarriedOpening.created fromCut atEdge atCreator' creatorSlot
        rcases Rows.created_or_spent rows listed (Nat.zero_add r).symm atCreator' creatorSlot with now |
          ⟨earlier, block, _, bound, same⟩
        · exact ⟨note, opening, shape.symm ▸ now⟩
        · have lt := Nat.lt_of_lt_of_le (by simpa using bound) (List.length_take_le j _)
          exact (noRowRepeat opening ⟨earlier.onOrigin shape.symm,
            (earlier.onOrigin_block shape.symm).trans block,
            (earlier.onOrigin_row shape.symm).symm ▸ lt,
            (congrArg OldNote.note (earlier.onOrigin_old shape.symm)).trans same⟩).elim
    have noteEq : (inputs slot).note = note := by
      have cm := spend.creator.commitment.trans (opening.commitment boundary).symm
      rcases Note.eq_or_commitment_collision cm with same | event
      · exact (checked slot).note.trans same
      · exact (security.binding spend rfl opening event).elim
    exact ⟨tag, origin, note, opening, noteEq, noteEq.symm ▸ member⟩
  have first : ∃ middle, Consume (inputs 0) current middle := by
    by_cases zero : (inputs 0).note.value = 0
    · exact ⟨current, .zero zero⟩
    · obtain ⟨_, origin, _, _, _, member⟩ := available 0 zero
      exact Consume.of_mem zero origin member
  obtain ⟨middle, first⟩ := first
  have second : ∃ remaining, Consume (inputs 1) middle remaining := by
    by_cases zero : (inputs 1).note.value = 0
    · exact ⟨middle, .zero zero⟩
    · obtain ⟨tag, origin, note, opening, noteEq, member⟩ := available 1 zero
      rcases first.holding_or_spent member with kept | ⟨positive, priorOrigin, same⟩
      · exact Consume.of_mem zero origin kept
      · let spend := reached 1 zero tag origin
        let earlier := reached 0 positive tag priorOrigin
        exact (security.no_repeat boundary opening spend earlier rfl
          ((checked 0).note.symm.trans (same.trans noteEq))
          (.inr ⟨rfl, .inr ⟨rfl, by change 0 < 1; decide⟩⟩)).elim
  obtain ⟨_, second⟩ := second
  exact ⟨_, RowStep.of_inputs lineage checked first second past⟩

/-- Extend only the retained suffix. The policy is called for one reached
source edge and its current inventory, not for a completed replacement. -/
theorem History.extend {common : Path} {start : SproutInventory} {fresh rest : List Edge}
    (prior : History ctx base initial openings common start) (add : Suffix common fresh tip)
    (kept : Suffix tip rest full)
    (security : ∀ {parent before issued source result remaining}
      (previous : History ctx base initial openings parent before)
      (installed : Suffix ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩ remaining full),
      (⟨issued, source, parent.state, result⟩ : Edge) ∈ fresh →
        EdgeSecurity ctx ⟨installed.sproutLastAt, previous.inScope⟩ base openings) :
    ∃ opened, History ctx base initial openings tip opened := by
  induction add generalizing rest with
  | here => exact ⟨start, prior⟩
  | @next earlier parent issued source result subset ih =>
    let edge : Edge := ⟨issued, source, parent.state, result⟩
    have link : Suffix parent [edge] ⟨result.after, edge :: parent.records⟩ := .next .here
    obtain ⟨middle, previous⟩ := ih (link.sproutAppend kept) (fun previous installed member =>
      security previous installed (List.mem_append_left _ member))
    obtain ⟨after, step⟩ := EdgeStepAt.of_security previous kept (security previous kept (by simp))
    exact ⟨after, .next previous kept previous.inScope step⟩

end Zcash.Chain.Historical.Monetary.SproutInventory
