module

public import Zcash.Chain.Historical.Monetary.SproutInventorySecurity

@[expose] public section

namespace Zcash.Chain.Historical.Monetary.SproutInventory

open Branch Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Pools.Sprout.Statement

variable {p : Interpreters} {script : ScriptLocal.Profile} {native : HistoricalPrimitives}
  {circuit : JoinSplitPlan.CircuitModel} {sha512 : Ed25519.Sha512}

/-- An explicitly supplied historical opening. Its authority and nullifier
are checked at the cut, not inferred from a historical verifier verdict. -/
structure CutOpening where
  note : Note
  secret : SpendingSecret

def CutOpening.nullifier (opening : CutOpening) : Hash32 := prfNf opening.secret opening.note.rho

/-- `openings` may omit inherited occurrences. For the selected ones this
classifies the live inventory exactly, using the installed nullifier map.
This includes zero-value holdings and does not assume extraction for PHGR. -/
structure CutBoundary (path : Path) (inventory : SproutInventory)
    (openings : TaggedLeaf → Option CutOpening) : Prop where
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

/-- Coverage of *all* installed outputs is an additional cut claim. It is
not needed for the relative recurrence and is never inferred from supply. -/
def CutBoundary.Complete (path : Path) (openings : TaggedLeaf → Option CutOpening) : Prop :=
  ∀ tag, tag.Created path → ∃ opening, openings tag = some opening

structure Cut (p : Interpreters) (script : ScriptLocal.Profile) (path : Path)
    (inventory : SproutInventory) : Prop where
  history : SproutHistory p script path
  valid : inventory.Valid
  boundary : ∃ openings, CutBoundary path inventory openings

theorem Cut.tracked {path inventory} (cut : Cut p script path inventory) : Tracked path inventory := by
  obtain ⟨_, boundary⟩ := cut.boundary
  intro held live
  obtain ⟨_, chosen, same, _⟩ := (boundary.live held).mp live
  obtain ⟨created, commitment, _⟩ := boundary.indexed chosen
  exact ⟨created, same ▸ commitment⟩

theorem Cut.beforePosition {path inventory} (cut : Cut p script path inventory) :
    BeforePosition path.state.sprout.current.leafCount inventory := by
  intro held live
  rw [cut.history.sproutTags_count]
  exact (List.getElem?_eq_some_iff.mp (cut.tracked held live).1.indexed).1

/-- Ancestry supplies the exact current commitment stream and the complete
installed nullifier namespace, independently of opening coverage. -/
theorem Cut.installed {path inventory} (cut : Cut p script path inventory) :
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
    (base : Path) (initial : SproutInventory) : Path → SproutInventory → Prop where
  | cut (opening : Cut p script base initial) (kept : ∃ rest, Suffix base rest full)
      (inScope : ctx.start ≤ base.records.reverse.length) :
      History ctx base initial base initial
  | next {parent before after issued source result rest}
      (prior : History ctx base initial parent before)
      (kept : Suffix ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩ rest full)
      (inScope : ctx.start ≤ parent.records.reverse.length)
      (step : EdgeStepAt ctx ⟨kept.sproutLastAt, inScope⟩ before after) :
      History ctx base initial ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩ after

variable {full base tip : Path} {ctx : SproutInventoryContext p script native circuit sha512 full}
  {initial live : SproutInventory}

theorem History.inPath (proof : History ctx base initial tip live) : ∃ rest, Suffix tip rest full := by
  cases proof with
  | cut _ kept _ => exact kept
  | next _ kept _ _ => exact ⟨_, kept⟩

theorem History.opening (proof : History ctx base initial tip live) : Cut p script base initial := by
  induction proof with
  | cut cut _ _ => exact cut
  | next _ _ _ _ ih => exact ih

theorem History.value_change (proof : History ctx base initial tip live) :
    live.value - initial.value = tip.state.sprout.valueBalance - base.state.sprout.valueBalance := by
  induction proof with
  | cut => simp
  | @next parent before after _ _ result _ _ _ _ step ih =>
    have delta := EdgeStepAt.value_change step
    change after.value - initial.value = result.after.sprout.valueBalance - base.state.sprout.valueBalance
    change after.value - before.value = result.after.sprout.valueBalance - parent.state.sprout.valueBalance at delta
    omega

theorem History.discrepancy (proof : History ctx base initial tip live) :
    live.discrepancy tip.state = initial.discrepancy base.state := by
  have delta := proof.value_change
  unfold SproutInventory.discrepancy
  omega

theorem History.valid (proof : History ctx base initial tip live) : live.Valid := by
  induction proof with
  | cut cut _ _ => exact cut.valid
  | next _ _ _ step ih => exact (EdgeStepAt.step step).valid ih

theorem History.tracked (proof : History ctx base initial tip live) : Tracked full live := by
  induction proof with
  | cut cut kept _ =>
    obtain ⟨_, retainedPart⟩ := kept
    exact cut.tracked.extend retainedPart
  | next _ _ _ step ih => exact (EdgeStepAt.step step).tracked ih

/-- No re-opening of a surviving holding: its note is exactly a chosen
cut item or the selected creator proof's own output projection. -/
theorem History.openings (proof : History ctx base initial tip live) {held : SproutHolding}
    (member : held ∈ live) : held ∈ initial ∨ SelectedHolding ctx held := by
  induction proof with
  | cut => exact .inl member
  | next _ _ _ step ih =>
    rcases Rows.originating step member with older | created
    · exact ih older
    · exact .inr created

theorem History.beforePosition (proof : History ctx base initial tip live) :
    BeforePosition tip.state.sprout.current.leafCount live := by
  induction proof with
  | cut cut _ _ => exact cut.beforePosition
  | next _ _ _ step ih => exact (EdgeStepAt.step step).beforePosition ih

theorem History.suffix (proof : History ctx base initial tip live) : ∃ added, Suffix base added tip := by
  induction proof with
  | cut => exact ⟨[], .here⟩
  | next _ _ _ _ ih =>
    obtain ⟨_, retainedPart⟩ := ih
    exact ⟨_, .next retainedPart⟩

theorem History.inScope (proof : History ctx base initial tip live) :
    ctx.start ≤ tip.records.reverse.length := by
  induction proof with
  | cut _ _ scope => exact scope
  | next _ _ _ _ ih => simpa using Nat.le_succ_of_le ih

/-- Exact inventory at an earlier chronological length, with its checked
history and structural connection to the old tip. -/
theorem History.at_length (proof : History ctx base initial tip live) {n : Nat}
    (lower : base.records.reverse.length ≤ n) (upper : n ≤ tip.records.reverse.length) :
    ∃ (middle : Path) (left : SproutInventory) (suffix : List Edge), Suffix middle suffix tip ∧
      middle.records.reverse.length = n ∧ History ctx base initial middle left := by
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

theorem History.at_prefix (proof : History ctx base initial tip live) {shared : Path} {removed : List Edge}
    (retained : Suffix shared removed tip) (inDomain : base.records.reverse.length ≤ shared.records.reverse.length) :
    ∃ middle, History ctx base initial shared middle := by
  obtain ⟨earlier, middle, _, reaches, same, kept⟩ := proof.at_length inDomain (by
    have := retained.sproutLength
    omega)
  exact ⟨middle, Suffix.sproutSameCut reaches retained same ▸ kept⟩

/-- Move a checked prefix to another retained tip with the identical proof
and witness selections on that prefix. No fresh opening is requested for
any of its holdings or consumed slots. -/
theorem History.onPrefix (proof : History ctx base initial tip live)
    {other : Path} (next : SproutInventoryContext p script native circuit sha512 other)
    {dropped added : List Edge} (old : Suffix tip dropped full) (new : Suffix tip added other)
    (startEq : next.start = ctx.start)
    (same : ∀ {i j} (scope : ctx.start ≤ i) (original : SproutOriginalAt tip i j),
      let left := ctx.assignments i j scope (old.sproutOriginalInTip original)
      let right := next.assignments i j (startEq.symm ▸ scope) (new.sproutOriginalInTip original)
      left.call.row = right.call.row ∧ left.witness = right.witness) :
    History next base initial tip live := by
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
theorem History.restrict (proof : History ctx base initial tip live)
    {shared : Path} {removed rest : List Edge} (retained : Suffix shared removed tip)
    (old : Suffix shared rest full) (sharedHistory : SproutHistory p script shared)
    (inDomain : base.records.reverse.length ≤ shared.records.reverse.length) :
    ∃ inventory, History ctx base initial shared inventory ∧
      History (ctx.restrict old sharedHistory) base initial shared inventory := by
  obtain ⟨inventory, earlier⟩ := proof.at_prefix retained inDomain
  refine ⟨inventory, earlier, earlier.onPrefix (ctx.restrict old sharedHistory) old .here rfl ?_⟩
  intro i j scope original
  exact ⟨rfl, rfl⟩

/-- Extend only the retained suffix. The policy is called for one reached
source edge and its current inventory, not for a completed replacement. -/
theorem History.extend {common : Path} {start : SproutInventory} {fresh rest : List Edge}
    (prior : History ctx base initial common start) (add : Suffix common fresh tip)
    (kept : Suffix tip rest full)
    (security : ∀ {parent before issued source result remaining}
      (previous : History ctx base initial parent before)
      (installed : Suffix ⟨result.after, ⟨issued, source, parent.state, result⟩ :: parent.records⟩ remaining full),
      (⟨issued, source, parent.state, result⟩ : Edge) ∈ fresh →
        EdgeSecurity ctx ⟨installed.sproutLastAt, previous.inScope⟩ before) :
    ∃ opened, History ctx base initial tip opened := by
  induction add generalizing rest with
  | here => exact ⟨start, prior⟩
  | @next earlier parent issued source result subset ih =>
    let edge : Edge := ⟨issued, source, parent.state, result⟩
    have link : Suffix parent [edge] ⟨result.after, edge :: parent.records⟩ := .next .here
    obtain ⟨middle, previous⟩ := ih (link.sproutAppend kept) (fun previous installed member =>
      security previous installed (List.mem_append_left _ member))
    obtain ⟨after, step⟩ := EdgeStepAt.of_security (security previous kept (by simp))
      previous.valid previous.tracked previous.beforePosition
    exact ⟨after, .next previous kept previous.inScope step⟩

end Zcash.Chain.Historical.Monetary.SproutInventory
