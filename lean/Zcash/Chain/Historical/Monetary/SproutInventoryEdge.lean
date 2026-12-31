module

public import Zcash.Chain.Historical.Monetary.SproutInventoryRow
public import Zcash.Chain.Historical.Monetary.SproutOpened

@[expose] public section

namespace Zcash.Chain.Historical.Monetary.SproutInventory

open Branch Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Pools.Sprout.Statement

variable {p : Interpreters} {script : ScriptLocal.Profile} {native : HistoricalPrimitives}
  {circuit : JoinSplitPlan.CircuitModel} {sha512 : Ed25519.Sha512} {path : Path}
  {ctx : SproutInventoryContext p script native circuit sha512 path} {i : Nat} {edge : Edge}
  {edgeAt : ctx.EdgeAt i edge}

/-- The suffix of the physical manifest starting at `j`. Each transition
starts at the inventory returned by its immediately preceding row. -/
inductive Rows (ctx : SproutInventoryContext p script native circuit sha512 path)
    {i : Nat} {edge : Edge} (edgeAt : ctx.EdgeAt i edge) :
    Nat → List SproutSource.Occurrence → SproutInventory → SproutInventory → Prop where
  | nil : Rows ctx edgeAt j [] live live
  | cons {j site sites before middle after} (siteAt : edge.sproutSites[j]? = some site) :
      RowStep ctx edgeAt siteAt before middle → Rows ctx edgeAt (j + 1) sites middle after →
      Rows ctx edgeAt j (site :: sites) before after

abbrev EdgeStepAt (ctx : SproutInventoryContext p script native circuit sha512 path)
    {i : Nat} {edge : Edge} (edgeAt : ctx.EdgeAt i edge)
    (before after : SproutInventory) : Prop := Rows ctx edgeAt 0 edge.sproutSites before after

structure EdgeStep (ctx : SproutInventoryContext p script native circuit sha512 path)
    (edge : Edge) (before after : SproutInventory) : Prop where
  ordered : ∃ (i : Nat) (edgeAt : ctx.EdgeAt i edge), EdgeStepAt ctx edgeAt before after

variable {j : Nat} {sites : List SproutSource.Occurrence} {before after : SproutInventory}

/-- The order-independent sum is recovered from the order-dependent checks,
not used in place of them. -/
theorem Rows.value_change (steps : Rows ctx edgeAt j sites before after) :
    after.value - before.value = (sites.map fun s => s.description.fields.vpubOld - s.description.fields.vpubNew).sum := by
  induction steps with
  | nil => simp
  | cons _ first _ ih =>
    have changeValue := first.value_change
    simp only [List.map_cons, List.sum_cons]
    omega

theorem Rows.valid (steps : Rows ctx edgeAt j sites before after) (valid : before.Valid) : after.Valid := by
  induction steps with
  | nil => exact valid
  | cons _ first _ ih => exact ih (first.valid valid)

theorem Rows.tracked (steps : Rows ctx edgeAt j sites before after) (tracked : Tracked path before) :
    Tracked path after := by
  induction steps with
  | nil => exact tracked
  | cons _ first _ ih => exact ih (first.tracked tracked)

theorem Rows.beforePosition (steps : Rows ctx edgeAt j sites before after)
    (past : BeforePosition (edge.before.sprout.current.leafCount + 2 * j) before) :
    BeforePosition (edge.before.sprout.current.leafCount + 2 * (j + sites.length)) after := by
  induction steps with
  | nil => simpa using past
  | cons _ first _ ih =>
    simpa [Nat.add_assoc, Nat.add_comm 1] using ih (first.beforePosition past)

/-- Precisely the witness projection used at an original creation, as opposed
to a new search for a witness opening the same commitment. -/
def SelectedHolding (ctx : SproutInventoryContext p script native circuit sha512 path)
    (held : SproutHolding) : Prop :=
  ∃ (i j : Nat) (edge : Edge) (site : SproutSource.Occurrence) (atEdge : ctx.EdgeAt i edge)
    (atSite : edge.sproutSites[j]? = some site) (slot : Slot),
    held = output edge site j (ctx.selection atEdge atSite).witness slot

theorem Rows.originating (steps : Rows ctx edgeAt j sites before after) {held : SproutHolding}
    (member : held ∈ after) : held ∈ before ∨ SelectedHolding ctx held := by
  induction steps with
  | nil => exact .inl member
  | @cons j site sites _ _ _ atRow first _ ih =>
    rcases ih member with beforeTail | sourced
    · obtain ⟨_, _, _, update⟩ := first.checked
      obtain ⟨_, _, consume₀, consume₁, _, _, rfl⟩ := update.checked
      rcases List.mem_append.mp beforeTail with old | new
      · exact .inl ((consume₁.sublist.trans consume₀.sublist).subset old)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at new
        rcases new with first | second
        · exact .inr ⟨i, j, edge, site, edgeAt, atRow, 0, first⟩
        · exact .inr ⟨i, j, edge, site, edgeAt, atRow, 1, second⟩
    · exact .inr sourced

/-- Exact intermediate inventory after any number of rows, including before
the first and after the last. Both pieces retain their source ordinals. -/
theorem Rows.split (steps : Rows ctx edgeAt j sites before after) (n : Nat) (within : n ≤ sites.length) :
    ∃ middle, Rows ctx edgeAt j (sites.take n) before middle ∧
      Rows ctx edgeAt (j + n) (sites.drop n) middle after := by
  induction steps generalizing n with
  | nil =>
    have zero : n = 0 := by simpa using within
    subst n
    exact ⟨_, .nil, by simpa using (Rows.nil (ctx := ctx) (edgeAt := edgeAt))⟩
  | @cons j site sites before middle after atRow first _tail ih =>
    cases n with
    | zero => exact ⟨_, .nil, .cons atRow first _tail⟩
    | succ n =>
      obtain ⟨live, left, right⟩ := ih n (by simpa using within)
      exact ⟨live, .cons atRow first left, by simpa [Nat.add_assoc, Nat.add_comm 1] using right⟩

theorem Rows.onPrefix (steps : Rows ctx edgeAt j sites before after)
    {other : Path} (next : SproutInventoryContext p script native circuit sha512 other)
    (otherAt : next.EdgeAt i edge)
    (prefixEq : other.records.reverse.take i = path.records.reverse.take i)
    (same : ∀ {k site} (siteAt : edge.sproutSites[k]? = some site),
      (next.selection otherAt siteAt).call.row = (ctx.selection edgeAt siteAt).call.row ∧
      (next.selection otherAt siteAt).witness = (ctx.selection edgeAt siteAt).witness) :
    Rows next otherAt j sites before after := by
  induction steps with
  | nil => exact .nil
  | cons atRow first _ ih => exact .cons atRow (first.onPrefix next otherAt prefixEq (same atRow).1 (same atRow).2) ih

theorem EdgeStepAt.step (ordered : EdgeStepAt ctx edgeAt before after) : EdgeStep ctx edge before after :=
  ⟨i, edgeAt, ordered⟩

/-- The exact public signed amount over the physical JoinSplits agrees with
installation on any supported historical era. The source fold includes
its admission's checked intermediate amounts even when the net is zero. -/
theorem installed_public_change (ctx : SproutInventoryContext p script native circuit sha512 path)
    (edgeAt : ctx.EdgeAt i edge) :
    edge.after.sprout.valueBalance - edge.before.sprout.valueBalance =
      (edge.sproutSites.map fun s => s.description.fields.vpubOld - s.description.fields.vpubNew).sum :=
  installedSproutDelta ctx.history (List.mem_reverse.mp (List.mem_of_getElem? edgeAt.indexed))

theorem EdgeStepAt.value_change (step : EdgeStepAt ctx edgeAt before after) :
    after.value - before.value = edge.after.sprout.valueBalance - edge.before.sprout.valueBalance :=
  (Rows.value_change step).trans (installed_public_change ctx edgeAt).symm

theorem EdgeStep.value_change (step : EdgeStep ctx edge before after) :
    after.value - before.value = edge.after.sprout.valueBalance - edge.before.sprout.valueBalance :=
  let ⟨_, _, ordered⟩ := step.ordered
  EdgeStepAt.value_change ordered

theorem EdgeStep.discrepancy (step : EdgeStep ctx edge before after) :
    after.discrepancy edge.after = before.discrepancy edge.before := by
  have changeValue := step.value_change
  unfold SproutInventory.discrepancy
  omega

theorem EdgeStep.valid (step : EdgeStep ctx edge before after) (valid : before.Valid) : after.Valid :=
  let ⟨_, _, ordered⟩ := step.ordered
  Rows.valid ordered valid

theorem EdgeStep.tracked (step : EdgeStep ctx edge before after) (tracked : Tracked path before) : Tracked path after :=
  let ⟨_, _, ordered⟩ := step.ordered
  Rows.tracked ordered tracked

theorem EdgeStepAt.current_count (ctx : SproutInventoryContext p script native circuit sha512 path)
    (edgeAt : ctx.EdgeAt i edge) :
    edge.after.sprout.current.leafCount = edge.before.sprout.current.leafCount + 2 * edge.sproutSites.length := by
  have member := List.mem_reverse.mp (List.mem_of_getElem? edgeAt.indexed)
  have source := (ctx.history.edgeSource member).1
  obtain ⟨built, model, current, _, _⟩ := source.trace
  have count := model.current.count
  change edge.result.after.sprout.current.leafCount = _
  rw [current, count, source.prepared.binding.1, SproutSource.leaves_length, Nat.mul_comm]
  rfl

theorem EdgeStep.beforePosition (step : EdgeStep ctx edge before after)
    (past : BeforePosition edge.before.sprout.current.leafCount before) :
    BeforePosition edge.after.sprout.current.leafCount after := by
  obtain ⟨_, atEdge, ordered⟩ := step.ordered
  rw [EdgeStepAt.current_count ctx atEdge]
  simpa using Rows.beforePosition ordered (by simpa using past)

theorem EdgeStepAt.of_empty (edgeAt : ctx.EdgeAt i edge) (noRows : edge.sproutSites = [])
    (inventory : SproutInventory) : EdgeStepAt ctx edgeAt inventory inventory := by
  show Rows ctx edgeAt 0 edge.sproutSites inventory inventory
  rw [noRows]
  exact .nil

theorem EdgeStep.frozen (step : EdgeStep ctx edge before after) (noRows : edge.sproutSites = []) : after = before := by
  obtain ⟨_, atEdge, ordered⟩ := step.ordered
  have empty : Rows ctx atEdge 0 [] before after := noRows ▸ ordered
  cases empty
  rfl

/-- Freeze is inferred from the admitted transaction grammar. It keeps both
the exact inventory and signed cut discrepancy, including a negative one. -/
theorem noRows_of_nu7 (ctx : SproutInventoryContext p script native circuit sha512 path)
    (edgeAt : ctx.EdgeAt i edge) (era : edge.result.prepared.era = .nu7) :
    edge.sproutSites = [] := by
  have member := List.mem_reverse.mp (List.mem_of_getElem? edgeAt.indexed)
  have source := (ctx.history.edgeSource member).1
  have admission := source.prepared.admission
  have selected : edge.result.checked.scope.prepared.era = .nu7 := era
  rw [selected] at admission
  exact (SproutFrozen.ofNu7 admission).noSites ctx.history member

theorem EdgeStep.frozenNu7 (step : EdgeStep ctx edge before after) (era : edge.result.prepared.era = .nu7) :
    after = before ∧ after.discrepancy edge.after = before.discrepancy edge.before :=
  let ⟨_, indexed, _⟩ := step.ordered
  ⟨step.frozen (noRows_of_nu7 ctx indexed era), step.discrepancy⟩

/-- Build the ordered certificate by checking the next row at the inventory
already calculated for its prefix. No case may jump straight to block end. -/
theorem EdgeStep.of_rows (ctx : SproutInventoryContext p script native circuit sha512 path)
    (edgeAt : ctx.EdgeAt i edge) (initial : SproutInventory)
    (past : BeforePosition edge.before.sprout.current.leafCount initial)
    (check : ∀ {j site live} (siteAt : edge.sproutSites[j]? = some site),
      Rows ctx edgeAt 0 (edge.sproutSites.take j) initial live →
      BeforePosition (edge.before.sprout.current.leafCount + 2 * j) live →
      ∃ next, RowStep ctx edgeAt siteAt live next) :
    ∃ after, EdgeStepAt ctx edgeAt initial after := by
  have append {j front tail a b c} (left : Rows ctx edgeAt j front a b)
      (right : Rows ctx edgeAt (j + front.length) tail b c) : Rows ctx edgeAt j (front ++ tail) a c := by
    induction left with
    | nil => exact right
    | cons atSite first _ ih =>
      exact .cons atSite first (ih (by simpa [Nat.add_assoc, Nat.add_comm 1] using right))
  have checkPrefix (n : Nat) (bound : n ≤ edge.sproutSites.length) :
      ∃ live, Rows ctx edgeAt 0 (edge.sproutSites.take n) initial live := by
    induction n with
    | zero => exact ⟨_, .nil⟩
    | succ j ih =>
      have lt : j < edge.sproutSites.length := by omega
      obtain ⟨live, prior⟩ := ih (Nat.le_of_lt lt)
      have beforePos := Rows.beforePosition prior (by simpa using past)
      have nrows : (edge.sproutSites.take j).length = j := by simp [Nat.min_eq_left (Nat.le_of_lt lt)]
      obtain ⟨next, row⟩ := check (List.getElem?_eq_getElem lt) prior (by simpa [nrows] using beforePos)
      refine ⟨next, ?_⟩
      rw [List.take_succ_eq_append_getElem lt]
      exact append prior (by simpa only [Nat.zero_add, nrows] using Rows.cons (List.getElem?_eq_getElem lt) row Rows.nil)
  simpa using checkPrefix edge.sproutSites.length (Nat.le_refl _)

end Zcash.Chain.Historical.Monetary.SproutInventory
