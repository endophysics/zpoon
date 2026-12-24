module

public import Zcash.Experimental.NU8.Resources.State

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.WalkInventory

open Zcash.Experimental.NU8 Zcash.Types Zcash.Validation.Historical

abbrev Error := ShieldedState.Inventory.Error

/-- The measured operation count is ordered anchor and nullifier map probes
and insertions; it does not assert unit-time maps or include extraction. -/
structure Run (α : Type) where
  result : Except Error α
  operations : Nat

def bindRun (r : Run α) (f : α → Run β) : Run β :=
  match r.result with
  | .error e => ⟨.error e, r.operations⟩
  | .ok a => let s := f a; ⟨s.result, r.operations + s.operations⟩

def checkAnchor (p : ShieldedState.Pool) (parent : NotePoolState)
    (rows : List ShieldedState.Events) : Run Unit :=
  if !ShieldedState.Inventory.anchorsPresent p rows then ⟨.error (.anchor p), 0⟩
  else
    let r := State.anchorRun parent (ShieldedState.anchors p rows)
    ⟨if r.result then .ok () else .error (.anchor p), r.lookups⟩

def insert (p : ShieldedState.Pool) (table : HashSet)
    (rows : List ShieldedState.Events) : Run HashSet :=
  let r := State.insertRun table (ShieldedState.Inventory.keys p rows)
  ⟨match r.result with | none => .error (.duplicate p) | some t => .ok t,
    r.lookups + r.inserts⟩

/-- Exactly the production guard and insertion order. A failure prevents every
later pool operation, including the final failed anchor or duplicate probe. -/
def check (s : Zcash.Validation.Historical.State) (rows : List ShieldedState.Events) : Run (ShieldedState.Triple HashSet) :=
  bindRun (checkAnchor .sapling s.sapling rows) fun _ =>
  bindRun (checkAnchor .orchard s.orchard rows) fun _ =>
  bindRun (checkAnchor .ironwood s.ironwood rows) fun _ =>
  bindRun (insert .sapling s.sapling.nullifiers rows) fun a =>
  bindRun (insert .orchard s.orchard.nullifiers rows) fun b =>
  bindRun (insert .ironwood s.ironwood.nullifiers rows) fun c =>
  ⟨.ok ⟨a,b,c⟩, 0⟩

theorem checkAnchor_result (p : ShieldedState.Pool) (s : NotePoolState)
    (rows : List ShieldedState.Events) :
    (checkAnchor p s rows).result =
      if !(ShieldedState.Inventory.anchorsPresent p rows &&
          ShieldedState.Inventory.checkAnchors s (ShieldedState.anchors p rows)) then
        .error (.anchor p) else .ok () := by
  cases a : ShieldedState.Inventory.anchorsPresent p rows <;>
    cases b : ShieldedState.Inventory.checkAnchors s (ShieldedState.anchors p rows) <;>
    simp [checkAnchor, State.anchorRun_result, a, b]

theorem insert_result (p : ShieldedState.Pool) (s : HashSet)
    (rows : List ShieldedState.Events) :
    (insert p s rows).result = ShieldedState.Inventory.checkedInsert p s (ShieldedState.Inventory.keys p rows) := by
  simp only [insert, ShieldedState.Inventory.checkedInsert, State.insertRun_result]
  split <;> simp_all

theorem bindRun_result (r : Run α) (f : α → Run β) :
    (bindRun r f).result = r.result.bind (fun a => (f a).result) := by
  cases hr : r.result <;> simp [bindRun, hr, Except.bind]

theorem check_result (s : Zcash.Validation.Historical.State) (rows : List ShieldedState.Events) :
    (check s rows).result = ShieldedState.Inventory.check s rows := by
  cases a : (ShieldedState.Inventory.anchorsPresent .sapling rows &&
      ShieldedState.Inventory.checkAnchors s.sapling (ShieldedState.anchors .sapling rows)) <;>
  cases b : (ShieldedState.Inventory.anchorsPresent .orchard rows &&
      ShieldedState.Inventory.checkAnchors s.orchard (ShieldedState.anchors .orchard rows)) <;>
  cases c : (ShieldedState.Inventory.anchorsPresent .ironwood rows &&
      ShieldedState.Inventory.checkAnchors s.ironwood (ShieldedState.anchors .ironwood rows)) <;>
    simp [check, bindRun_result, checkAnchor_result, insert_result,
      ShieldedState.Inventory.check, a, b, c, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw, pure, Except.pure]

theorem checkAnchor_bound (p : ShieldedState.Pool) (s : NotePoolState)
    (rows : List ShieldedState.Events) :
    (checkAnchor p s rows).operations ≤ (ShieldedState.anchors p rows).length := by
  simp only [checkAnchor]
  split
  · simp
  · exact State.anchorRun_bound s _

theorem insert_bound (p : ShieldedState.Pool) (s : HashSet)
    (rows : List ShieldedState.Events) :
    (insert p s rows).operations ≤ 2 * (ShieldedState.Inventory.keys p rows).length := by
  have b := State.insertRun_bounds s (ShieldedState.Inventory.keys p rows)
  simp only [insert]
  omega

theorem bindRun_bound (r : Run α) (f : α → Run β) (n m : Nat)
    (hr : r.operations ≤ n) (hf : ∀ a, (f a).operations ≤ m) :
    (bindRun r f).operations ≤ n + m := by
  cases h : r.result with
  | error e => simp [bindRun, h]; omega
  | ok a =>
    have bound := hf a
    simp only [bindRun, h]
    omega

/-- All three anchors precede all three nullifier inventories; a late
duplicate includes its failing lookup but excludes every unreached pool. -/
theorem check_bound (s : Zcash.Validation.Historical.State)
    (rows : List ShieldedState.Events) :
    (check s rows).operations ≤
      (ShieldedState.anchors .sapling rows).length +
      ((ShieldedState.anchors .orchard rows).length +
      ((ShieldedState.anchors .ironwood rows).length +
      (2 * (ShieldedState.Inventory.keys .sapling rows).length +
      (2 * (ShieldedState.Inventory.keys .orchard rows).length +
       2 * (ShieldedState.Inventory.keys .ironwood rows).length)))) := by
  unfold check
  apply bindRun_bound _ _ _ _ (checkAnchor_bound _ _ _)
  intro _
  apply bindRun_bound _ _ _ _ (checkAnchor_bound _ _ _)
  intro _
  apply bindRun_bound _ _ _ _ (checkAnchor_bound _ _ _)
  intro _
  apply bindRun_bound _ _ _ _ (insert_bound _ _ _)
  intro _
  apply bindRun_bound _ _ _ _ (insert_bound _ _ _)
  intro _
  have last := insert_bound .ironwood s.ironwood.nullifiers rows
  cases r : (insert .ironwood s.ironwood.nullifiers rows).result <;>
    simp [bindRun, r] <;> omega

/-- Parent cardinalities and fixed identifier width are exposed separately
from operation counts; balanced-map comparisons and memory copying are not
claimed to be constant cost. -/
structure Sizes where
  saplingAnchors : Nat
  orchardAnchors : Nat
  ironwoodAnchors : Nat
  saplingNullifiers : Nat
  orchardNullifiers : Nat
  ironwoodNullifiers : Nat
  keyBytes : Nat

def sizes (s : Zcash.Validation.Historical.State) : Sizes :=
  ⟨s.sapling.anchors.size, s.orchard.anchors.size, s.ironwood.anchors.size,
   s.sapling.nullifiers.size, s.orchard.nullifiers.size, s.ironwood.nullifiers.size, 32⟩

end Zcash.Experimental.NU8.Resources.WalkInventory
