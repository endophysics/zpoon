module

public import Zcash.Experimental.NU8.Acceptance.RedPallas.Operation

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.RedPallas

open Zcash.Types Zcash.Encoding.Fields
open Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Experimental.NU8.Acceptance.MixedShielded (ActionFold Evidence OldPool OldRow association)
open Zcash.Experimental.NU8.Acceptance.Pallas (Expected)
open Zcash.Validation.Historical Zcash.Pools.Orchard

abbrev MixedJob := MixedShielded.Job

/-- Source signatures in V7 wire order. Neither proof rows nor eligibility
flags enter this inventory. Binding has its own site and message. -/
def modernOperations (i : Nat) (j : MixedJob) (p : ActionPlan) (key : Hash32) : List Operation :=
  p.actions.zipIdx.map (fun (a, n) => ⟨i, j, some n, a.effect.rk, a.auth.message, a.auth.signature⟩) ++
    [⟨i, j, none, key, p.binding.message, p.binding.signature⟩]

/-- Historical signatures retain the single common message and the original
wire spans, with no V7 variant or site digest imposed on them. -/
def oldOperations (i : Nat) (j : MixedJob) (r : OldRow) (component : WireV5.View)
    (tail : WireV5.Tail.View) (key : Hash32) : List Operation :=
  (component.actions.zip tail.actionSigs).zipIdx.map (fun ((a, sig), n) =>
    ⟨i, j, some n, a.rk, r.message, sig.extract r.view.bytes⟩) ++
    [⟨i, j, none, key, r.message, tail.bindingSig.extract r.view.bytes⟩]

/-- Old rows may dispatch either Action pool, but never Sapling here. -/
def oldActionPool (ironwood : Bool) : OldPool := if ironwood then .ironwood else .orchard

def historicalPool (ironwood : Bool) : ActionAuthorization.Pool :=
  if ironwood then .ironwood else .orchard

/-- Complete local ordinal readback, including the sole binding position and
absence of any extra checks. The outer option denotes list presence. -/
def OrdinalInventory (ops : List Operation) (count : Nat) : Prop :=
  ∀ n : Nat, ops[n]?.map Operation.ordinal =
    if n < count then some (some n) else if n = count then some none else none

theorem OrdinalInventory.unique {ops count} (inventory : OrdinalInventory ops count)
    {n k : Nat} {a b : Operation} (atA : ops[n]? = some a) (atB : ops[k]? = some b)
    (same : a.ordinal = b.ordinal) : n = k := by
  have left := inventory n
  have right := inventory k
  simp only [atA, atB, Option.map_some] at left right
  split at left <;> split at right
  · exact Option.some.inj (Option.some.inj (left.symm.trans (same ▸ right)))
  · split at right <;> simp_all
  · split at left <;> simp_all
  · split at left <;> split at right <;> simp_all

theorem OrdinalInventory.owner {ops count} (inventory : OrdinalInventory ops count)
    {n : Nat} {op : Operation} (found : ops[n]? = some op) :
    (n < count ∧ op.ordinal = some n) ∨ (n = count ∧ op.ordinal = none) := by
  have ordinal := inventory n
  simp only [found, Option.map_some] at ordinal
  split at ordinal
  · exact .inl ⟨by assumption, Option.some.inj ordinal⟩
  · split at ordinal
    · exact .inr ⟨by assumption, Option.some.inj ordinal⟩
    · contradiction

private theorem ordinals {α : Type} (xs : List α) (make : α → Nat → Operation) (bind : Operation)
    (action : ∀ a n, (make a n).ordinal = some n) (binding : bind.ordinal = none) :
    OrdinalInventory (xs.zipIdx.map (fun (a,n) => make a n) ++ [bind]) xs.length := by
  intro n
  by_cases within : n < xs.length
  · rw [List.getElem?_append_left (by simpa using within)]
    simp [within, action]
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt within)]
    simp only [within, ↓reduceIte]
    simp only [List.length_map, List.length_zipIdx]
    by_cases atBinding : n = xs.length
    · simp [atBinding, binding]
    · have after : n - xs.length ≠ 0 := by omega
      simp [atBinding, after]

theorem modern_ordinals (i : Nat) (j : MixedJob) (p : ActionPlan) (key : Hash32) :
    OrdinalInventory (modernOperations i j p key) p.actions.length := by
  unfold modernOperations
  exact ordinals p.actions (fun a n => ⟨i,j,some n,a.effect.rk,a.auth.message,a.auth.signature⟩)
    ⟨i,j,none,key,p.binding.message,p.binding.signature⟩ (by intros; rfl) rfl

theorem old_ordinals (i : Nat) (j : MixedJob) (r : OldRow) (component : WireV5.View)
    (tail : WireV5.Tail.View) (key : Hash32) (sizes : component.actions.length = tail.actionSigs.length) :
    OrdinalInventory (oldOperations i j r component tail key) component.actions.length := by
  unfold oldOperations
  have same : (component.actions.zip tail.actionSigs).length = component.actions.length := by
    rw [List.length_zip, ← sizes, min_self]
  rw [← same]
  exact ordinals (component.actions.zip tail.actionSigs)
    (fun (a,sig) n => ⟨i,j,some n,a.rk,r.message,sig.extract r.view.bytes⟩)
    ⟨i,j,none,key,r.message,tail.bindingSig.extract r.view.bytes⟩ (by rintro ⟨a,sig⟩ n; rfl) rfl

theorem modern_action_at {i : Nat} {j : MixedJob} {p : ActionPlan} {key : Hash32}
    {n : Nat} {a : Action} (hit : p.actions[n]? = some a) :
    (modernOperations i j p key)[n]? = some
      ⟨i, j, some n, a.effect.rk, a.auth.message, a.auth.signature⟩ := by
  have within := (List.getElem?_eq_some_iff.mp hit).1
  unfold modernOperations
  rw [List.getElem?_append_left (by simpa using within)]
  simp [List.getElem?_map, List.getElem?_zipIdx, hit]

theorem modern_binding_at (i : Nat) (j : MixedJob) (p : ActionPlan) (key : Hash32) :
    (modernOperations i j p key)[p.actions.length]? = some
      ⟨i, j, none, key, p.binding.message, p.binding.signature⟩ := by
  unfold modernOperations
  rw [List.getElem?_append_right (by simp)]
  simp

private theorem zip_at {α β : Type} {xs : List α} {ys : List β} {n : Nat} {a : α} {b : β}
    (atA : xs[n]? = some a) (atB : ys[n]? = some b) : (xs.zip ys)[n]? = some (a,b) := by
  obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.mp atA
  obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.mp atB
  exact List.getElem?_eq_some_iff.mpr ⟨by rw [List.length_zip]; omega, by simp⟩

theorem old_action_at {i : Nat} {j : MixedJob} {r : OldRow} {component : WireV5.View}
    {tail : WireV5.Tail.View} {key : Hash32} {n : Nat} {a : WireV5.Action.View} {sig : Span}
    (hit : component.actions[n]? = some a) (record : tail.actionSigs[n]? = some sig) :
    (oldOperations i j r component tail key)[n]? = some
      ⟨i, j, some n, a.rk, r.message, sig.extract r.view.bytes⟩ := by
  have both := zip_at hit record
  have within := (List.getElem?_eq_some_iff.mp both).1
  unfold oldOperations
  rw [List.getElem?_append_left (by simpa using within)]
  simp [List.getElem?_map, List.getElem?_zipIdx, both]

theorem old_binding_at (i : Nat) (j : MixedJob) (r : OldRow) (component : WireV5.View)
    (tail : WireV5.Tail.View) (key : Hash32) (sizes : component.actions.length = tail.actionSigs.length) :
    (oldOperations i j r component tail key)[component.actions.length]? = some
      ⟨i, j, none, key, r.message, tail.bindingSig.extract r.view.bytes⟩ := by
  unfold oldOperations
  rw [List.getElem?_append_right (by simp [List.length_zip, ← sizes])]
  simp [List.length_zip, ← sizes]

/-- An unrelated Sapling call never becomes a local invocation, including
its binding call. This holds without even assuming a shaped transcript. -/
theorem operations_sapling {j : MixedJob} (sapling : j.pool = .sapling) (i : Nat) (calls : List Call) :
    operations i j calls = [] := by
  simp [operations, operation, sapling]

private theorem project_map {α : Type} {i : Nat} {j : MixedJob}
    (pool : j.pool ≠ .sapling) (xs : List α) (index : α → Nat) (key : α → Hash32)
    (message : α → Zcash.Primitives.Blake2b256.Digest) (bytes : α → ByteArray) :
    operations i j (xs.map (fun a => ⟨.actionSignature (index a), .signature (key a) (message a) (bytes a)⟩)) =
      xs.map (fun a => ⟨i, j, some (index a), key a, message a, bytes a⟩) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [operations] at ih
    simp only [List.map_cons, operations, List.filterMap_cons, operation, pool, ↓reduceIte, ih]

theorem modern_operations_callsWith {j : Job} {p : ActionPlan} (i : Nat)
    (bundle : j.bundle = .protocol p) (rows : List (List Hash32)) (key : Hash32) :
    operations i (.modern j) (p.callsWith rows key) = modernOperations i (.modern j) p key := by
  have pool : (MixedShielded.Job.modern j).pool ≠ .sapling := by
    cases h : p.pool <;> simp [MixedShielded.Job.pool, bundle, h]
  unfold ActionPlan.callsWith modernOperations
  simp only [operations, List.filterMap_cons, List.filterMap_append, operation, pool, ↓reduceIte,
    List.filterMap_nil]
  exact congrArg (· ++ [⟨i, .modern j, none, key, p.binding.message, p.binding.signature⟩])
    (project_map pool p.actions.zipIdx Prod.snd (·.1.effect.rk) (·.1.auth.message) (·.1.auth.signature))

/-- The gate's exact stream for an associated V7 Action job and the
independent concrete fold for its binding key. No accepted bits are needed. -/
theorem modern_inventory {j : Job} {p : ActionPlan} {e : Evidence} {x : Expected} (i : Nat)
    (bundle : j.bundle = .protocol p) (associated : association (.modern j) e = true)
    (calls : e.receipts.map Receipt.call = x.calls) (key : e.derived = x.derived)
    (fold : (MixedShielded.Job.modern j).BindingFold Zcash.Primitives.Pallas.group e) :
    operations i (.modern j) x.calls = modernOperations i (.modern j) p x.derived ∧
      ActionFold Zcash.Primitives.Pallas.group (p.actions.map (·.effect.cv)) p.source.owner.balance x.derived := by
  have checked : checkAction e.derived p e.receipts = true := by
    simpa [association, Answer.checked, bundle] using associated
  obtain ⟨_,rows,_,_,_,_,exactCalls,_⟩ := checkAction_sound checked
  rw [calls, key] at exactCalls
  refine ⟨?_, ?_⟩
  · rw [exactCalls, ActionPlan.calls]
    exact modern_operations_callsWith i bundle _ _
  · simpa only [MixedShielded.Job.BindingFold, MixedShielded.Job.KeyFold, bundle, key] using fold

/-- Ordered historical readback of the complete original region, including
its common message and binding key's signed commitment fold. -/
structure OldInventory (i : Nat) (r : OldRow) (ironwood : Bool) (x : Expected)
    (component : WireV5.View) (tail : WireV5.Tail.View) : Prop where
  region : r.view.region (historicalPool ironwood) = some component
  tailAt : component.tail = some tail
  sizes : component.actions.length = tail.actionSigs.length
  exactCalls : operations i (.old r (oldActionPool ironwood)) x.calls =
    oldOperations i (.old r (oldActionPool ironwood)) r component tail x.derived
  bindingFold : ActionFold Zcash.Primitives.Pallas.group (component.actions.map (·.cv)) tail.balance x.derived

theorem old_inventory {r : OldRow} {e : Evidence} {x : Expected} (i : Nat) (ironwood : Bool)
    (associated : association (.old r (oldActionPool ironwood)) e = true)
    (calls : e.receipts.map Receipt.call = x.calls) (key : e.derived = x.derived)
    (fold : (MixedShielded.Job.old r (oldActionPool ironwood)).BindingFold Zcash.Primitives.Pallas.group e) :
    ∃ component tail, OldInventory i r ironwood x component tail := by
  have checked : MixedShielded.checkOldAction r ironwood e.derived e.receipts = true := by
    cases ironwood <;> exact associated
  obtain ⟨component,tail,rows,region,tailAt,sizes,_,_,exactCalls⟩ :=
    MixedShielded.checkOldAction_source checked
  change r.view.region (historicalPool ironwood) = some component at region
  have pool : (MixedShielded.Job.old r (oldActionPool ironwood)).pool ≠ .sapling := by
    cases ironwood <;> simp [oldActionPool, MixedShielded.Job.pool]
  refine ⟨component, tail, region, tailAt, sizes, ?_, ?_⟩
  · rw [calls, key] at exactCalls
    rw [exactCalls]
    unfold oldOperations
    simp only [operations, List.filterMap_cons, List.filterMap_append, operation, pool, ↓reduceIte,
      List.filterMap_nil]
    exact congrArg (· ++ [⟨i, .old r (oldActionPool ironwood), none, x.derived, r.message,
        tail.bindingSig.extract r.view.bytes⟩])
      (project_map pool (component.actions.zip tail.actionSigs).zipIdx Prod.snd (·.1.1.rk)
        (fun _ => r.message) (fun a => a.1.2.extract r.view.bytes))
  · cases ironwood
    · change r.view.region .orchard = some component at region
      simpa [MixedShielded.Job.BindingFold, MixedShielded.Job.KeyFold, oldActionPool, region, tailAt, key] using fold
    · change r.view.region .ironwood = some component at region
      simpa [MixedShielded.Job.BindingFold, MixedShielded.Job.KeyFold, oldActionPool, region, tailAt, key] using fold

theorem OldInventory.ordinals {i r ironwood x component tail}
    (inventory : OldInventory i r ironwood x component tail) :
    OrdinalInventory (operations i (.old r (oldActionPool ironwood)) x.calls) component.actions.length := by
  rw [inventory.exactCalls]
  exact old_ordinals _ _ _ _ _ _ inventory.sizes

theorem OldInventory.actionAt {i r ironwood x component tail}
    (inventory : OldInventory i r ironwood x component tail) {n : Nat} {a : WireV5.Action.View}
    (hit : component.actions[n]? = some a) :
    ∃ sig, tail.actionSigs[n]? = some sig ∧
      (operations i (.old r (oldActionPool ironwood)) x.calls)[n]? = some
        ⟨i, .old r (oldActionPool ironwood), some n, a.rk, r.message, sig.extract r.view.bytes⟩ := by
  have within := (List.getElem?_eq_some_iff.mp hit).1
  rw [inventory.sizes] at within
  have record : tail.actionSigs[n]? = some tail.actionSigs[n] := List.getElem?_eq_some_iff.mpr ⟨within, rfl⟩
  refine ⟨_,record,?_⟩
  rw [inventory.exactCalls]
  exact old_action_at hit record

theorem OldInventory.bindingAt {i r ironwood x component tail}
    (inventory : OldInventory i r ironwood x component tail) :
    (operations i (.old r (oldActionPool ironwood)) x.calls)[component.actions.length]? =
      some ⟨i, .old r (oldActionPool ironwood), none, x.derived, r.message, tail.bindingSig.extract r.view.bytes⟩ := by
  rw [inventory.exactCalls]
  exact old_binding_at _ _ _ _ _ _ inventory.sizes

end Zcash.Experimental.NU8.Acceptance.RedPallas
