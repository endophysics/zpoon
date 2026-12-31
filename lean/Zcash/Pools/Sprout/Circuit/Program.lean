module

public import Zcash.Pools.Sapling.Circuit.GadgetRows

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

open Zcash.Pools.Sapling (Fr)
open Zcash.Pools.Sapling.Circuit.R1CS

abbrev Lookup := Var → Fr

/-- Allocation order is independent of row order: some historical gadgets
    allocate an output before allocating a temporary that appears in an earlier row. -/
inductive Allocation where
  | primary (value : Lookup → Fr)
  | aux (value : Lookup → Fr)

@[inline] def Allocation.apply (step : Allocation) (a : Assignment) : Assignment :=
  match step with
  | .primary value => { a with primary := a.primary.push (value a.get) }
  | .aux value => { a with aux := a.aux.push (value a.get) }

structure Build where
  primaryCount : Nat := 1
  auxCount : Nat := 0
  rows : Array Constraint := #[]
  allocations : Array Allocation := #[]

namespace Build

def empty : Build := {}

def system (s : Build) : System := ⟨s.primaryCount, s.auxCount, s.rows.toList⟩

/-- Evaluate allocation callbacks once, strictly in synthesis order. -/
def assignment (s : Build) : Assignment :=
  s.allocations.foldl (fun a step => step.apply a) ⟨#[1], #[]⟩

abbrev Fits (s : Build) : Prop := s.assignment.Fits s.system

abbrev RowsHold (s : Build) (get : Lookup) : Prop :=
  Sapling.Circuit.GadgetRows.Holds get s.rows.toList

abbrev InBounds (s : Build) (v : Var) : Prop := v.InBounds s.primaryCount s.auxCount

abbrev SameShape (s t : Build) : Prop := s.system = t.system

@[inline] def pushAux (s : Build) (value : Lookup → Fr) : Build :=
  { s with auxCount := s.auxCount + 1, allocations := s.allocations.push (.aux value) }

@[inline] def pushPrimary (s : Build) (value : Lookup → Fr) : Build :=
  { s with primaryCount := s.primaryCount + 1, allocations := s.allocations.push (.primary value) }

@[inline] def pushRow (s : Build) (row : Constraint) : Build := { s with rows := s.rows.push row }

@[simp] theorem assignment_pushAux (s : Build) (value : Lookup → Fr) :
    (s.pushAux value).assignment = Allocation.apply (.aux value) s.assignment := by
  simp [pushAux, assignment]

@[simp] theorem assignment_pushPrimary (s : Build) (value : Lookup → Fr) :
    (s.pushPrimary value).assignment = Allocation.apply (.primary value) s.assignment := by
  simp [pushPrimary, assignment]

@[simp] theorem assignment_pushRow (s : Build) (row : Constraint) :
    (s.pushRow row).assignment = s.assignment := rfl

@[simp] theorem fits_empty : empty.Fits := by
  simp [empty, Fits, Assignment.Fits, assignment, system]

@[simp] theorem rowsHold_empty (get : Lookup) : empty.RowsHold get := by
  simp [empty, RowsHold]

theorem Fits.one {s : Build} (h : s.Fits) : s.assignment.get (.primary 0) = 1 := by
  simp [Assignment.get, h.2.2]

theorem Fits.one_inBounds {s : Build} (h : s.Fits) : s.InBounds (.primary 0) := by
  have hn := (Array.getElem?_eq_some_iff.mp h.2.2).1
  change 0 < s.primaryCount
  have he : s.assignment.primary.size = s.primaryCount := h.1
  exact he ▸ hn

@[simp] theorem fits_pushRow (s : Build) (row : Constraint) : (s.pushRow row).Fits ↔ s.Fits := Iff.rfl

theorem fits_pushAux {s : Build} (h : s.Fits) (f : Lookup → Fr) : (s.pushAux f).Fits := by
  rw [Fits, Assignment.Fits, assignment_pushAux]
  exact ⟨h.1, by simpa [Allocation.apply, system, pushAux] using h.2.1, h.2.2⟩

theorem fits_pushPrimary {s : Build} (h : s.Fits) (f : Lookup → Fr) : (s.pushPrimary f).Fits := by
  have h0 := (Array.getElem?_eq_some_iff.mp h.2.2).1
  rw [Fits, Assignment.Fits, assignment_pushPrimary]
  refine ⟨?_, h.2.1, ?_⟩
  · simpa [Allocation.apply, system, pushPrimary] using h.1
  · change (s.assignment.primary.push (f s.assignment.get))[0]? = _
    simpa only [Array.getElem?_push, Nat.ne_of_lt h0, ↓reduceIte] using h.2.2

@[simp] theorem rowsHold_pushRow (s : Build) (row : Constraint) (get : Lookup) :
    (s.pushRow row).RowsHold get ↔ s.RowsHold get ∧ row.Holds get := by
  simp only [RowsHold, Sapling.Circuit.GadgetRows.Holds, pushRow, Array.toList_push,
    List.mem_append, List.mem_singleton]
  constructor
  · intro h
    exact ⟨fun r hr => h r (.inl hr), h row (.inr rfl)⟩
  · intro h r hr
    rcases hr with hr | rfl
    · exact h.1 r hr
    · exact h.2

/-- Agreement concerns only previously allocated wires. -/
def Agrees (s : Build) (left right : Lookup) : Prop :=
  ∀ v, s.InBounds v → left v = right v

/-- Both namespaces and the ordered row prefix are preserved. In witness mode
    realization also preserves the values of all previously allocated wires. -/
structure Extends (s t : Build) : Prop where
  primary : s.primaryCount ≤ t.primaryCount
  aux : s.auxCount ≤ t.auxCount
  rows : s.rows.toList <+: t.rows.toList
  agrees : s.Fits → s.Agrees s.assignment.get t.assignment.get

namespace Extends

theorem refl (s : Build) : s.Extends s := ⟨le_rfl, le_rfl, ⟨[], by simp⟩, fun _ _ _ => rfl⟩

theorem inBounds {s t : Build} (h : s.Extends t) {v : Var} (hv : s.InBounds v) : t.InBounds v := by
  cases v with
  | primary _ => exact Nat.lt_of_lt_of_le hv h.primary
  | aux _ => exact Nat.lt_of_lt_of_le hv h.aux

theorem trans {s t u : Build} (h : s.Extends t) (k : t.Extends u) (ht : s.Fits → t.Fits) :
    s.Extends u :=
  ⟨h.primary.trans k.primary, h.aux.trans k.aux, h.rows.trans k.rows,
    fun hs v hv => (h.agrees hs v hv).trans (k.agrees (ht hs) v (h.inBounds hv))⟩

theorem rowsHold {s t : Build} (h : s.Extends t) {get : Lookup} (ht : t.RowsHold get) :
    s.RowsHold get := fun r hr => ht r (h.rows.subset hr)

end Extends

theorem extends_pushAux (s : Build) (f : Lookup → Fr) : s.Extends (s.pushAux f) := by
  refine ⟨le_rfl, Nat.le_succ _, ⟨[], by simp [pushAux]⟩, ?_⟩
  intro hs v hv
  cases v with
  | primary _ => rw [assignment_pushAux]; rfl
  | aux i =>
    have he : s.assignment.aux.size = s.auxCount := hs.2.1
    have hi : i < s.assignment.aux.size := he.symm ▸ hv
    simp [Allocation.apply, Assignment.get, Array.getElem?_push, hi, Nat.ne_of_lt hi]

theorem extends_pushPrimary (s : Build) (f : Lookup → Fr) : s.Extends (s.pushPrimary f) := by
  refine ⟨Nat.le_succ _, le_rfl, ⟨[], by simp [pushPrimary]⟩, ?_⟩
  intro hs v hv
  cases v with
  | primary i =>
    have he : s.assignment.primary.size = s.primaryCount := hs.1
    have hi : i < s.assignment.primary.size := he.symm ▸ hv
    simp [Allocation.apply, Assignment.get, Array.getElem?_push, hi, Nat.ne_of_lt hi]
  | aux _ => rw [assignment_pushPrimary]; rfl

theorem extends_pushRow (s : Build) (r : Constraint) : s.Extends (s.pushRow r) :=
  ⟨le_rfl, le_rfl, ⟨[r], by simp [pushRow]⟩, fun _ _ _ => rfl⟩

theorem get_pushAux {s : Build} (hs : s.Fits) (f : Lookup → Fr) :
    (s.pushAux f).assignment.get (.aux s.auxCount) = f s.assignment.get := by
  have he : s.assignment.aux.size = s.auxCount := hs.2.1
  simp only [assignment_pushAux, Allocation.apply, Assignment.get]
  rw [Array.getElem?_push, ← he]
  simp

theorem get_pushPrimary {s : Build} (hs : s.Fits) (f : Lookup → Fr) :
    (s.pushPrimary f).assignment.get (.primary s.primaryCount) = f s.assignment.get := by
  have he : s.assignment.primary.size = s.primaryCount := hs.1
  simp only [assignment_pushPrimary, Allocation.apply, Assignment.get]
  rw [Array.getElem?_push, ← he]
  simp

theorem lc_agrees {s : Build} {p q : Lookup} (h : s.Agrees p q) {lc : LC}
    (bounds : lc.InBounds s.primaryCount s.auxCount) : lc.eval p = lc.eval q := by
  induction lc with
  | nil => rfl
  | cons t ts ih =>
    rw [LC.eval_cons, LC.eval_cons, h t.var (bounds t (by simp)),
      ih (fun u hu => bounds u (List.mem_cons_of_mem _ hu))]

theorem row_agrees {s : Build} {p q : Lookup} (h : s.Agrees p q) {row : Constraint}
    (hb : row.InBounds s.primaryCount s.auxCount) : row.Holds p ↔ row.Holds q := by
  unfold Constraint.Holds
  rw [lc_agrees h hb.1, lc_agrees h hb.2.1, lc_agrees h hb.2.2]

theorem rows_agree {s : Build} {p q : Lookup} (h : s.Agrees p q)
    (hb : s.system.WellFormed) : s.RowsHold p ↔ s.RowsHold q :=
  ⟨fun hp r hr => (row_agrees h (hb.2 r hr)).mp (hp r hr),
    fun hq r hr => (row_agrees h (hb.2 r hr)).mpr (hq r hr)⟩

theorem mono_bounds {v : Var} {p n p' n' : Nat} (h : v.InBounds p n)
    (hp : p ≤ p') (hn : n ≤ n') : v.InBounds p' n' := by
  cases v
  · exact Nat.lt_of_lt_of_le h hp
  · exact Nat.lt_of_lt_of_le h hn

theorem row_mono_bounds {r : Constraint} {p n p' n' : Nat}
    (h : r.InBounds p n) (hp : p ≤ p') (hn : n ≤ n') : r.InBounds p' n' :=
  ⟨fun t ht => mono_bounds (h.1 t ht) hp hn, fun t ht => mono_bounds (h.2.1 t ht) hp hn,
    fun t ht => mono_bounds (h.2.2 t ht) hp hn⟩

theorem scoped_pushAux {s : Build} (hs : s.system.WellFormed) (f : Lookup → Fr) :
    (s.pushAux f).system.WellFormed :=
  ⟨hs.1, fun r hr => row_mono_bounds (hs.2 r hr) le_rfl (Nat.le_succ _)⟩

theorem scoped_pushPrimary {s : Build} (hs : s.system.WellFormed) (f : Lookup → Fr) :
    (s.pushPrimary f).system.WellFormed :=
  ⟨Nat.lt_succ_of_lt hs.1, fun r hr => row_mono_bounds (hs.2 r hr) (Nat.le_succ _) le_rfl⟩

theorem scoped_pushRow {s : Build} (hs : s.system.WellFormed) {r : Constraint}
    (hr : r.InBounds s.primaryCount s.auxCount) : (s.pushRow r).system.WellFormed := by
  refine ⟨hs.1, fun x hx => ?_⟩
  change x ∈ (s.rows.push r).toList at hx
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hs.2 x hx
  · exact hr

@[simp] theorem scoped_empty : empty.system.WellFormed := by
  simp [empty, system, System.WellFormed]

end Build

abbrev Program := StateM Build

@[inline] def allocAux (value : Lookup → Fr) : Program Var :=
  fun s => (.aux s.auxCount, s.pushAux value)

@[inline] def allocPrimary (value : Lookup → Fr) : Program Var :=
  fun s => (.primary s.primaryCount, s.pushPrimary value)

@[inline] def emit (row : Constraint) : Program Unit := fun s => ((), s.pushRow row)

namespace Program

def lower (p : Program α) : α × System :=
  let (result, s) := p.run Build.empty
  (result, s.system)

def construct (p : Program α) : α × Assignment :=
  let (result, s) := p.run Build.empty
  (result, s.assignment)

@[simp] theorem run_bind (p : Program α) (q : α → Program β) (s : Build) :
    (p >>= q).run s = (q (p.run s).1).run (p.run s).2 := rfl

@[simp] theorem run_pure (a : α) (s : Build) : (pure a : Program α).run s = (a, s) := rfl

@[simp] theorem run_allocAux (f : Lookup → Fr) (s : Build) :
    (allocAux f).run s = (.aux s.auxCount, s.pushAux f) := rfl

@[simp] theorem run_allocPrimary (f : Lookup → Fr) (s : Build) :
    (allocPrimary f).run s = (.primary s.primaryCount, s.pushPrimary f) := rfl

@[simp] theorem run_emit (r : Constraint) (s : Build) : (emit r).run s = ((), s.pushRow r) := rfl

/-- Two producers lower to exactly the same output handle and ordered system
    even when started with different witness callbacks for the same prefix. -/
def ShapeEq (p q : Program α) : Prop :=
  ∀ s t, s.SameShape t → (p.run s).1 = (q.run t).1 ∧ (p.run s).2.SameShape (q.run t).2

namespace ShapeEq

theorem pure (a : α) : ShapeEq (Pure.pure a) (Pure.pure a) := fun _ _ h => ⟨rfl, h⟩

theorem bind {p q : Program α} {f g : α → Program β}
    (h : ShapeEq p q) (k : ∀ a, ShapeEq (f a) (g a)) : ShapeEq (p >>= f) (q >>= g) := by
  intro s t hst
  obtain ⟨ha, he⟩ := h s t hst
  simpa only [run_bind, ← ha] using k (p.run s).1 _ _ he

theorem allocAux (f g : Lookup → Fr) : ShapeEq (Circuit.allocAux f) (Circuit.allocAux g) := by
  intro s t h
  have hp := congrArg System.primaryCount h
  have hn := congrArg System.auxCount h
  have hr := congrArg System.rows h
  exact ⟨congrArg Var.aux hn, congrArg₂ (fun p (rest : Nat × List Constraint) =>
    System.mk p (rest.1 + 1) rest.2) hp (congrArg₂ Prod.mk hn hr)⟩

theorem allocPrimary (f g : Lookup → Fr) : ShapeEq (Circuit.allocPrimary f) (Circuit.allocPrimary g) := by
  intro s t h
  have hp := congrArg System.primaryCount h
  have hn := congrArg System.auxCount h
  have hr := congrArg System.rows h
  exact ⟨congrArg Var.primary hp, congrArg₂ (fun p (rest : Nat × List Constraint) =>
    System.mk (p + 1) rest.1 rest.2) hp (congrArg₂ Prod.mk hn hr)⟩

theorem emit (row : Constraint) : ShapeEq (Circuit.emit row) (Circuit.emit row) := by
  intro s t h
  have hp := congrArg System.primaryCount h
  have hn := congrArg System.auxCount h
  have hr := congrArg System.rows h
  refine ⟨rfl, ?_⟩
  simpa only [run_emit, Build.SameShape, Build.system, Build.pushRow, Array.toList_push] using
    congrArg₂ (fun p (rest : Nat × List Constraint) => System.mk p rest.1 (rest.2 ++ [row]))
      hp (congrArg₂ Prod.mk hn hr)

end ShapeEq

/-- Local certification with a shared R1CS interpretation. Soundness reasons
    about any final valuation. Completeness reasons about the actual forward
    execution of the recorded producers, starting with a satisfying prefix. -/
structure Verified (s : Build) (p : Program α) (pre : Lookup → Prop) (post : α → Lookup → Prop) : Prop where
  «extends» : s.Extends (p.run s).2
  fits : s.Fits → (p.run s).2.Fits
  «scoped» : s.system.WellFormed → (p.run s).2.system.WellFormed
  sound : ∀ get, get (.primary 0) = 1 → (p.run s).2.RowsHold get → pre get → post (p.run s).1 get
  complete : s.system.WellFormed → s.Fits → s.RowsHold s.assignment.get → pre s.assignment.get →
    let (a, t) := p.run s
    t.Fits ∧ t.RowsHold t.assignment.get ∧ post a t.assignment.get

namespace Verified

theorem pure {s : Build} {a : α} {pre : Lookup → Prop} {post : α → Lookup → Prop}
    (h : ∀ get, pre get → post a get) : Verified s (Pure.pure a) pre post :=
  ⟨Build.Extends.refl _, id, id, fun get _ _ hg => h get hg, fun _ hs hr hp => ⟨hs, hr, h _ hp⟩⟩

theorem mono {s : Build} {p : Program α} {pre pre' : Lookup → Prop} {post post' : α → Lookup → Prop}
    (h : Verified s p pre post) (hin : ∀ get, pre' get → pre get)
    (hout : ∀ a get, post a get → post' a get) : Verified s p pre' post' := by
  refine ⟨h.extends, h.fits, h.scoped, fun get h1 hr hp => hout _ get (h.sound get h1 hr (hin _ hp)), ?_⟩
  intro hw hs hr hp
  obtain ⟨ht, htrows, htpost⟩ := h.complete hw hs hr (hin _ hp)
  exact ⟨ht, htrows, hout _ _ htpost⟩

theorem bind {s : Build} {p : Program α} {q : α → Program β}
    {pre : Lookup → Prop} {mid : α → Lookup → Prop} {post : β → Lookup → Prop}
    (h : Verified s p pre mid) (k : Verified (p.run s).2 (q (p.run s).1) (mid (p.run s).1) post) :
    Verified s (p >>= q) pre post := by
  refine ⟨h.extends.trans k.extends h.fits, k.fits ∘ h.fits, k.scoped ∘ h.scoped, ?_, ?_⟩
  · exact fun get h1 hr hp => k.sound get h1 hr (h.sound get h1 (k.extends.rowsHold hr) hp)
  · intro hw hs hr hp
    obtain ⟨ht, htrows, hmid⟩ := h.complete hw hs hr hp
    exact k.complete (h.scoped hw) ht htrows hmid

theorem frame {s : Build} {p : Program α} {pre q : Lookup → Prop} {post : α → Lookup → Prop}
    (h : Verified s p pre post) (hq : ∀ x y, s.Agrees x y → q x → q y) :
    Verified s p (fun get => pre get ∧ q get) (fun a get => post a get ∧ q get) := by
  refine ⟨h.extends, h.fits, h.scoped, fun get h1 hr hp => ⟨h.sound get h1 hr hp.1, hp.2⟩, ?_⟩
  intro hw hs hr hp
  obtain ⟨ht, htrows, hpost⟩ := h.complete hw hs hr hp.1
  exact ⟨ht, htrows, hpost, hq _ _ (h.extends.agrees hs) hp.2⟩

/-- Interpret the final rows on an arbitrary satisfying R1CS assignment. -/
theorem sound_of_satisfied {s : Build} {p : Program α} {pre : Lookup → Prop}
    {post : α → Lookup → Prop} (h : Verified s p pre post) {a : Assignment}
    (ha : Satisfied (p.run s).2.system a) (hp : pre a.get) : post (p.run s).1 a.get :=
  h.sound _ (by simp [Assignment.get, ha.2.1.2.2]) ha.2.2 hp

/-- Execute from the historical initial namespace: only primary wire zero is
    present. Completeness supplies an assignment of the actual lowered system. -/
theorem construct_satisfied {p : Program α} {pre : Lookup → Prop} {post : α → Lookup → Prop}
    (h : Verified Build.empty p pre post) (hp : pre Build.empty.assignment.get) :
    Satisfied p.lower.2 p.construct.2 ∧ post p.construct.1 p.construct.2.get := by
  obtain ⟨hf, hr, hpost⟩ := h.complete Build.scoped_empty Build.fits_empty (Build.rowsHold_empty _) hp
  exact ⟨⟨h.scoped Build.scoped_empty, hf, hr⟩, hpost⟩

end Verified

theorem allocAux_verified (s : Build) (f : Lookup → Fr) :
    Verified s (allocAux f) (fun _ => True) (fun v _ => (s.pushAux f).InBounds v) := by
  let h := s.extends_pushAux f
  refine ⟨h, (Build.fits_pushAux · f), (Build.scoped_pushAux · f), ?_, ?_⟩
  · exact fun _ _ _ _ => Nat.lt_succ_self _
  · intro hw hs hr _
    exact ⟨Build.fits_pushAux hs f, (Build.rows_agree (h.agrees hs) hw).mp hr, Nat.lt_succ_self _⟩

theorem allocPrimary_verified (s : Build) (f : Lookup → Fr) :
    Verified s (allocPrimary f) (fun _ => True) (fun v _ => (s.pushPrimary f).InBounds v) := by
  let h := s.extends_pushPrimary f
  refine ⟨h, (Build.fits_pushPrimary · f), (Build.scoped_pushPrimary · f), ?_, ?_⟩
  · exact fun _ _ _ _ => Nat.lt_succ_self _
  · intro hw hs hr _
    exact ⟨Build.fits_pushPrimary hs f, (Build.rows_agree (h.agrees hs) hw).mp hr, Nat.lt_succ_self _⟩

theorem emit_verified (s : Build) (r : Constraint) (scope : r.InBounds s.primaryCount s.auxCount) :
    Verified s (emit r) (fun get => r.Holds get) (fun _ get => r.Holds get) := by
  refine ⟨s.extends_pushRow r, id, (Build.scoped_pushRow · scope), fun _ _ _ hp => hp, ?_⟩
  intro _ hs hr hp
  exact ⟨hs, (Build.rowsHold_pushRow ..).mpr ⟨hr, hp⟩, hp⟩

end Program

end Zcash.Pools.Sprout.Circuit
