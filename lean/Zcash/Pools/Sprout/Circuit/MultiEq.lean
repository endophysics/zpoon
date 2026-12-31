module

public import Zcash.Pools.Sprout.Circuit.Program
public import Zcash.Pools.Sapling.Circuit.BlakeMultiEq

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

open Sapling.Circuit.R1CS
open Sapling.Circuit.Blake (Lane width pack packedRow packedRow_iff packedRow_of_equal scale)

/-- The selected SHA-256 compression owns one Bellman `MultiEq` scope. The
    pending lanes are in insertion order, with the first lane least weighted. -/
structure MultiEq where
  lanes : List Lane := []

namespace MultiEq

abbrev Program := StateT MultiEq Circuit.Program

def empty : MultiEq := ⟨[]⟩

def Bounded (q : MultiEq) (get : Lookup) : Prop := ∀ l ∈ q.lanes, l.Bounded get

def Equal (q : MultiEq) (get : Lookup) : Prop := ∀ l ∈ q.lanes, l.Equal get

def LaneScoped (s : Build) (l : Lane) : Prop :=
  0 < l.width ∧ l.left.InBounds s.primaryCount s.auxCount ∧
    l.right.InBounds s.primaryCount s.auxCount

def Scoped (q : MultiEq) (s : Build) : Prop :=
  width q.lanes < 254 ∧ ∀ l ∈ q.lanes, LaneScoped s l

def lift (p : Circuit.Program α) : Program α := fun q => do return (← p, q)

/-- Bellman checks the limit before inserting the new equation; the trailing
    scope flush is separate. This function is called after all carry-bit rows. -/
def admit (l : Lane) : Program Unit := fun q => do
  if 254 ≤ width q.lanes + l.width then
    emit (packedRow q.lanes)
    return ((), ⟨[l]⟩)
  else
    return ((), ⟨q.lanes ++ [l]⟩)

def flush (q : MultiEq) : Circuit.Program Unit :=
  if 0 < width q.lanes then emit (packedRow q.lanes) else pure ()

def run (m : Program α) : Circuit.Program α := do
  let (a, q) ← m.run empty
  flush q
  return a

abbrev exec (m : Program α) (s : Build) (q : MultiEq) : (α × MultiEq) × Build :=
  (m.run q).run s

@[simp] theorem exec_pure (a : α) (s : Build) (q : MultiEq) :
    exec (pure a : Program α) s q = ((a, q), s) := rfl

@[simp] theorem exec_lift (p : Circuit.Program α) (s : Build) (q : MultiEq) :
    exec (lift p) s q = (((p.run s).1, q), (p.run s).2) := rfl

@[simp] theorem exec_bind (m : Program α) (k : α → Program β) (s : Build) (q : MultiEq) :
    exec (m >>= k) s q = exec (k (exec m s q).1.1) (exec m s q).2 (exec m s q).1.2 := rfl

@[simp] theorem scoped_empty (s : Build) : empty.Scoped s := by simp [empty, Scoped, width]
@[simp] theorem bounded_empty (get : Lookup) : empty.Bounded get := by simp [empty, Bounded]
@[simp] theorem equal_empty (get : Lookup) : empty.Equal get := by simp [empty, Equal]

private theorem width_append (a b : List Lane) : width (a ++ b) = width a + width b := by
  simp [width]

private theorem scaled_scope {s : Build} {lc : LC} (h : lc.InBounds s.primaryCount s.auxCount)
    (c : Sapling.Fr) : (scale c lc).InBounds s.primaryCount s.auxCount := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact h u hu

private theorem packed_scope {s : Build} (q : MultiEq) (h : q.Scoped s)
    (hOne : 0 < s.primaryCount) : (packedRow q.lanes).InBounds s.primaryCount s.auxCount := by
  have side (f : Lane → LC) (ls : List Lane)
      (hs : ∀ l ∈ ls, (f l).InBounds s.primaryCount s.auxCount) :
      (pack f ls).InBounds s.primaryCount s.auxCount := by
    induction ls with
    | nil => simp [pack, LC.InBounds]
    | cons l ls ih =>
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hs l (by simp) t ht
      · exact scaled_scope (ih fun l hl => hs l (List.mem_cons_of_mem _ hl)) _ t ht
  exact ⟨side _ q.lanes (fun l hl => (h.2 l hl).2.1),
    by simpa [packedRow, LC.InBounds, Sapling.Circuit.Blake.one, Var.InBounds],
    side _ q.lanes (fun l hl => (h.2 l hl).2.2)⟩

private theorem exists_pos_of_mem {q : MultiEq} {s : Build} (h : q.Scoped s)
    {l : Lane} (hl : l ∈ q.lanes) : 0 < width q.lanes := by
  have le : ∀ (ls : List Lane), l ∈ ls → l.width ≤ width ls := by
    intro ls
    induction ls with
    | nil => simp
    | cons h t ih =>
      intro hmem
      change l.width ≤ h.width + width t
      rcases List.mem_cons.mp hmem with rfl | hm
      · omega
      · have := ih hm
        omega
  exact (h.2 l hl).1.trans_le (le _ hl)

theorem scoped_mono {q : MultiEq} {s t : Build} (h : q.Scoped s) (he : s.Extends t) :
    q.Scoped t :=
  ⟨h.1, fun l hl => ⟨(h.2 l hl).1,
    fun v hv => he.inBounds ((h.2 l hl).2.1 v hv),
    fun v hv => he.inBounds ((h.2 l hl).2.2 v hv)⟩⟩

theorem bounded_agrees {q : MultiEq} {s : Build} {g g' : Lookup}
    (h : q.Scoped s) (he : s.Agrees g g') (hb : q.Bounded g) : q.Bounded g' := by
  intro l hl
  obtain ⟨n, m, hn, hm, en, em⟩ := hb l hl
  exact ⟨n, m, hn, hm, (Build.lc_agrees he (h.2 l hl).2.1).symm.trans en,
    (Build.lc_agrees he (h.2 l hl).2.2).symm.trans em⟩

theorem equal_agrees {q : MultiEq} {s : Build} {g g' : Lookup}
    (h : q.Scoped s) (he : s.Agrees g g') (hb : q.Equal g) : q.Equal g' := by
  intro l hl
  exact (Build.lc_agrees he (h.2 l hl).2.1).symm.trans
    ((hb l hl).trans (Build.lc_agrees he (h.2 l hl).2.2))

/-- Witness-execution and arbitrary-assignment interpretations of a scoped
    program. `good` can be used without the pending equations (e.g. all the
    carry wires are Boolean). `sem` can be used once the pending equations
    are checked; the sound arm also recovers the *incoming* equations. -/
structure Verified (s : Build) (q : MultiEq) (m : Program α)
    (pre : Lookup → Prop) (good sem : α → Lookup → Prop) : Prop where
  «extends» : s.Extends (exec m s q).2
  fits : s.Fits → (exec m s q).2.Fits
  «scoped» : s.system.WellFormed → q.Scoped s →
    (exec m s q).2.system.WellFormed ∧ (exec m s q).1.2.Scoped (exec m s q).2
  sound : ∀ g, g (.primary 0) = 1 → s.system.WellFormed → q.Scoped s →
    (exec m s q).2.RowsHold g → pre g → q.Bounded g →
    (exec m s q).1.2.Bounded g ∧ good (exec m s q).1.1 g ∧
      ((exec m s q).1.2.Equal g → q.Equal g ∧ sem (exec m s q).1.1 g)
  complete : s.system.WellFormed → q.Scoped s → s.Fits → s.RowsHold s.assignment.get →
    pre s.assignment.get → q.Bounded s.assignment.get → q.Equal s.assignment.get →
    let ((a, r), t) := exec m s q
    t.Fits ∧ t.RowsHold t.assignment.get ∧ r.Bounded t.assignment.get ∧
      r.Equal t.assignment.get ∧ good a t.assignment.get ∧ sem a t.assignment.get

namespace Verified

theorem pure {s : Build} {q : MultiEq} {a : α} {pre good sem}
    (h : ∀ g, pre g → good a g ∧ sem a g) : Verified s q (Pure.pure a) pre good sem :=
  ⟨Build.Extends.refl _, id, fun hw hq => ⟨hw, hq⟩,
    fun g _ _ _ _ hg hb => ⟨hb, (h g hg).1, fun he => ⟨he, (h g hg).2⟩⟩,
    fun _ _ hf hr hp hb he => ⟨hf, hr, hb, he, (h _ hp).1, (h _ hp).2⟩⟩

theorem lift {s : Build} {q : MultiEq} {p : Circuit.Program α} {pre mid good sem}
    (h : Circuit.Program.Verified s p pre mid) (post : ∀ a g, mid a g → good a g ∧ sem a g) :
    Verified s q (MultiEq.lift p) pre good sem := by
  refine ⟨h.extends, h.fits, fun hw hq => ⟨h.scoped hw, scoped_mono hq h.extends⟩, ?_, ?_⟩
  · intro g h1 hw _ hr hp hb
    obtain ⟨hg, hm⟩ := post _ _ (h.sound g h1 hr hp)
    exact ⟨hb, hg, fun he => ⟨he, hm⟩⟩
  · intro hw hq hf hr hp hb he
    obtain ⟨hf', hr', hh⟩ := h.complete hw hf hr hp
    obtain ⟨hg, hm⟩ := post _ _ hh
    exact ⟨hf', hr', bounded_agrees hq (h.extends.agrees hf) hb,
      equal_agrees hq (h.extends.agrees hf) he, hg, hm⟩

theorem consequence {s : Build} {q : MultiEq} {p : Program α} {pre good sem pre' good' sem'}
    (h : Verified s q p pre good sem) (hin : ∀ g, pre' g → pre g)
    (hg : ∀ a g, good a g → good' a g)
    (hm : ∀ a g, good a g → sem a g → sem' a g) : Verified s q p pre' good' sem' := by
  refine ⟨h.extends, h.fits, h.scoped, ?_, ?_⟩
  · intro g h1 hw hq hr hp hb
    obtain ⟨hb', hd, he⟩ := h.sound g h1 hw hq hr (hin _ hp) hb
    exact ⟨hb', hg _ _ hd, fun hq' => ⟨(he hq').1, hm _ _ hd (he hq').2⟩⟩
  · intro hw hq hf hr hp hb he
    obtain ⟨hf', hr', hb', he', hd, hm'⟩ := h.complete hw hq hf hr (hin _ hp) hb he
    exact ⟨hf', hr', hb', he', hg _ _ hd, hm _ _ hd hm'⟩

theorem bind {s : Build} {q : MultiEq} {p : Program α} {k : α → Program β}
    {pre good sem good' sem'}
    (h : Verified s q p pre good sem)
    (next : Verified (exec p s q).2 (exec p s q).1.2 (k (exec p s q).1.1)
      (good (exec p s q).1.1) good' (fun y g => sem (exec p s q).1.1 g → sem' y g))
    (frame : ∀ g g', (exec p s q).2.Agrees g g' → sem (exec p s q).1.1 g →
      sem (exec p s q).1.1 g') : Verified s q (p >>= k) pre good' sem' := by
  refine ⟨?_, fun hf => next.fits (h.fits hf), ?_, ?_, ?_⟩
  · exact ⟨h.extends.primary.trans next.extends.primary,
      h.extends.aux.trans next.extends.aux, h.extends.rows.trans next.extends.rows,
      fun hf v hv => (h.extends.agrees hf v hv).trans
        (next.extends.agrees (h.fits hf) v (h.extends.inBounds hv))⟩
  · intro hw hq
    exact next.scoped (h.scoped hw hq).1 (h.scoped hw hq).2
  · intro g h1 hw hq hr hp hb
    obtain ⟨hw', hq'⟩ := h.scoped hw hq
    obtain ⟨hb', hd, he⟩ := h.sound g h1 hw hq (next.extends.rowsHold hr) hp hb
    obtain ⟨hb'', hd', he'⟩ := next.sound g h1 hw' hq' hr hd hb'
    exact ⟨hb'', hd', fun hl => ⟨(he (he' hl).1).1, (he' hl).2 (he (he' hl).1).2⟩⟩
  · intro hw hq hf hr hp hb he
    obtain ⟨hw', hq'⟩ := h.scoped hw hq
    obtain ⟨hf', hr', hb', he', hd, hm⟩ := h.complete hw hq hf hr hp hb he
    obtain ⟨hf'', hr'', hb'', he'', hd', hm'⟩ := next.complete hw' hq' hf' hr' hd hb' he'
    exact ⟨hf'', hr'', hb'', he'', hd', hm' (frame _ _ (next.extends.agrees hf') hm)⟩

end Verified

theorem exec_admit (s : Build) (q : MultiEq) (l : Lane) :
    exec (admit l) s q =
      if 254 ≤ width q.lanes + l.width then (((), ⟨[l]⟩), s.pushRow (packedRow q.lanes))
      else (((), ⟨q.lanes ++ [l]⟩), s) := by
  by_cases h : 254 ≤ width q.lanes + l.width <;> simp only [exec, admit, StateT.run, h, ite_true, ite_false] <;> rfl

theorem admit_extends (s : Build) (q : MultiEq) (l : Lane) : s.Extends (exec (admit l) s q).2 := by
  rw [exec_admit]
  split
  · exact s.extends_pushRow _
  · exact Build.Extends.refl _

@[simp] theorem admit_assignment (s : Build) (q : MultiEq) (l : Lane) :
    (exec (admit l) s q).2.assignment = s.assignment := by
  rw [exec_admit]
  split <;> rfl

theorem admit_fits {s : Build} {q : MultiEq} {l : Lane} (h : s.Fits) : (exec (admit l) s q).2.Fits := by
  rw [exec_admit]
  split <;> exact h

theorem admit_scoped {s : Build} {q : MultiEq} {l : Lane} (hw : s.system.WellFormed)
    (hq : q.Scoped s) (hl : LaneScoped s l) (hc : l.width < 254) :
    (exec (admit l) s q).2.system.WellFormed ∧ (exec (admit l) s q).1.2.Scoped (exec (admit l) s q).2 := by
  rw [exec_admit]
  split
  · refine ⟨(Circuit.Program.emit_verified s _ (packed_scope q hq hw.1)).scoped hw, ?_⟩
    refine ⟨by simpa [width] using hc, ?_⟩
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact hl
  · rename_i h
    refine ⟨hw, ?_, ?_⟩
    · change width (q.lanes ++ [l]) < 254
      rwa [width_append, show width [l] = l.width by simp [width], ← not_le]
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hq.2 a ha
      · obtain rfl := List.mem_singleton.mp ha
        exact hl

theorem admit_sound {s : Build} {q : MultiEq} {l : Lane} {g : Lookup}
    (hOne : g (.primary 0) = 1) (hq : q.Scoped s)
    (hr : (exec (admit l) s q).2.RowsHold g) (hb : q.Bounded g) (hl : l.Bounded g) :
    (exec (admit l) s q).1.2.Bounded g ∧
      ((exec (admit l) s q).1.2.Equal g → q.Equal g ∧ l.Equal g) := by
  by_cases h : 254 ≤ width q.lanes + l.width
  · rw [exec_admit, ite_eq_left h] at hr ⊢
    refine ⟨by simpa [Bounded] using hl, fun he => ⟨?_, he _ (by simp)⟩⟩
    exact (packedRow_iff g hOne q.lanes hq.1 hb).mp ((Build.rowsHold_pushRow _ _ _).mp hr).2
  · rw [exec_admit, ite_eq_right h]
    refine ⟨?_, fun he => ⟨fun a ha => he a (List.mem_append_left _ ha),
      he l (by simp)⟩⟩
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hb a ha
    · obtain rfl := List.mem_singleton.mp ha
      exact hl

theorem admit_complete {s : Build} {q : MultiEq} {l : Lane} {g : Lookup}
    (hOne : g (.primary 0) = 1) (hr : s.RowsHold g) (hb : q.Bounded g) (he : q.Equal g)
    (hl : l.Bounded g) (hle : l.Equal g) :
    (exec (admit l) s q).2.RowsHold g ∧
    (exec (admit l) s q).1.2.Bounded g ∧ (exec (admit l) s q).1.2.Equal g := by
  rw [exec_admit]
  split
  · exact ⟨(Build.rowsHold_pushRow _ _ _).mpr ⟨hr, packedRow_of_equal g hOne q.lanes he⟩,
      by simpa [Bounded] using hl, by simpa [Equal] using hle⟩
  · refine ⟨hr, ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hb a ha
      · obtain rfl := List.mem_singleton.mp ha
        exact hl
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact he a ha
      · obtain rfl := List.mem_singleton.mp ha
        exact hle

private theorem flush_sound {s : Build} {q : MultiEq} {g : Lookup}
    (hq : q.Scoped s) (hOne : g (.primary 0) = 1) (hb : q.Bounded g)
    (hr : ((flush q).run s).2.RowsHold g) : q.Equal g := by
  unfold flush at hr
  split at hr
  · exact (packedRow_iff g hOne q.lanes hq.1 hb).mp ((Build.rowsHold_pushRow _ _ _).mp hr).2
  · intro l hl
    exact (‹¬ 0 < width q.lanes› (exists_pos_of_mem hq hl)).elim

private theorem flush_verified (q : MultiEq) (s : Build) (h : q.Scoped s) (hOne : 0 < s.primaryCount) :
    Circuit.Program.Verified s (flush q) (fun g => q.Equal g ∧ g (.primary 0) = 1) (fun _ _ => True) := by
  unfold flush
  split
  · exact (Circuit.Program.emit_verified s _ (packed_scope q h hOne)).mono
      (fun g he => packedRow_of_equal g he.2 _ he.1) (fun _ _ _ => trivial)
  · exact Circuit.Program.Verified.pure fun _ _ => trivial

/-- Leaving a selected `MultiEq` scope discharges all deferred equations,
    including the trailing group that never triggered an overflow flush. -/
theorem run_verified {s : Build} {m : Program α} {pre good sem}
    (hw : s.system.WellFormed) (h : Verified s empty m pre good sem) :
    Circuit.Program.Verified s (run m) pre (fun a g => good a g ∧ sem a g) := by
  let t := (exec m s empty).2
  let q := (exec m s empty).1.2
  have hs := h.scoped hw (scoped_empty s)
  have f := flush_verified q t hs.2 hs.1.1
  refine ⟨?_, fun hf => f.fits (h.fits hf), fun _ => f.scoped hs.1, ?_, ?_⟩
  · exact ⟨h.extends.primary.trans f.extends.primary, h.extends.aux.trans f.extends.aux,
      h.extends.rows.trans f.extends.rows, fun hf v hv =>
        (h.extends.agrees hf v hv).trans (f.extends.agrees (h.fits hf) v (h.extends.inBounds hv))⟩
  · intro g h1 hr hp
    obtain ⟨hb, hg, he⟩ := h.sound g h1 hw (scoped_empty s)
      (f.extends.rowsHold hr) hp (bounded_empty g)
    exact ⟨hg, (he (flush_sound hs.2 h1 hb hr)).2⟩
  · intro _ hf hr hp
    obtain ⟨hf', hr', _, he, hg, hm⟩ := h.complete hw (scoped_empty s) hf hr hp
      (bounded_empty _) (equal_empty _)
    obtain ⟨hf'', hr'', _⟩ := f.complete hs.1 hf' hr' ⟨he, hf'.one⟩
    have same : ((flush q).run t).2.assignment = t.assignment := by
      unfold flush
      split <;> rfl
    refine ⟨hf'', hr'', ?_⟩
    change good (exec m s empty).1.1 ((flush q).run t).2.assignment.get ∧
      sem (exec m s empty).1.1 ((flush q).run t).2.assignment.get
    rw [same]
    exact ⟨hg, hm⟩

/-- Shape compares both the ordered output and pending queue, but not the
    allocation callbacks used when constructing an assignment. -/
def ShapeEq (p q : Program α) : Prop :=
  ∀ b s t, s.SameShape t → (exec p s b).1 = (exec q t b).1 ∧
    (exec p s b).2.SameShape (exec q t b).2

namespace ShapeEq

theorem pure (a : α) : ShapeEq (Pure.pure a) (Pure.pure a) :=
  fun _ _ _ h => ⟨rfl, h⟩

theorem bind {p q : Program α} {k l : α → Program β}
    (h : ShapeEq p q) (hk : ∀ a, ShapeEq (k a) (l a)) : ShapeEq (p >>= k) (q >>= l) := by
  intro b s t hs
  obtain ⟨hp, ht⟩ := h b s t hs
  simp only [exec_bind, ← hp]
  exact hk _ _ _ _ ht

theorem lift {p q : Circuit.Program α} (h : Circuit.Program.ShapeEq p q) :
    ShapeEq (MultiEq.lift p) (MultiEq.lift q) := by
  intro b s t hs
  obtain ⟨hp, ht⟩ := h s t hs
  exact ⟨congrArg (·, b) hp, ht⟩

theorem admit (l : Lane) : ShapeEq (MultiEq.admit l) (MultiEq.admit l) := by
  intro b s t hs
  simp only [exec_admit]
  split
  · have h := Circuit.Program.ShapeEq.emit (packedRow b.lanes) s t hs
    exact ⟨rfl, h.2⟩
  · exact ⟨rfl, hs⟩

theorem run {p q : Program α} (h : ShapeEq p q) : Circuit.Program.ShapeEq (MultiEq.run p) (MultiEq.run q) := by
  intro s t hs
  obtain ⟨hp, ht⟩ := h empty s t hs
  unfold MultiEq.run
  simp only [Circuit.Program.run_bind, Circuit.Program.run_pure]
  rw [← hp]
  refine ⟨rfl, ?_⟩
  unfold flush
  split
  · exact (Circuit.Program.ShapeEq.emit _ _ _ ht).2
  · exact ht

end ShapeEq

@[simp] theorem admit_primaryCount (s : Build) (q : MultiEq) (l : Lane) :
    (exec (admit l) s q).2.primaryCount = s.primaryCount := by
  rw [exec_admit]
  split <;> rfl

theorem run_primaryCount {m : Program α}
    (h : ∀ s q, (exec m s q).2.primaryCount = s.primaryCount) (s : Build) :
    ((run m).run s).2.primaryCount = s.primaryCount := by
  unfold run
  simp only [Circuit.Program.run_bind, Circuit.Program.run_pure]
  change ((flush (exec m s empty).1.2).run (exec m s empty).2).2.primaryCount = _
  unfold flush
  split <;> exact h s empty

end MultiEq
end Zcash.Pools.Sprout.Circuit
