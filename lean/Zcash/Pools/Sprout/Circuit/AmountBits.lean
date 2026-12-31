module

public import Zcash.Pools.Sprout.Circuit.Layout

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

abbrev BitsValid (get : Lookup) (bits : Vector Bit n) : Prop :=
  ∀ i : Fin n, bits[i].Valid get

abbrev BitsBounds (s : Build) (bits : Vector Bit n) : Prop :=
  ∀ i : Fin n, bits[i].InBounds s

theorem BitsBounds.mono {s t : Build} {bits : Vector Bit n} (h : BitsBounds s bits)
    (h' : s.Extends t) : BitsBounds t bits :=
  fun i => (h i).mono h'

theorem BitsValid.agrees {s : Build} {get other : Lookup} {bits : Vector Bit n}
    (h : BitsValid get bits) (agree : s.Agrees get other) (bounds : BitsBounds s bits) :
    BitsValid other bits :=
  fun i => (Bit.valid_agrees agree (bounds i)).mp (h i)

private theorem atPush {xs : Vector α n} {a : α} {i : Fin (n + 1)}
    (h : i.val < n) : (xs.push a)[i] = xs[i.val]'h := by
  simp [h]

private theorem atLast {xs : Vector α n} {a : α} : (xs.push a)[Fin.last n] = a := by
  simp

private theorem allPush {P : α → Prop} {xs : Vector α n} {a : α}
    (h : ∀ i : Fin n, P xs[i]) (ha : P a) : ∀ i : Fin (n + 1), P (xs.push a)[i] := by
  intro i
  by_cases hi : i.val < n
  · rw [atPush hi]
    exact h ⟨i.val, hi⟩
  · have e : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
    simpa [e, atLast] using ha

private structure AllocSpec (s : Build) (f : Fin n → Lookup → Bool) : Prop where
  verified : Program.Verified s (Vector.ofFnM fun i => Bit.alloc (f i))
    (fun _ => True) (fun bits get => BitsValid get bits)
  bounds : let (bits, t) := (Vector.ofFnM fun i => Bit.alloc (f i)).run s
    BitsBounds t bits
  read : ∀ i : Fin n, s.Fits →
    (∀ a x y, s.Agrees x y → f a x = f a y) →
    let (bits, t) := (Vector.ofFnM fun a => Bit.alloc (f a)).run s
    bits[i].read t.assignment.get = f i s.assignment.get

private theorem allocSpec (s : Build) (f : Fin n → Lookup → Bool) : AllocSpec s f := by
  induction n generalizing s with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · rw [Vector.ofFnM_zero]
      exact Program.Verified.pure (fun _ _ i => i.elim0)
    · rw [Vector.ofFnM_zero]
      exact fun i => i.elim0
    · exact fun i => i.elim0
  | succ n ih =>
    let init := Vector.ofFnM fun i : Fin n => Bit.alloc (f i.castSucc)
    let a := (init.run s).1
    let t := (init.run s).2
    let last := Bit.alloc (f (Fin.last n))
    let b := (last.run t).1
    let u := (last.run t).2
    have run : (Vector.ofFnM fun i => Bit.alloc (f i)).run s = (a.push b, u) := by
      simp only [Vector.ofFnM_succ, Program.run_bind, Program.run_pure]
      rfl
    have old := ih s (fun i => f i.castSucc)
    have new := Bit.alloc_verified t (f (Fin.last n))
    have hb : b.InBounds u := Bit.alloc_inBounds t (f (Fin.last n))
    have ha (i : Fin n) : a[i].InBounds t := old.bounds i
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [run]
        exact old.verified.extends.trans new.extends old.verified.fits
      · rw [run]
        exact new.fits ∘ old.verified.fits
      · rw [run]
        exact new.scoped ∘ old.verified.scoped
      · intro get h1 hr _
        rw [run] at hr ⊢
        exact allPush (old.verified.sound get h1 (new.extends.rowsHold hr) trivial)
          (new.sound get h1 hr trivial)
      · intro hw hs hr _
        rw [run]
        obtain ⟨ht, htrows, htvalid⟩ := old.verified.complete hw hs hr trivial
        obtain ⟨hu, hurows, huvalid⟩ := new.complete (old.verified.scoped hw) ht htrows trivial
        exact ⟨hu, hurows, allPush (BitsValid.agrees htvalid (new.extends.agrees ht) ha) huvalid⟩
    · rw [run]
      exact allPush (fun i => (ha i).mono new.extends) hb
    · intro i hs hf
      rw [run]
      change (a.push b)[i].read u.assignment.get = f i s.assignment.get
      have ht := old.verified.fits hs
      by_cases hi : i.val < n
      · let j : Fin n := ⟨i.val, hi⟩
        rw [atPush hi]
        have hread := old.read j hs (fun j => hf j.castSucc)
        change a[j].read t.assignment.get = f j.castSucc s.assignment.get at hread
        have ej : j.castSucc = i := Fin.ext rfl
        rw [ej] at hread
        exact (Bit.read_agrees (new.extends.agrees ht) (ha j)).symm.trans hread
      · have e : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
        rw [e, atLast]
        exact (Bit.alloc_read t (f (Fin.last n)) ht).trans
          (hf _ _ _ (old.verified.extends.agrees hs)).symm

theorem allocBitsWith_verified (s : Build) (bits : Vector (Lookup → Bool) n) :
    Program.Verified s (allocBitsWith bits) (fun _ => True) (fun out get => BitsValid get out) :=
  (allocSpec s bits.get).verified

theorem allocBitsWith_bounds (s : Build) (bits : Vector (Lookup → Bool) n) :
    let (out, t) := (allocBitsWith bits).run s
    BitsBounds t out := (allocSpec s bits.get).bounds

theorem allocBitsWith_read (s : Build) (bits : Vector (Lookup → Bool) n) (i : Fin n)
    (hs : s.Fits) (stable : ∀ j x y, s.Agrees x y → bits.get j x = bits.get j y) :
    let (out, t) := (allocBitsWith bits).run s
    out[i].read t.assignment.get = bits.get i s.assignment.get := (allocSpec s bits.get).read i hs stable

theorem allocBits_verified (s : Build) (bits : Vector Bool n) :
    Program.Verified s (allocBits bits) (fun _ => True) (fun out get => BitsValid get out) :=
  allocBitsWith_verified s _

theorem allocBits_bounds (s : Build) (bits : Vector Bool n) :
    let (out, t) := (allocBits bits).run s
    BitsBounds t out := allocBitsWith_bounds s _

theorem allocBits_read (s : Build) (bits : Vector Bool n) (i : Fin n) (hs : s.Fits) :
    let (out, t) := (allocBits bits).run s
    out[i].read t.assignment.get = bits[i] := by
  have e (j : Fin n) (get : Lookup) : (bits.map fun b (_ : Lookup) => b).get j get = bits[j] := by
    change ((bits.map fun b (_ : Lookup) => b)[j.val]'j.isLt) get = bits[j]
    simp
  unfold allocBits
  simpa only [e] using
    allocBitsWith_read s (bits.map fun b _ => b) i hs (fun j x y _ => (e j x).trans (e j y).symm)

private theorem allocPrimaryCount (s : Build) (f : Fin n → Lookup → Bool) :
    ((Vector.ofFnM fun i => Bit.alloc (f i)).run s).2.primaryCount = s.primaryCount := by
  induction n generalizing s with
  | zero => simp only [Vector.ofFnM_zero, Program.run_pure]
  | succ n ih =>
    simp only [Vector.ofFnM_succ, Program.run_bind, Program.run_pure]
    exact ih s (fun i => f i.castSucc)

theorem allocBitsWith_primaryCount (s : Build) (bits : Vector (Lookup → Bool) n) :
    ((allocBitsWith bits).run s).2.primaryCount = s.primaryCount :=
  allocPrimaryCount s bits.get

theorem allocBits_primaryCount (s : Build) (bits : Vector Bool n) :
    ((allocBits bits).run s).2.primaryCount = s.primaryCount := allocBitsWith_primaryCount s _

private theorem allocShape (f g : Fin n → Lookup → Bool) :
    Program.ShapeEq (Vector.ofFnM fun i => Bit.alloc (f i))
      (Vector.ofFnM fun i => Bit.alloc (g i)) := by
  induction n with
  | zero =>
    intro s t h
    rw [Vector.ofFnM_zero, Vector.ofFnM_zero]
    exact ⟨rfl, h⟩
  | succ n ih =>
    intro s t h
    simp only [Vector.ofFnM_succ, Program.run_bind, Program.run_pure]
    obtain ⟨out, ext⟩ := ih (fun i => f i.castSucc) (fun i => g i.castSucc) s t h
    obtain ⟨b, ext'⟩ := Bit.alloc_shape (f (Fin.last n)) (g (Fin.last n)) _ _ ext
    exact ⟨congrArg₂ Vector.push out b, ext'⟩

theorem allocBitsWith_sameShape (x y : Vector (Lookup → Bool) n) :
    Program.ShapeEq (allocBitsWith x) (allocBitsWith y) := allocShape x.get y.get

theorem allocBits_sameShape (x y : Vector Bool n) :
    Program.ShapeEq (allocBits x) (allocBits y) := allocBitsWith_sameShape _ _

end Zcash.Pools.Sprout.Circuit
