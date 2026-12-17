module

public import Zcash.Transaction.V7.Envelope.Maps

@[expose] public section

namespace Zcash.Transaction.V7.Envelope

theorem checkOrdered_iff (xs : List Key) : checkOrdered xs = true ↔ Ordered xs := by
  induction xs with
  | nil => simp [checkOrdered, Ordered]
  | cons x xs ih =>
    cases xs with
    | nil => simp [checkOrdered, Ordered]
    | cons y ys =>
      simp only [checkOrdered, Bool.and_eq_true, decide_eq_true_eq, Ordered, List.pairwise_cons] at *
      constructor
      · rintro ⟨xy, tail⟩
        have ht := ih.mp tail
        refine ⟨?_, ht⟩
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact xy
        · have := ht.1 z hz
          omega
      · rintro ⟨head, tail⟩
        exact ⟨head y (by simp), ih.mpr tail⟩

theorem checkAgree_iff (xs ys : List Key) (hx : Ordered xs) (hy : Ordered ys) :
    checkAgree xs ys = true ↔ Agree xs ys := by
  cases xs with
  | nil => simp [checkAgree, Agree]
  | cons x xs =>
   cases ys with
   | nil => simp [checkAgree, Agree]
   | cons y ys =>
    have hx' : Ordered xs := (List.pairwise_cons.mp hx).2
    have hy' : Ordered ys := (List.pairwise_cons.mp hy).2
    have hxhead := (List.pairwise_cons.mp hx).1
    have hyhead := (List.pairwise_cons.mp hy).1
    by_cases hxy : x.typeId < y.typeId
    · rw [checkAgree, ite_eq_left hxy, checkAgree_iff xs (y :: ys) hx' hy]
      constructor
      · intro h a ha b hb eq
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · simp only [List.mem_cons] at hb
          rcases hb with rfl | hb
          · omega
          · have := hyhead b hb; omega
        · exact h a ha b hb eq
      · intro h a ha b hb eq
        exact h a (by simp [ha]) b hb eq
    · by_cases hyx : y.typeId < x.typeId
      · rw [checkAgree, ite_eq_right hxy, ite_eq_left hyx, checkAgree_iff (x :: xs) ys hx hy']
        constructor
        · intro h a ha b hb eq
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb
          · simp only [List.mem_cons] at ha
            rcases ha with rfl | ha
            · omega
            · have := hxhead a ha; omega
          · exact h a ha b hb eq
        · intro h a ha b hb eq
          exact h a ha b (by simp [hb]) eq
      · have heq : x.typeId = y.typeId := by omega
        rw [checkAgree, ite_eq_right hxy, ite_eq_right hyx, Bool.and_eq_true,
          beq_iff_eq, checkAgree_iff xs ys hx' hy']
        constructor
        · rintro ⟨hv, h⟩ a ha b hb eq
          simp only [List.mem_cons] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact hv
          · have := hyhead b hb; omega
          · have := hxhead a ha; omega
          · exact h a ha b hb eq
        · intro h
          exact ⟨h x (by simp) y (by simp) heq, fun a ha b hb eq =>
            h a (by simp [ha]) b (by simp [hb]) eq⟩
termination_by xs.length + ys.length

theorem checkCovered_iff (xs ys : List Key) (hx : Ordered xs) (hy : Ordered ys) :
    checkCovered xs ys = true ↔ ∀ x ∈ xs, x ∈ ys := by
  cases xs with
  | nil => simp [checkCovered]
  | cons x xs =>
   cases ys with
   | nil =>
    simp only [checkCovered, Bool.false_eq_true, false_iff]
    intro h
    exact List.not_mem_nil (h x (by simp))
   | cons y ys =>
    have hx' : Ordered xs := (List.pairwise_cons.mp hx).2
    have hy' : Ordered ys := (List.pairwise_cons.mp hy).2
    have hxhead := (List.pairwise_cons.mp hx).1
    have hyhead := (List.pairwise_cons.mp hy).1
    by_cases hxy : x.typeId < y.typeId
    · rw [checkCovered, ite_eq_left hxy]
      simp only [Bool.false_eq_true, false_iff]
      intro all
      have h := all x (by simp)
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · omega
      · have := hyhead x h; omega
    · by_cases hyx : y.typeId < x.typeId
      · rw [checkCovered, ite_eq_right hxy, ite_eq_left hyx, checkCovered_iff (x :: xs) ys hx hy']
        constructor
        · intro h a ha; exact List.mem_cons_of_mem _ (h a ha)
        · intro h a ha
          have hm := h a ha
          simp only [List.mem_cons] at hm
          rcases hm with he | hm
          · subst a
            simp only [List.mem_cons] at ha
            rcases ha with he | ha
            · subst x; omega
            · have := hxhead y ha; omega
          · exact hm
      · have heq : x.typeId = y.typeId := by omega
        rw [checkCovered, ite_eq_right hxy, ite_eq_right hyx, Bool.and_eq_true,
          beq_iff_eq, checkCovered_iff xs ys hx' hy']
        constructor
        · rintro ⟨hv, h⟩ a ha
          simp only [List.mem_cons] at ha
          rcases ha with rfl | ha
          · have : a = y := by cases a; cases y; simp_all
            simp [this]
          · exact List.mem_cons_of_mem _ (h a ha)
        · intro h
          have hm := h x (by simp)
          simp only [List.mem_cons] at hm
          have hxykey : x = y := by
            rcases hm with h | h
            · exact h
            · have := hyhead x h; omega
          refine ⟨congrArg Key.variant hxykey, ?_⟩
          intro a ha
          have hm := h a (by simp [ha])
          simp only [List.mem_cons] at hm
          rcases hm with h | h
          · have := hxhead a ha
            subst a
            omega
          · exact h

termination_by xs.length + ys.length

theorem checkMaps_iff (ds es auth : List Key) :
    checkMaps ds es auth = true ↔ Canonical ds es auth := by
  simp only [checkMaps, Bool.and_eq_true, checkOrdered_iff]
  constructor
  · rintro ⟨⟨⟨⟨hd, he⟩, ha⟩, hv⟩, hc⟩
    exact ⟨hd, he, ha, (checkAgree_iff ds es hd he).mp hv,
      (checkCovered_iff auth es ha he).mp hc⟩
  · intro h
    exact ⟨⟨⟨⟨h.deltas, h.effects⟩, h.auths⟩,
      (checkAgree_iff ds es h.deltas h.effects).mpr h.variants⟩,
      (checkCovered_iff auth es h.auths h.effects).mpr h.covered⟩

/-- In a strictly ordered map, a type identifies at most one whole key. -/
theorem Ordered.key_unique {xs : List Key} (ord : Ordered xs)
    {a b : Key} (ha : a ∈ xs) (hb : b ∈ xs)
    (same : a.typeId = b.typeId) : a = b := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    have hp := List.pairwise_cons.mp ord
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · have := hp.1 b hb; omega
    · have := hp.1 a ha; omega
    · exact ih hp.2 ha hb

/-- Every occurrence of a type in the union has the same variant. -/
theorem Canonical.union_variants {ds es auth : List Key}
    (h : Canonical ds es auth) {a b : Key}
    (ha : a ∈ ds ++ es ++ auth) (hb : b ∈ ds ++ es ++ auth)
    (same : a.typeId = b.typeId) : a.variant = b.variant := by
  simp only [List.mem_append] at ha hb
  have uniqueD : ∀ x ∈ ds, ∀ y ∈ ds, x.typeId = y.typeId → x.variant = y.variant :=
    fun _ hx _ hy eq => congrArg Key.variant (h.deltas.key_unique hx hy eq)
  have uniqueE : ∀ x ∈ es, ∀ y ∈ es, x.typeId = y.typeId → x.variant = y.variant :=
    fun _ hx _ hy eq => congrArg Key.variant (h.effects.key_unique hx hy eq)
  rcases ha with (ha | ha) | ha <;> rcases hb with (hb | hb) | hb
  · exact uniqueD a ha b hb same
  · exact h.variants a ha b hb same
  · exact h.variants a ha b (h.covered b hb) same
  · exact (h.variants b hb a ha same.symm).symm
  · exact uniqueE a ha b hb same
  · exact uniqueE a ha b (h.covered b hb) same
  · exact (h.variants b hb a (h.covered a ha) same.symm).symm
  · exact uniqueE a (h.covered a ha) b hb same
  · exact uniqueE a (h.covered a ha) b (h.covered b hb) same

end Zcash.Transaction.V7.Envelope
