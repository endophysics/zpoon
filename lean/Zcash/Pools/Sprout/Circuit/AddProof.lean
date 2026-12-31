module

public import Zcash.Pools.Sprout.Circuit.Add

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.UInt32

open Sapling (Fr)
open Sapling.Circuit.R1CS
open Sapling.Circuit.Blake (eval_append)

private theorem const_read {x : UInt32} {g g' : Lookup}
    (h : x.bits.all literalBit = true) : x.read g = x.read g' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [read_get _ _ ⟨i, hi⟩, read_get _ _ ⟨i, hi⟩]
  have he := (Vector.all_eq_true_iff_forall_mem.mp h) x.bits[i] (Vector.getElem_mem hi)
  cases hb : x.bits[i] <;> simp_all [literalBit, Bit.read]

private theorem const_sum {xs : List UInt32} {g g' : Lookup}
    (h : allConstants xs = true) : sumNat xs g = sumNat xs g' := by
  unfold sumNat
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [const_read (List.all_eq_true.mp h x hx)]

private theorem sum_agrees {s : Build} {p q : Lookup} (h : s.Agrees p q) (xs : List UInt32)
    (hx : ∀ x ∈ xs, x.InBounds s) : sumNat xs p = sumNat xs q := by
  unfold sumNat
  congr 1
  apply List.map_congr_left
  intro x hm
  rw [read_agrees h (hx x hm)]

private theorem vectorLC_scope {s : Build} (hOne : s.InBounds (.primary 0)) (v : Vector Bit n)
    (bounds : ∀ i : Fin n, v[i].InBounds s) : (Bit.vectorLC v).InBounds s.primaryCount s.auxCount := by
  let l := List.ofFn fun i : Fin n => v[i].lc
  have scope : ∀ x ∈ l, x.InBounds s.primaryCount s.auxCount := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact Bit.lc_inBounds _ s hOne (bounds i)
  have within (ls : List LC) (sc : ∀ x ∈ ls, x.InBounds s.primaryCount s.auxCount) :
      (Sapling.Circuit.Blake.weighted ls).InBounds s.primaryCount s.auxCount := by
    induction ls with
    | nil => simp [Sapling.Circuit.Blake.weighted, LC.InBounds]
    | cons x xs ih =>
      intro term ht
      rcases List.mem_append.mp ht with ht | ht
      · exact sc x (by simp) term ht
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact ih (fun y hy => sc y (List.mem_cons_of_mem _ hy)) u hu
  exact within l scope

private theorem sumLane_scope {s : Build} (hOne : s.InBounds (.primary 0))
    {xs : List UInt32} {out : Vector Bit n} (hn : 0 < n)
    (hin : ∀ x ∈ xs, x.InBounds s) (hout : ∀ i : Fin n, out[i].InBounds s) :
    MultiEq.LaneScoped s (sumLane xs out) := by
  refine ⟨hn, ?_, vectorLC_scope hOne _ hout⟩
  intro t ht
  obtain ⟨x, hx, ht'⟩ := List.mem_flatMap.mp ht
  exact vectorLC_scope hOne _ (hin x hx) t ht'

private theorem sumLC_eval (xs : List UInt32) (g : Lookup) (hOne : g (.primary 0) = 1)
    (hx : ∀ x ∈ xs, x.Valid g) :
    LC.eval g (xs.flatMap fun x => Bit.vectorLC x.bits) = (sumNat xs g : Fr) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, eval_append, Bit.vectorLC_eval _ hOne _ (hx x (by simp)),
      ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))]
    simp [sumNat, read]

private theorem lane_bounded (xs : List UInt32) (g : Lookup) (hOne : g (.primary 0) = 1)
    (out : Vector Bit n) (hSum : sumNat xs g < 2 ^ n)
    (hin : ∀ x ∈ xs, x.Valid g) (hout : ∀ i : Fin n, out[i].Valid g) :
    (sumLane xs out).Bounded g :=
  ⟨sumNat xs g, (Bit.vectorRead g out).toNat, hSum,
    (Bit.vectorRead g out).isLt, sumLC_eval xs g hOne hin, Bit.vectorLC_eval g hOne out hout⟩

theorem sumLane_equal_iff (xs : List UInt32) (g : Lookup) (hOne : g (.primary 0) = 1)
    (out : Vector Bit n) (hSum : sumNat xs g < 2 ^ n) (hWidth : n ≤ 36)
    (hin : ∀ x ∈ xs, x.Valid g) (hout : ∀ i : Fin n, out[i].Valid g) :
    (sumLane xs out).Equal g ↔ (Bit.vectorRead g out).toNat = sumNat xs g := by
  change LC.eval g (xs.flatMap fun x => Bit.vectorLC x.bits) = (Bit.vectorLC out).eval g ↔ _
  rw [sumLC_eval xs g hOne hin, Bit.vectorLC_eval g hOne out hout]
  constructor
  · intro he
    have hc : 2 ^ n < Sapling.Statement.jubjubQ :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) hWidth).trans_lt (by decide)
    have hl := hSum.trans hc
    have hr := (Bit.vectorRead g out).isLt.trans hc
    simpa only [ZMod.val_natCast_of_lt hl, ZMod.val_natCast_of_lt hr] using congrArg ZMod.val he.symm
  · rintro h
    rw [h]

private theorem low_eq (xs : List UInt32) (g : Lookup) {out : Vector Bit n} (h : 32 ≤ n)
    (he : (Bit.vectorRead g out).toNat = sumNat xs g) :
    (lowWord out h).read g = (xs.map (read g)).sum := by
  rw [← sum_read]
  have hw : (lowWord out h).read g = (Bit.vectorRead g out).setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [read_get _ _ ⟨i, hi⟩, BitVec.getLsbD_setWidth, Bit.vectorRead_get _ _ ⟨i, hi.trans_le h⟩]
    simp [lowWord, hi]
  rw [hw]
  exact BitVec.eq_of_toNat_eq (by simp [he])

private theorem carry_proof (s : Build) (xs : List UInt32) (n : Nat) :
    (∀ i : Fin n, ((carries xs n).run s).1[i].InBounds ((carries xs n).run s).2) ∧
    Program.Verified s (carries xs n) (fun _ => True) (fun v g => ∀ i : Fin n, v[i].Valid g) :=
  Bit.ofFnM_verified _ (fun _ => True) (fun _ => True) (fun _ b g => b.Valid g)
    (fun _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ hb hg hp => (Bit.valid_agrees hg hb).mp hp)
    (fun _ t _ => ⟨Bit.alloc_inBounds t _, Bit.alloc_verified t _⟩) s trivial

private theorem carry_read (s : Build) (xs : List UInt32) (n : Nat)
    (hs : s.Fits) (hx : ∀ x ∈ xs, x.InBounds s) :
    let (out, t) := (carries xs n).run s
    ∀ i : Fin n, out[i].read t.assignment.get = (sumNat xs t.assignment.get).testBit i.val := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    have he : carries xs (n + 1) = (do
      let v ← carries xs n
      let b ← Bit.alloc fun get => (sumNat xs get).testBit n
      pure (v.push b)) := by unfold carries; rw [Vector.ofFnM_succ]; rfl
    rw [he]
    let t := ((carries xs n).run s).2
    let cb (g : Lookup) := (sumNat xs g).testBit n
    let u := ((Bit.alloc cb).run t).2
    have ht := (carry_proof s xs n).2
    have hal := Bit.alloc_verified t cb
    have agr := hal.extends.agrees (ht.fits hs)
    have sumEq := sum_agrees agr xs (fun x hx' => inBounds_mono (hx x hx') ht.extends)
    intro i
    change (((carries xs n).run s).1.push ((Bit.alloc cb).run t).1)[i].read u.assignment.get =
      (sumNat xs u.assignment.get).testBit i.val
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [← sumEq]
      simpa [cb, u] using Bit.alloc_read t cb (ht.fits hs)
    · rw [← sumEq]
      simp only [Fin.getElem_fin, Fin.val_castSucc, Vector.getElem_push_lt j.isLt]
      have h' := ih j
      change ((carries xs n).run s).1[j.val].read t.assignment.get =
        (sumNat xs t.assignment.get).testBit j.val at h'
      exact (Bit.read_agrees agr ((carry_proof s xs n).1 j)).symm.trans h'

theorem carry_read_nat (s : Build) (xs : List UInt32) (n : Nat)
    (hSum : ∀ g, sumNat xs g < 2 ^ n) (hs : s.Fits) (hx : ∀ x ∈ xs, x.InBounds s) :
    let r := (carries xs n).run s
    (Bit.vectorRead r.2.assignment.get r.1).toNat = sumNat xs r.2.assignment.get := by
  let r := (carries xs n).run s
  have h : Bit.vectorRead r.2.assignment.get r.1 =
      BitVec.ofNat n (sumNat xs r.2.assignment.get) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [Bit.vectorRead_get _ _ ⟨i, hi⟩, BitVec.getLsbD_ofNat]
    have h' := carry_read s xs n hs hx ⟨i, hi⟩
    change r.1[(⟨i, hi⟩ : Fin n)].read r.2.assignment.get = (sumNat xs r.2.assignment.get).testBit i at h'
    simpa only [hi, decide_true, Bool.true_and] using h'
  change (Bit.vectorRead r.2.assignment.get r.1).toNat = sumNat xs r.2.assignment.get
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hSum _)]

/-- A scoped add uses the same allocation and row stream for the arbitrary
    assignment and construction directions. The read of the entire allocated
    vector (including high carries) is fixed by the deferred equality. -/
private theorem addBits_spec (s : Build) (q : MultiEq) (xs : List UInt32)
    (n : Nat) (hn : 32 ≤ n) (hWidth : n ≤ 36) (hSum : ∀ g, sumNat xs g < 2 ^ n)
    (hx : ∀ x ∈ xs, x.InBounds s) :
    (MultiEq.exec (addBits xs n hn) s q).1.1.InBounds (MultiEq.exec (addBits xs n hn) s q).2 ∧
    MultiEq.Verified s q (addBits xs n hn)
      (fun g => ∀ x ∈ xs, x.Valid g) (fun w g => w.Valid g)
      (fun w g => w.read g = (xs.map (read g)).sum) := by
  let cv := (carries xs n).run s
  let l := sumLane xs cv.1
  let av := MultiEq.exec (MultiEq.admit l) cv.2 q
  let w := lowWord cv.1 hn
  obtain ⟨cb, cp⟩ := carry_proof s xs n
  have he := MultiEq.admit_extends cv.2 q l
  have hw : ∀ g, (∀ i : Fin n, cv.1[i].Valid g) → w.Valid g := by
    intro g h i
    simpa only [w, lowWord, Fin.getElem_fin, Vector.getElem_ofFn] using h ⟨i.val, i.isLt.trans_le hn⟩
  have phase : ∀ hwf : s.system.WellFormed, MultiEq.LaneScoped cv.2 l := fun hwf =>
    sumLane_scope (show cv.2.InBounds (.primary 0) from (cp.scoped hwf).1)
      (by omega) (fun x hm => inBounds_mono (hx x hm) cp.extends) cb
  refine ⟨?_, ?_⟩
  · change w.InBounds av.2
    intro i
    simpa only [w, lowWord, Fin.getElem_fin, Vector.getElem_ofFn] using
      Bit.InBounds.mono (cb ⟨i.val, i.isLt.trans_le hn⟩) he
  · refine ⟨cp.extends.trans he cp.fits, (fun hf => MultiEq.admit_fits (cp.fits hf)), ?_, ?_, ?_⟩
    · intro hwf hq
      exact MultiEq.admit_scoped (cp.scoped hwf) (MultiEq.scoped_mono hq cp.extends) (phase hwf)
        (hWidth.trans_lt (by decide : 36 < 254))
    · intro g hOne _ hq hr hip hqb
      change av.2.RowsHold g at hr
      have hbits := cp.sound g hOne (he.rowsHold hr) trivial
      have hl := lane_bounded xs g hOne cv.1 (hSum g) hip hbits
      obtain ⟨hb, forward⟩ := MultiEq.admit_sound hOne (MultiEq.scoped_mono hq cp.extends) hr hqb hl
      refine ⟨hb, hw g hbits, fun hf => ⟨(forward hf).1, ?_⟩⟩
      exact low_eq xs g hn ((sumLane_equal_iff xs g hOne cv.1 (hSum g) hWidth hip hbits).mp (forward hf).2)
    · intro hwf hq hf hr hip hqb hqe
      obtain ⟨hf', hr', hbits⟩ := cp.complete hwf hf hr trivial
      let g := cv.2.assignment.get
      have ha := cp.extends.agrees hf
      have hip' : ∀ x ∈ xs, x.Valid g := fun x hm => valid_agrees ha (hx x hm) (hip x hm)
      have hOne := hf'.one
      have hread := carry_read_nat s xs n hSum hf hx
      have hl := lane_bounded xs g hOne cv.1 (hSum g) hip' hbits
      have hle := (sumLane_equal_iff xs g hOne cv.1 (hSum g) hWidth hip' hbits).mpr hread
      obtain ⟨hrr, hbb, hee⟩ := MultiEq.admit_complete hOne hr'
        (MultiEq.bounded_agrees hq ha hqb) (MultiEq.equal_agrees hq ha hqe) hl hle
      change av.2.Fits ∧ av.2.RowsHold av.2.assignment.get ∧ av.1.2.Bounded av.2.assignment.get ∧
        av.1.2.Equal av.2.assignment.get ∧ w.Valid av.2.assignment.get ∧
        w.read av.2.assignment.get = (xs.map (read av.2.assignment.get)).sum
      rw [show av.2.assignment = cv.2.assignment from MultiEq.admit_assignment _ _ _]
      exact ⟨MultiEq.admit_fits hf', hrr, hbb, hee, hw g hbits, low_eq xs g hn hread⟩

private theorem addConstant_verified (s : Build) (q : MultiEq) (xs : List UInt32)
    (h : allConstants xs = true) :
    MultiEq.Verified s q (pure (constant (BitVec.ofNat 32 (sumNat xs fun _ => 0))))
      (fun g => ∀ x ∈ xs, x.Valid g) (fun w g => w.Valid g)
      (fun w g => w.read g = (xs.map (read g)).sum) := by
  apply MultiEq.Verified.pure
  intro g _
  refine ⟨valid_constant g _, ?_⟩
  rw [read_constant, const_sum (g := fun _ => 0) (g' := g) h, sum_read]

-- Keep scope goals abstract during conversion: the packed scope result only
-- needs structural equality, not reduction of the 32 individual bit checks.
attribute [local irreducible] InBounds

private theorem addmany_spec (s : Build) (q : MultiEq) (xs : List UInt32)
    (hmin : 2 ≤ xs.length) (hmax : xs.length ≤ 10) (hx : ∀ x ∈ xs, x.InBounds s) :
    (MultiEq.exec (addmany xs hmin hmax) s q).1.1.InBounds (MultiEq.exec (addmany xs hmin hmax) s q).2 ∧
    MultiEq.Verified s q (addmany xs hmin hmax)
      (fun g => ∀ x ∈ xs, x.Valid g) (fun w g => w.Valid g)
      (fun w g => w.read g = (xs.map (read g)).sum) := by
  by_cases h : allConstants xs = true
  · let v := BitVec.ofNat 32 (sumNat xs fun _ => 0)
    have hc : addmany xs hmin hmax = pure (constant v) := by
      simp only [addmany, ite_eq_left h, v]
    rw [hc]
    constructor
    · change (constant v).InBounds s
      exact inBounds_constant s v
    · exact addConstant_verified s q xs h
  · have hc : addmany xs hmin hmax = addBits xs (addWidth xs.length) (addWidth_ge hmin hmax) := by
      simp only [addmany, ite_eq_right h]
    rw [hc]
    exact addBits_spec s q xs _ _ (addWidth_le hmin hmax) (fun g => sumNat_lt xs g hmin hmax) hx

theorem addmany_inBounds (s : Build) (q : MultiEq) (xs : List UInt32)
    (hmin : 2 ≤ xs.length) (hmax : xs.length ≤ 10) (hx : ∀ x ∈ xs, x.InBounds s) :
    (MultiEq.exec (addmany xs hmin hmax) s q).1.1.InBounds (MultiEq.exec (addmany xs hmin hmax) s q).2 :=
  (addmany_spec s q xs hmin hmax hx).1

theorem addmany_verified (s : Build) (q : MultiEq) (xs : List UInt32)
    (hmin : 2 ≤ xs.length) (hmax : xs.length ≤ 10) (hx : ∀ x ∈ xs, x.InBounds s) :
    MultiEq.Verified s q (addmany xs hmin hmax) (fun g => ∀ x ∈ xs, x.Valid g)
      (fun w g => w.Valid g) (fun w g => w.read g = (xs.map (read g)).sum) :=
  (addmany_spec s q xs hmin hmax hx).2

end Zcash.Pools.Sprout.Circuit.UInt32
