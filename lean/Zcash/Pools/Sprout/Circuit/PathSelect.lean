module

public import Zcash.Pools.Sprout.Circuit.Wire

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.PathImplementation

open Zcash.Pools.Sapling.Circuit.R1CS
open Zcash.Pools.Sapling.Circuit.GadgetRows (eval_append)

set_option maxRecDepth 4096

abbrev BitsValid (get : Lookup) (bits : Vector Bit n) := ∀ i : Fin n, bits[i].Valid get
abbrev BitsBounds (s : Build) (bits : Vector Bit n) := ∀ i : Fin n, bits[i].InBounds s

def lcSub (lhs rhs : LC) : LC :=
  lhs ++ rhs.map (fun t => { t with coeff := -t.coeff })

def selectorRow (lhs rhs position out : Bit) : Constraint :=
  ⟨lcSub rhs.lc lhs.lc, position.lc, lcSub out.lc lhs.lc⟩

/-- The allocated output and its Boolean row precede the selector equation. -/
def selectBit (lhs rhs position : Bit) : Program Bit := do
  let out ← Bit.alloc fun get => if position.read get then rhs.read get else lhs.read get
  emit (selectorRow lhs rhs position out)
  pure out

def selectPairs (lhs rhs : Vector Bit 256) (position : Bit) :
    (n : Nat) → n ≤ 256 → Program (Vector (Bit × Bit) n)
  | 0, _ => pure #v[]
  | n + 1, hn => do
    let prev ← selectPairs lhs rhs position n (by omega)
    let x ← selectBit lhs[n] rhs[n] position
    let y ← selectBit rhs[n] lhs[n] position
    pure (prev.push (x, y))

/-- Allocation is interleaved `(x₀,y₀), …`, but the hash sees all x bits then all y bits. -/
def pairBlock (pairs : Vector (Bit × Bit) 256) : Vector Bit 512 :=
  Vector.ofFn fun i : Fin 512 =>
    if h : i.val < 256 then pairs[(⟨i.val, h⟩ : Fin 256)].1
    else pairs[(⟨i.val - 256, by omega⟩ : Fin 256)].2

def selectBlock (lhs rhs : Vector Bit 256) (position : Bit) : Program (Vector Bit 512) := do
  let pairs ← selectPairs lhs rhs position 256 (by decide)
  pure (pairBlock pairs)

theorem eval_lcSub (get : Lookup) (lhs rhs : LC) :
    (lcSub lhs rhs).eval get = lhs.eval get - rhs.eval get := by
  rw [lcSub, eval_append, sub_eq_add_neg]
  congr 1
  induction rhs with
  | nil => simp
  | cons t ts ih => simp [ih, neg_mul, add_comm]

theorem read_agrees {s : Build} {get other : Lookup} (h : s.Agrees get other)
    {b : Bit} (hb : b.InBounds s) : b.read get = b.read other := by
  exact Bit.read_agrees h hb

theorem valid_agrees {s : Build} {get other : Lookup} (h : s.Agrees get other)
    {b : Bit} (hb : b.InBounds s) : b.Valid get ↔ b.Valid other := by
  exact Bit.valid_agrees h hb

theorem readBits_agrees {s : Build} {get other : Lookup} (h : s.Agrees get other)
    {bits : Vector Bit n} (hb : BitsBounds s bits) :
    bits.map (Bit.read get) = bits.map (Bit.read other) := by
  ext i hi
  simpa using read_agrees h (hb ⟨i, hi⟩)

theorem bitsValid_agrees {s : Build} {get other : Lookup} (h : s.Agrees get other)
    {bits : Vector Bit n} (hb : BitsBounds s bits) : BitsValid get bits ↔ BitsValid other bits :=
  ⟨fun hv i => (valid_agrees h (hb i)).mp (hv i), fun hv i => (valid_agrees h (hb i)).mpr (hv i)⟩

private theorem bitBounds_mono {s t : Build} (h : s.Extends t) {b : Bit}
    (hb : b.InBounds s) : b.InBounds t := by
  exact hb.mono h

theorem bitsBounds_mono {s t : Build} (h : s.Extends t) {bits : Vector Bit n}
    (hb : BitsBounds s bits) : BitsBounds t bits := fun i => bitBounds_mono h (hb i)

/-- Add a frame condition to soundness and completeness. The frame may refer
to read values in the prefix but is preserved when only fresh wires are written. -/
private theorem framed {s : Build} {p : Program α} {pre frame : Lookup → Prop}
    {post : α → Lookup → Prop} (hp : Program.Verified s p pre post)
    (keep : ∀ {g g'}, s.Agrees g g' → frame g → frame g') :
    Program.Verified s p (fun g => pre g ∧ frame g) (fun a g => post a g ∧ frame g) := by
  refine ⟨hp.extends, hp.fits, hp.scoped, fun g h1 hs h => ⟨hp.sound g h1 hs h.1, h.2⟩, ?_⟩
  intro hw hs hr h
  obtain ⟨ht, htrows, htpost⟩ := hp.complete hw hs hr h.1
  exact ⟨ht, htrows, htpost, keep (hp.extends.agrees hs) h.2⟩

private theorem selectorRow_holds (get : Lookup) (h1 : get (.primary 0) = 1)
    (lhs rhs pos out : Bit) (hl : lhs.Valid get) (hr : rhs.Valid get)
    (hp : pos.Valid get) (ho : out.Valid get) :
    (selectorRow lhs rhs pos out).Holds get ↔
      out.read get = (if pos.read get then rhs.read get else lhs.read get) := by
  unfold Bit.Valid at hl hr hp ho
  simp only [selectorRow, Constraint.Holds, eval_lcSub, Bit.eval_lc _ _ h1, hl, hr, hp, ho]
  cases pos.read get <;> cases lhs.read get <;> cases rhs.read get <;> cases out.read get <;>
    simp [Zcash.Pools.Sapling.Circuit.bit]

theorem lcSub_inBounds {s : Build} {l r : LC}
    (hl : l.InBounds s.primaryCount s.auxCount) (hr : r.InBounds s.primaryCount s.auxCount) :
    (lcSub l r).InBounds s.primaryCount s.auxCount := by
  intro t ht
  simp only [lcSub, List.mem_append, List.mem_map] at ht
  rcases ht with h | ⟨u, hu, rfl⟩
  · exact hl t h
  · exact hr u hu

private theorem selectorRow_inBounds {s : Build} {lhs rhs pos out : Bit}
    (h1 : s.InBounds (.primary 0)) (hl : lhs.InBounds s) (hr : rhs.InBounds s)
    (hp : pos.InBounds s) (ho : out.InBounds s) :
    (selectorRow lhs rhs pos out).InBounds s.primaryCount s.auxCount :=
  ⟨lcSub_inBounds (rhs.lc_inBounds s h1 hr) (lhs.lc_inBounds s h1 hl),
   pos.lc_inBounds s h1 hp,
   lcSub_inBounds (out.lc_inBounds s h1 ho) (lhs.lc_inBounds s h1 hl)⟩

private theorem selectBit_inBounds (s : Build) (lhs rhs pos : Bit) :
    ((selectBit lhs rhs pos).run s).1.InBounds ((selectBit lhs rhs pos).run s).2 :=
  Bit.alloc_inBounds s (fun g => if pos.read g then rhs.read g else lhs.read g)

private theorem selectBit_verified (s : Build) (lhs rhs pos : Bit)
    (hbl : lhs.InBounds s) (hbr : rhs.InBounds s) (hbp : pos.InBounds s) :
    Program.Verified s (selectBit lhs rhs pos)
      (fun get => lhs.Valid get ∧ rhs.Valid get ∧ pos.Valid get)
      (fun out get => out.Valid get ∧
        out.read get = (if pos.read get then rhs.read get else lhs.read get)) := by
  let f : Lookup → Bool := fun get => if pos.read get then rhs.read get else lhs.read get
  let out := ((Bit.alloc f).run s).1
  let t := ((Bit.alloc f).run s).2
  have ha := Bit.alloc_verified s f
  change Program.Verified s (Bit.alloc f >>= fun b => do
    emit (selectorRow lhs rhs pos b)
    pure b) _ _
  refine ⟨?_, ha.fits, ?_, ?_, ?_⟩
  · exact ⟨ha.extends.primary, ha.extends.aux,
      ha.extends.rows.trans (Build.extends_pushRow t _).rows, ha.extends.agrees⟩
  · intro hw
    have tw := ha.scoped hw
    exact Build.scoped_pushRow tw (selectorRow_inBounds tw.1 (hbl.mono ha.extends)
      (hbr.mono ha.extends) (hbp.mono ha.extends) (Bit.alloc_inBounds s f))
  · intro get h1 hrows hpre
    have hrs := (Build.rowsHold_pushRow t (selectorRow lhs rhs pos out) get).mp hrows
    have hout := ha.sound get h1 hrs.1 trivial
    exact ⟨hout, (selectorRow_holds get h1 lhs rhs pos out hpre.1 hpre.2.1 hpre.2.2 hout).mp hrs.2⟩
  · intro hw hs hrows hpre
    obtain ⟨ht, htrows, hout⟩ := ha.complete hw hs hrows trivial
    have agree := ha.extends.agrees hs
    have hl := (valid_agrees agree hbl).mp hpre.1
    have hr := (valid_agrees agree hbr).mp hpre.2.1
    have hp := (valid_agrees agree hbp).mp hpre.2.2
    have he : out.read t.assignment.get = f t.assignment.get := by
      rw [Bit.alloc_read s f hs]
      change (if pos.read s.assignment.get then rhs.read s.assignment.get else lhs.read s.assignment.get) =
        (if pos.read t.assignment.get then rhs.read t.assignment.get else lhs.read t.assignment.get)
      rw [read_agrees agree hbl, read_agrees agree hbr, read_agrees agree hbp]
    have hrow := (selectorRow_holds _ ht.one lhs rhs pos out hl hr hp hout).mpr he
    exact ⟨ht, (Build.rowsHold_pushRow t _ _).mpr ⟨htrows, hrow⟩, hout, he⟩

private abbrev Selected (get : Lookup) (l r p out : Bit) :=
  out.Valid get ∧ out.read get = (if p.read get then r.read get else l.read get)

private theorem selected_agrees {s : Build} {get other : Lookup} (h : s.Agrees get other)
    {l r p out : Bit} (hl : l.InBounds s) (hr : r.InBounds s) (hp : p.InBounds s)
    (ho : out.InBounds s) (he : Selected get l r p out) : Selected other l r p out := by
  exact ⟨(valid_agrees h ho).mp he.1, by
    simpa only [read_agrees h hl, read_agrees h hr, read_agrees h hp, read_agrees h ho] using he.2⟩

abbrev SelectInputs (get : Lookup) (lhs rhs : Vector Bit 256) (pos : Bit) :=
  BitsValid get lhs ∧ BitsValid get rhs ∧ pos.Valid get

private theorem selectInputs_agrees {s : Build} {get other : Lookup} (h : s.Agrees get other)
    {lhs rhs : Vector Bit 256} {pos : Bit} (hl : BitsBounds s lhs) (hr : BitsBounds s rhs)
    (hp : pos.InBounds s) (he : SelectInputs get lhs rhs pos) : SelectInputs other lhs rhs pos :=
  ⟨(bitsValid_agrees h hl).mp he.1, (bitsValid_agrees h hr).mp he.2.1, (valid_agrees h hp).mp he.2.2⟩

private abbrev PairsBounds (s : Build) (pairs : Vector (Bit × Bit) n) :=
  ∀ i : Fin n, pairs[i].1.InBounds s ∧ pairs[i].2.InBounds s

private abbrev PairsSelected (get : Lookup) (lhs rhs : Vector Bit 256) (pos : Bit)
    (hn : n ≤ 256) (pairs : Vector (Bit × Bit) n) :=
  ∀ i : Fin n, Selected get lhs[i.castLE hn] rhs[i.castLE hn] pos pairs[i].1 ∧
    Selected get rhs[i.castLE hn] lhs[i.castLE hn] pos pairs[i].2

private theorem pairsSelected_agrees {s : Build} {get other : Lookup} (h : s.Agrees get other)
    {lhs rhs : Vector Bit 256} {pos : Bit} (hl : BitsBounds s lhs) (hr : BitsBounds s rhs)
    (hp : pos.InBounds s) {hn : n ≤ 256} {pairs : Vector (Bit × Bit) n}
    (hb : PairsBounds s pairs) (he : PairsSelected get lhs rhs pos hn pairs) :
    PairsSelected other lhs rhs pos hn pairs := fun i =>
  ⟨selected_agrees h (hl ⟨i.val, by omega⟩) (hr ⟨i.val, by omega⟩) hp (hb i).1 (he i).1,
   selected_agrees h (hr ⟨i.val, by omega⟩) (hl ⟨i.val, by omega⟩) hp (hb i).2 (he i).2⟩

private theorem selectPairs_verified (s : Build) (lhs rhs : Vector Bit 256) (pos : Bit)
    (hbl : BitsBounds s lhs) (hbr : BitsBounds s rhs) (hbp : pos.InBounds s)
    (n : Nat) (hn : n ≤ 256) :
    let p := selectPairs lhs rhs pos n hn
    Program.Verified s p (fun g => SelectInputs g lhs rhs pos)
      (fun pairs g => SelectInputs g lhs rhs pos ∧ PairsSelected g lhs rhs pos hn pairs) ∧
    PairsBounds (p.run s).2 (p.run s).1 := by
  induction n with
  | zero =>
    exact ⟨Program.Verified.pure (fun _ hg => ⟨hg, fun i => Fin.elim0 i⟩), fun i => Fin.elim0 i⟩
  | succ n ih =>
    let p := selectPairs lhs rhs pos n (by omega)
    let w := (p.run s).1
    let t := (p.run s).2
    have ⟨prior, wb⟩ := ih (by omega)
    let j : Fin 256 := ⟨n, by omega⟩
    let px := selectBit lhs[j] rhs[j] pos
    let x := (px.run t).1
    let u := (px.run t).2
    let py := selectBit rhs[j] lhs[j] pos
    let y := (py.run u).1
    let v := (py.run u).2
    have lt := bitsBounds_mono prior.extends hbl
    have rt := bitsBounds_mono prior.extends hbr
    have pt := bitBounds_mono prior.extends hbp
    have xver := selectBit_verified t lhs[j] rhs[j] pos (lt j) (rt j) pt
    have xb := selectBit_inBounds t lhs[j] rhs[j] pos
    have lu := bitsBounds_mono xver.extends lt
    have ru := bitsBounds_mono xver.extends rt
    have pu := bitBounds_mono xver.extends pt
    have wu : PairsBounds u w := fun i =>
      ⟨bitBounds_mono xver.extends (wb i).1, bitBounds_mono xver.extends (wb i).2⟩
    have yver := selectBit_verified u rhs[j] lhs[j] pos (ru j) (lu j) pu
    have xv := (framed xver (frame := fun g =>
      SelectInputs g lhs rhs pos ∧ PairsSelected g lhs rhs pos (by omega) w)
      (fun h hr => ⟨selectInputs_agrees h lt rt pt hr.1,
        pairsSelected_agrees h lt rt pt wb hr.2⟩)).mono
      (pre' := fun g => SelectInputs g lhs rhs pos ∧ PairsSelected g lhs rhs pos (by omega) w)
      (fun _ h => ⟨⟨h.1.1 j, h.1.2.1 j, h.1.2.2⟩, h⟩) (fun _ _ h => h)
    have yv := (framed yver (frame := fun g => Selected g lhs[j] rhs[j] pos x ∧
      SelectInputs g lhs rhs pos ∧ PairsSelected g lhs rhs pos (by omega) w)
      (fun h hr => ⟨selected_agrees h (lu j) (ru j) pu xb hr.1,
        selectInputs_agrees h lu ru pu hr.2.1, pairsSelected_agrees h lu ru pu wu hr.2.2⟩)).mono
      (pre' := fun g => Selected g lhs[j] rhs[j] pos x ∧
        SelectInputs g lhs rhs pos ∧ PairsSelected g lhs rhs pos (by omega) w)
      (fun _ h => ⟨⟨h.2.1.2.1 j, h.2.1.1 j, h.2.1.2.2⟩, h⟩) (fun _ _ h => h)
    change Program.Verified s (p >>= fun w => do
      let x ← px
      let y ← py
      pure (w.push (x, y))) _ _ ∧ PairsBounds v (w.push (x, y))
    refine ⟨prior.bind (xv.bind (yv.bind (Program.Verified.pure ?_))), ?_⟩
    · intro g h
      refine ⟨h.2.2.1, fun i => ?_⟩
      by_cases hi : i.val < n
      · simpa only [Fin.getElem_fin, Vector.getElem_push, Fin.val_castLE, Fin.val_mk,
          dite_eq_left hi, w, p] using h.2.2.2 ⟨i.val, hi⟩
      · have ei : i.val = n := by omega
        simp only [Fin.getElem_fin, Vector.getElem_push, Fin.val_castLE, ei, Nat.lt_irrefl,
          ↓reduceDIte]
        exact ⟨h.2.1, h.1⟩
    · intro i
      by_cases hi : i.val < n
      · have h := wu ⟨i.val, hi⟩
        simp only [Fin.getElem_fin, Vector.getElem_push, dite_eq_left hi]
        exact ⟨bitBounds_mono yver.extends h.1, bitBounds_mono yver.extends h.2⟩
      · simp only [Fin.getElem_fin, Vector.getElem_push, dite_eq_right hi]
        exact ⟨bitBounds_mono yver.extends xb, selectBit_inBounds u rhs[j] lhs[j] pos⟩

private theorem pairBlock_selected (g : Lookup) (lhs rhs : Vector Bit 256) (pos : Bit)
    (pairs : Vector (Bit × Bit) 256) (hs : PairsSelected g lhs rhs pos le_rfl pairs) :
    BitsValid g (pairBlock pairs) ∧ (pairBlock pairs).map (Bit.read g) =
      (if pos.read g then rhs.map (Bit.read g) ++ lhs.map (Bit.read g)
       else lhs.map (Bit.read g) ++ rhs.map (Bit.read g)) := by
  constructor
  · intro i
    by_cases h : i.val < 256
    · simpa only [pairBlock, Fin.getElem_fin, Vector.getElem_ofFn, dite_eq_left h] using (hs ⟨i.val, h⟩).1.1
    · simpa only [pairBlock, Fin.getElem_fin, Vector.getElem_ofFn, dite_eq_right h] using (hs ⟨i.val - 256, by omega⟩).2.1
  · ext i hi
    by_cases h : i < 256
    · have he := (hs ⟨i, h⟩).1.2
      cases hp : pos.read g <;>
        simpa only [pairBlock, Vector.getElem_ofFn, Vector.getElem_map, Vector.getElem_append_left h,
          Fin.getElem_fin, Fin.val_mk, Fin.val_castLE, hp, h, Bool.false_eq_true,
          ↓reduceIte, ↓reduceDIte] using he
    · have he := (hs ⟨i - 256, by omega⟩).2.2
      have h' : 256 ≤ i := by omega
      have append_right (xs ys : Vector Bool 256) : (xs ++ ys)[i] = ys[i - 256]'(by omega) :=
        Vector.getElem_append_right (show i < 256 + 256 from hi) h'
      cases hp : pos.read g <;>
        simpa only [pairBlock, Vector.getElem_ofFn, Vector.getElem_map, append_right,
          Fin.getElem_fin, Fin.val_mk, Fin.val_castLE, hp, h, Bool.false_eq_true,
          ↓reduceIte, ↓reduceDIte] using he

attribute [local irreducible] pairBlock in
private theorem pairBlock_bounds (s : Build) (pairs : Vector (Bit × Bit) 256) (hb : PairsBounds s pairs) :
    BitsBounds s (pairBlock pairs) := by
  intro i
  by_cases h : i.val < 256
  · simpa only [pairBlock, Fin.getElem_fin, Vector.getElem_ofFn, dite_eq_left h] using (hb ⟨i.val, h⟩).1
  · simpa only [pairBlock, Fin.getElem_fin, Vector.getElem_ofFn, dite_eq_right h] using (hb ⟨i.val - 256, by omega⟩).2

attribute [local irreducible] selectPairs pairBlock in
theorem selectBlock_verified (s : Build) (lhs rhs : Vector Bit 256) (pos : Bit)
    (hbl : BitsBounds s lhs) (hbr : BitsBounds s rhs) (hbp : pos.InBounds s) :
    Program.Verified s (selectBlock lhs rhs pos) (fun g => SelectInputs g lhs rhs pos)
      (fun block g => BitsValid g block ∧
        block.map (Bit.read g) = (if pos.read g then
          rhs.map (Bit.read g) ++ lhs.map (Bit.read g)
        else lhs.map (Bit.read g) ++ rhs.map (Bit.read g))) ∧
    BitsBounds ((selectBlock lhs rhs pos).run s).2 ((selectBlock lhs rhs pos).run s).1 := by
  let p := selectPairs lhs rhs pos 256 le_rfl
  obtain ⟨hv, hb⟩ := selectPairs_verified s lhs rhs pos hbl hbr hbp 256 le_rfl
  exact ⟨hv.bind (Program.Verified.pure (fun g h => pairBlock_selected g lhs rhs pos (p.run s).1 h.2)),
    pairBlock_bounds (p.run s).2 (p.run s).1 hb⟩

private theorem selectBit_shape (lhs rhs pos : Bit) :
    Program.ShapeEq (selectBit lhs rhs pos) (selectBit lhs rhs pos) := by
  unfold selectBit
  exact (Bit.alloc_shape _ _).bind fun out =>
    (Program.ShapeEq.emit (selectorRow lhs rhs pos out)).bind fun _ => Program.ShapeEq.pure _

private theorem selectPairs_shape (lhs rhs : Vector Bit 256) (pos : Bit) (n : Nat) (hn : n ≤ 256) :
    Program.ShapeEq (selectPairs lhs rhs pos n hn) (selectPairs lhs rhs pos n hn) := by
  induction n with
  | zero => exact Program.ShapeEq.pure _
  | succ n ih =>
    unfold selectPairs
    exact (ih (by omega)).bind fun w =>
      (selectBit_shape _ _ _).bind fun x =>
        (selectBit_shape _ _ _).bind fun y => Program.ShapeEq.pure (w.push (x, y))

theorem selectBlock_shape (lhs rhs : Vector Bit 256) (pos : Bit) :
    Program.ShapeEq (selectBlock lhs rhs pos) (selectBlock lhs rhs pos) := by
  unfold selectBlock
  exact (selectPairs_shape lhs rhs pos 256 (by decide)).bind fun _ => Program.ShapeEq.pure _

private theorem selectPairs_primaryCount (s : Build) (lhs rhs : Vector Bit 256) (pos : Bit)
    (n : Nat) (hn : n ≤ 256) :
    ((selectPairs lhs rhs pos n hn).run s).2.primaryCount = s.primaryCount := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (by omega)

theorem selectBlock_primaryCount (s : Build) (lhs rhs : Vector Bit 256) (pos : Bit) :
    ((selectBlock lhs rhs pos).run s).2.primaryCount = s.primaryCount :=
  selectPairs_primaryCount s lhs rhs pos 256 le_rfl

end Zcash.Pools.Sprout.Circuit.PathImplementation
