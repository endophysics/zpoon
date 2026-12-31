module

public import Zcash.Pools.Sprout.Circuit.AmountBits
public import Zcash.Pools.Sapling.Circuit.BlakeWord

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

open Sapling (Fr)
open Sapling.Circuit (bit bitsField bitsNat bitsField_bits)
open Sapling.Circuit.R1CS
open Sapling.Circuit.GadgetRows (one wire eval_append)
open Sapling.Circuit.Blake (fromBits fromBits_get)

abbrev ValueValid (get : Lookup) (bits : Vector Bit 64) : Prop := BitsValid get bits
abbrev ValueBounds (s : Build) (bits : Vector Bit 64) : Prop := BitsBounds s bits

/-- `NoteValue::new`: allocate the 64 Boolean variables from low to high bit. -/
def valueProgram (v : UInt64) : Program (Vector Bit 64) :=
  allocBits (Vector.ofFn fun i => v.toNat.testBit i.val)

/-- Read the 64 little-endian bit handles as an unsigned machine word. -/
def readAmount (get : Lookup) (bits : Vector Bit 64) : UInt64 :=
  UInt64.ofBitVec (fromBits fun i : Fin 64 => bits[i].read get)

@[simp] theorem readAmount_bit (get : Lookup) (bits : Vector Bit 64) (i : Fin 64) :
    (readAmount get bits).toNat.testBit i.val = bits[i].read get :=
  fromBits_get _ i

theorem readAmount_agrees {s : Build} {get other : Lookup} (h : s.Agrees get other)
    {bits : Vector Bit 64} (hb : ValueBounds s bits) : readAmount get bits = readAmount other bits := by
  unfold readAmount
  exact congrArg (UInt64.ofBitVec ∘ fromBits)
    (funext fun i => Bit.read_agrees h (hb i))

/-- MSB first *within* each byte, preserving little-endian byte order. This
    is the order used by both the note commitment and public multipacking. -/
def valueMSB (bits : Vector Bit 64) : Vector Bit 64 :=
  Vector.ofFn fun i => bits[8 * (i.val / 8) + (7 - i.val % 8)]'(by have := i.isLt; omega)

theorem valueMSB_read (get : Lookup) (bits : Vector Bit 64) (i : Fin 64) :
    (valueMSB bits)[i].read get =
      (readAmount get bits).toNat.testBit (8 * (i.val / 8) + (7 - i.val % 8)) := by
  have hi : 8 * (i.val / 8) + (7 - i.val % 8) < 64 := by have := i.isLt; omega
  simpa [valueMSB] using (readAmount_bit get bits ⟨_, hi⟩).symm

theorem valueMSB_valid (get : Lookup) (bits : Vector Bit 64) (h : ValueValid get bits) :
    ValueValid get (valueMSB bits) := by
  intro i
  have hi : 8 * (i.val / 8) + (7 - i.val % 8) < 64 := by have := i.isLt; omega
  simpa [valueMSB] using h ⟨_, hi⟩

theorem valueMSB_bounds (s : Build) (bits : Vector Bit 64) (h : ValueBounds s bits) :
    ValueBounds s (valueMSB bits) := by
  intro i
  have hi : 8 * (i.val / 8) + (7 - i.val % 8) < 64 := by have := i.isLt; omega
  simpa [valueMSB] using h ⟨_, hi⟩

def valueTerms (c : Fr) : List Bit → LC
  | [] => []
  | b :: rest => b.scale c ++ valueTerms (c * 2) rest

/-- `NoteValue::lc`, retaining original low-to-high term order. -/
def valueLC (bits : Vector Bit 64) : LC := valueTerms 1 bits.toList

private theorem valueTerms_eval (get : Lookup) (h1 : get one = 1) (c : Fr)
    (bits : List Bit) (h : ∀ b ∈ bits, b.Valid get) :
    (valueTerms c bits).eval get = c * bitsField (bits.map fun b => bit (b.read get)) := by
  induction bits generalizing c with
  | nil => simp [valueTerms, bitsField]
  | cons b rest ih =>
    have hb : b.eval get = bit (b.read get) := h b (by simp)
    simp only [valueTerms, eval_append, Bit.eval_scale _ _ _ h1, hb, List.map_cons, bitsField,
      ih (c * 2) (fun u hu => h u (List.mem_cons_of_mem _ hu)), mul_add, mul_assoc]

private theorem bitsNat_eq_toNat (bs : List Bool) :
    bitsNat bs = (BitVec.ofBoolListLE bs).toNat := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [bitsNat, BitVec.ofBoolListLE, ih, Nat.add_comm, Nat.mul_comm]

theorem valueLC_eval (get : Lookup) (bits : Vector Bit 64) (hone : get one = 1)
    (hbool : ValueValid get bits) : (valueLC bits).eval get = ((readAmount get bits).toNat : Fr) := by
  have hv : ∀ b ∈ bits.toList, b.Valid get := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem (Vector.mem_toList_iff.mp hb)
    exact hbool ⟨i, hi⟩
  have listed : bits.toList.map (fun b => b.read get) = List.ofFn (fun i : Fin 64 => bits[i].read get) := by
    apply List.ext_getElem
    · simp only [List.length_map, Vector.length_toList, List.length_ofFn]
    · intro i hi hj
      simp only [List.getElem_map, Vector.getElem_toList, List.getElem_ofFn, Fin.getElem_fin]
  rw [valueLC, valueTerms_eval get hone 1 bits.toList hv, one_mul]
  change bitsField (bits.toList.map (bit ∘ fun b => b.read get)) = _
  rw [← List.map_map, bitsField_bits, bitsNat_eq_toNat, listed]
  rfl

private theorem valueTerms_bounds (s : Build) (h1 : s.InBounds one) (c : Fr) (bits : List Bit)
    (h : ∀ b ∈ bits, b.InBounds s) : (valueTerms c bits).InBounds s.primaryCount s.auxCount := by
  induction bits generalizing c with
  | nil => simp [valueTerms, LC.InBounds]
  | cons b rest ih =>
    intro t ht
    simp only [valueTerms, List.mem_append] at ht
    rcases ht with ht | ht
    · exact Bit.scale_inBounds b s c h1 (h b (by simp)) t ht
    · exact ih (c * 2) (fun u hu => h u (List.mem_cons_of_mem _ hu)) t ht

theorem valueLC_bounds (s : Build) (bits : Vector Bit 64) (hone : s.InBounds one)
    (hb : ValueBounds s bits) : (valueLC bits).InBounds s.primaryCount s.auxCount := by
  unfold valueLC
  apply valueTerms_bounds s hone
  intro b h
  obtain ⟨i, hi, rfl⟩ := Vector.getElem_of_mem (Vector.mem_toList_iff.mp h)
  exact hb ⟨i, hi⟩

private theorem cast_eq_of_lt {a b : Nat}
    (ha : a < Sapling.Statement.jubjubQ) (hb : b < Sapling.Statement.jubjubQ) :
    (a : Fr) = (b : Fr) ↔ a = b := by
  constructor
  · intro h
    simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val h
  · rintro rfl
    rfl

private theorem single_small (x : UInt64) : x.toNat < Sapling.Statement.jubjubQ :=
  x.toNat_lt.trans (by decide)

theorem valueLC_eq_zero_iff (get : Lookup) (bits : Vector Bit 64) (hone : get one = 1)
    (hbool : ValueValid get bits) : (valueLC bits).eval get = 0 ↔ readAmount get bits = 0 := by
  rw [valueLC_eval get bits hone hbool]
  have he : (readAmount get bits).toNat = (0 : UInt64).toNat ↔ readAmount get bits = 0 :=
    UInt64.toNat_inj
  exact (cast_eq_of_lt (single_small _) (by decide : (0 : Nat) < Sapling.Statement.jubjubQ)).trans
    (by simpa only [UInt64.toNat_zero] using he)

theorem valueProgram_verified (s : Build) (v : UInt64) :
    Program.Verified s (valueProgram v) (fun _ => True) (fun bits get => ValueValid get bits) :=
  allocBits_verified s _

theorem valueProgram_bounds (s : Build) (v : UInt64) :
    let (bits, t) := (valueProgram v).run s
    ValueBounds t bits := allocBits_bounds s _

private theorem read_allocatedAmount (s : Build) (digits : Vector Bool 64) (v : UInt64) (hs : s.Fits)
    (hv : ∀ i : Fin 64, digits[i] = v.toNat.testBit i.val) :
    readAmount ((allocBits digits).run s).2.assignment.get ((allocBits digits).run s).1 = v := by
  have h (i : Fin 64) := allocBits_read s digits i hs
  generalize (allocBits digits).run s = out at h ⊢
  rcases out with ⟨bits, t⟩
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 64 := ⟨i, hi⟩
  exact (readAmount_bit t.assignment.get bits j).trans ((h j).trans (hv j))

theorem valueProgram_read (s : Build) (v : UInt64) (hs : s.Fits) :
    readAmount ((valueProgram v).run s).2.assignment.get ((valueProgram v).run s).1 = v := by
  unfold valueProgram
  exact read_allocatedAmount s (Vector.ofFn fun i : Fin 64 => v.toNat.testBit i.val) v hs
    (fun i => by simp only [Fin.getElem_fin, Vector.getElem_ofFn])

theorem valueProgram_shape (v v' : UInt64) : Program.ShapeEq (valueProgram v) (valueProgram v') :=
  allocBits_sameShape _ _

theorem valueProgram_primaryCount (s : Build) (v : UInt64) :
    ((valueProgram v).run s).2.primaryCount = s.primaryCount := allocBits_primaryCount s _

/-- Public value followed by the two private slot values. The recorded LC is
    an ordered concatenation; no duplicate is merged or zero term removed. -/
def valueSumLC (pub x y : Vector Bit 64) : LC := valueLC pub ++ (valueLC x ++ valueLC y)

def valueSum (get : Lookup) (pub x y : Vector Bit 64) : Nat :=
  (readAmount get pub).toNat + ((readAmount get x).toNat + (readAmount get y).toNat)

private theorem valueSum_small (get : Lookup) (pub x y : Vector Bit 64) :
    valueSum get pub x y < Sapling.Statement.jubjubQ := by
  have a := (readAmount get pub).toNat_lt
  have b := (readAmount get x).toNat_lt
  have c := (readAmount get y).toNat_lt
  have bound : 3 * 2 ^ 64 < Sapling.Statement.jubjubQ := by decide
  unfold valueSum
  omega

private theorem valueSumLC_eval (get : Lookup) (hone : get one = 1) {pub x y : Vector Bit 64}
    (hpub : ValueValid get pub) (hx : ValueValid get x) (hy : ValueValid get y) :
    (valueSumLC pub x y).eval get = (valueSum get pub x y : Fr) := by
  simp only [valueSumLC, valueSum, eval_append, valueLC_eval _ _ hone hpub, valueLC_eval _ _ hone hx,
    valueLC_eval _ _ hone hy, Nat.cast_add]

private theorem valueSumLC_bounds (s : Build) (hone : s.InBounds one) {pub x y : Vector Bit 64}
    (hpub : ValueBounds s pub) (hx : ValueBounds s x) (hy : ValueBounds s y) :
    (valueSumLC pub x y).InBounds s.primaryCount s.auxCount := by
  intro t ht
  simp only [valueSumLC, List.mem_append] at ht
  rcases ht with h | h | h
  · exact valueLC_bounds s _ hone hpub t h
  · exact valueLC_bounds s _ hone hx t h
  · exact valueLC_bounds s _ hone hy t h

/-- Archived `left hand side can be expressed as a 64-bit unsigned integer`. -/
def balanceBoundRow (pub x y total : Vector Bit 64) : Constraint :=
  ⟨valueSumLC pub x y, wire one, valueLC total⟩

/-- Archived `balance equation`. The left side is the original three
    concatenated values, not the auxiliary `total` from the preceding row. -/
def balanceRow (vpubOld old0 old1 vpubNew new0 new1 : Vector Bit 64) : Constraint :=
  ⟨valueSumLC vpubOld old0 old1, wire one, valueSumLC vpubNew new0 new1⟩

theorem balanceBoundRow_iff (get : Lookup) (hone : get one = 1) {pub x y total : Vector Bit 64}
    (hpub : ValueValid get pub) (hx : ValueValid get x) (hy : ValueValid get y)
    (htotal : ValueValid get total) : (balanceBoundRow pub x y total).Holds get ↔
    valueSum get pub x y = (readAmount get total).toNat := by
  have hw : (wire one).eval get = 1 := by simp [hone]
  change ((valueSumLC pub x y).eval get * (wire one).eval get = (valueLC total).eval get) ↔ _
  rw [hw, mul_one, valueSumLC_eval get hone hpub hx hy, valueLC_eval get total hone htotal]
  exact cast_eq_of_lt (valueSum_small ..) (single_small _)

theorem balanceRow_iff (get : Lookup) (hone : get one = 1) {vpubOld old0 old1 vpubNew new0 new1 : Vector Bit 64}
    (hpubOld : ValueValid get vpubOld) (hold0 : ValueValid get old0) (hold1 : ValueValid get old1)
    (hpubNew : ValueValid get vpubNew) (hnew0 : ValueValid get new0) (hnew1 : ValueValid get new1) :
    (balanceRow vpubOld old0 old1 vpubNew new0 new1).Holds get ↔
      valueSum get vpubOld old0 old1 = valueSum get vpubNew new0 new1 := by
  have hw : (wire one).eval get = 1 := by simp [hone]
  change ((valueSumLC vpubOld old0 old1).eval get * (wire one).eval get =
    (valueSumLC vpubNew new0 new1).eval get) ↔ _
  rw [hw, mul_one, valueSumLC_eval get hone hpubOld hold0 hold1, valueSumLC_eval get hone hpubNew hnew0 hnew1]
  exact cast_eq_of_lt (valueSum_small ..) (valueSum_small ..)

/-- The SDK's wrapping computation supplies the exact total whenever the
    independently required common sum is in `ValueType`. -/
theorem wrapped_sum_toNat (a b c : UInt64) (h : a.toNat + (b.toNat + c.toNat) < 2 ^ 64) :
    (a + b + c).toNat = a.toNat + (b.toNat + c.toNat) := by
  rw [UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (show a.toNat + b.toNat < 2 ^ 64 by omega)]
  rw [Nat.mod_eq_of_lt (show a.toNat + b.toNat + c.toNat < 2 ^ 64 by omega), Nat.add_assoc]

/-- In particular, conservation by itself does not admit an overflowing sum:
    the equality row holds, but no Boolean 64-bit total can satisfy the bound row. -/
theorem balance_reject_overflow (get : Lookup) (hone : get one = 1)
    {vpubOld old0 old1 vpubNew new0 new1 total : Vector Bit 64}
    (hpubOld : ValueValid get vpubOld) (hold0 : ValueValid get old0) (hold1 : ValueValid get old1)
    (hpubNew : ValueValid get vpubNew) (hnew0 : ValueValid get new0) (hnew1 : ValueValid get new1)
    (htotal : ValueValid get total)
    (equal : valueSum get vpubOld old0 old1 = valueSum get vpubNew new0 new1)
    (overflow : 2 ^ 64 ≤ valueSum get vpubOld old0 old1) :
    (balanceRow vpubOld old0 old1 vpubNew new0 new1).Holds get ∧
      ¬ (balanceBoundRow vpubOld old0 old1 total).Holds get := by
  refine ⟨(balanceRow_iff get hone hpubOld hold0 hold1 hpubNew hnew0 hnew1).mpr equal, ?_⟩
  rw [balanceBoundRow_iff get hone hpubOld hold0 hold1 htotal]
  intro h
  rw [h] at overflow
  exact (Nat.not_lt_of_ge overflow) (readAmount get total).toNat_lt

/-- Allocate the wrapped witness output and immediately constrain the left
    side; the historical circuit schedules the new notes only after this row. -/
def balanceBoundProgram (pub x y : Vector Bit 64) (sum : UInt64) : Program (Vector Bit 64) := do
  let total ← valueProgram sum
  emit (balanceBoundRow pub x y total)
  pure total

def balanceProgram (vpubOld old0 old1 vpubNew new0 new1 : Vector Bit 64) : Program Unit :=
  emit (balanceRow vpubOld old0 old1 vpubNew new0 new1)

@[simp] theorem run_balanceBoundProgram (s : Build) (pub x y : Vector Bit 64) (sum : UInt64) :
    (balanceBoundProgram pub x y sum).run s =
      (((valueProgram sum).run s).1,
        ((valueProgram sum).run s).2.pushRow (balanceBoundRow pub x y ((valueProgram sum).run s).1)) := rfl

theorem balanceBoundProgram_primaryCount (s : Build) (pub x y : Vector Bit 64) (sum : UInt64) :
    ((balanceBoundProgram pub x y sum).run s).2.primaryCount = s.primaryCount :=
  valueProgram_primaryCount s sum

theorem balanceProgram_primaryCount (s : Build) (pub x y pub' x' y' : Vector Bit 64) :
    ((balanceProgram pub x y pub' x' y').run s).2.primaryCount = s.primaryCount := rfl

theorem balanceBoundProgram_shape (pub x y : Vector Bit 64) (sum sum' : UInt64) :
    Program.ShapeEq (balanceBoundProgram pub x y sum) (balanceBoundProgram pub x y sum') := by
  intro s t e
  obtain ⟨eq, shape⟩ := valueProgram_shape sum sum' s t e
  simp only [run_balanceBoundProgram]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact (Program.ShapeEq.emit (balanceBoundRow pub x y ((valueProgram sum').run t).1) _ _ shape).2

theorem balanceBoundProgram_bounds (s : Build) (pub x y : Vector Bit 64) (sum : UInt64) :
    let (total, t) := (balanceBoundProgram pub x y sum).run s
    ValueBounds t total := by
  rw [run_balanceBoundProgram]
  exact valueProgram_bounds s sum

theorem balanceBoundProgram_sound (s : Build) (pub x y : Vector Bit 64) (sum : UInt64)
    (get : Lookup) (hone : get one = 1) (hr : ((balanceBoundProgram pub x y sum).run s).2.RowsHold get)
    (hp : ValueValid get pub) (hx : ValueValid get x) (hy : ValueValid get y) :
    let total := ((balanceBoundProgram pub x y sum).run s).1
    ValueValid get total ∧ valueSum get pub x y = (readAmount get total).toNat := by
  rw [run_balanceBoundProgram] at hr ⊢
  obtain ⟨hprev, hrow⟩ := (Build.rowsHold_pushRow ..).mp hr
  have ht := (valueProgram_verified s sum).sound get hone hprev trivial
  exact ⟨ht, (balanceBoundRow_iff get hone hp hx hy ht).mp hrow⟩

theorem balanceProgram_sound (s : Build) {pub x y pub' x' y' : Vector Bit 64}
    (get : Lookup) (hone : get one = 1) (hr : ((balanceProgram pub x y pub' x' y').run s).2.RowsHold get)
    (hp : ValueValid get pub) (hx : ValueValid get x) (hy : ValueValid get y)
    (hp' : ValueValid get pub') (hx' : ValueValid get x') (hy' : ValueValid get y') :
    valueSum get pub x y = valueSum get pub' x' y' :=
  (balanceRow_iff get hone hp hx hy hp' hx' hy').mp ((Build.rowsHold_pushRow ..).mp hr).2

/-- The allocated total cannot repair overflow. This conclusion requires no
    premise about the valuation of any of the newly allocated total bits. -/
theorem balanceBoundProgram_reject_overflow (s : Build) (pub x y : Vector Bit 64) (sum : UInt64)
    (get : Lookup) (hone : get one = 1)
    (hp : ValueValid get pub) (hx : ValueValid get x) (hy : ValueValid get y)
    (overflow : 2 ^ 64 ≤ valueSum get pub x y) :
    ¬ ((balanceBoundProgram pub x y sum).run s).2.RowsHold get := by
  intro hr
  have ⟨_, eq⟩ := balanceBoundProgram_sound s pub x y sum get hone hr hp hx hy
  rw [eq] at overflow
  exact Nat.not_lt_of_ge overflow (UInt64.toNat_lt _)

private theorem valueSum_agrees {s : Build} {get other : Lookup} (h : s.Agrees get other)
    {pub x y : Vector Bit 64} (hp : ValueBounds s pub) (hx : ValueBounds s x) (hy : ValueBounds s y) :
    valueSum get pub x y = valueSum other pub x y := by
  simp only [valueSum, readAmount_agrees h hp, readAmount_agrees h hx, readAmount_agrees h hy]

private theorem wire_one_bounds {s : Build} (h : s.InBounds one) :
    (wire one).InBounds s.primaryCount s.auxCount := by
  intro t ht
  rcases List.mem_singleton.mp ht with rfl
  exact h

/-- The extra total is constructible from semantic amounts alone. The premise
    on `sum` is discharged by `wrapped_sum_toNat` and the statement's bound;
    it is not an assumption that constructing this row succeeds. -/
theorem balanceBoundProgram_verified (s : Build) (pub x y : Vector Bit 64) (sum : UInt64)
    (hone : s.InBounds one) (hp : ValueBounds s pub) (hx : ValueBounds s x) (hy : ValueBounds s y) :
    Program.Verified s (balanceBoundProgram pub x y sum)
      (fun get => ValueValid get pub ∧ ValueValid get x ∧ ValueValid get y ∧
        valueSum get pub x y = sum.toNat)
      (fun total get => ValueValid get total ∧ readAmount get total = sum) := by
  let init := (valueProgram sum).run s
  let row := balanceBoundRow pub x y init.1
  have prev := valueProgram_verified s sum
  have ext := init.2.extends_pushRow row
  have scope : row.InBounds init.2.primaryCount init.2.auxCount := by
    have hone' := prev.extends.inBounds hone
    exact ⟨valueSumLC_bounds init.2 hone' (BitsBounds.mono hp prev.extends)
        (BitsBounds.mono hx prev.extends) (BitsBounds.mono hy prev.extends),
      wire_one_bounds hone',
      valueLC_bounds init.2 init.1 hone' (valueProgram_bounds s sum)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [run_balanceBoundProgram]
    exact ⟨prev.extends.primary, prev.extends.aux, prev.extends.rows.trans ext.rows, prev.extends.agrees⟩
  · rw [run_balanceBoundProgram]
    exact prev.fits
  · rw [run_balanceBoundProgram]
    exact fun h => Build.scoped_pushRow (prev.scoped h) scope
  · intro get h1 hr h
    obtain ⟨valid, eq⟩ := balanceBoundProgram_sound s pub x y sum get h1 hr h.1 h.2.1 h.2.2.1
    exact ⟨valid, UInt64.toNat_inj.mp (eq.symm.trans h.2.2.2)⟩
  · intro hw hs hr h
    rw [run_balanceBoundProgram]
    obtain ⟨ht, hrows, hvalid⟩ := prev.complete hw hs hr trivial
    have eq : readAmount init.2.assignment.get init.1 = sum := valueProgram_read s sum hs
    have agree := prev.extends.agrees hs
    have hrow : row.Holds init.2.assignment.get :=
      (balanceBoundRow_iff _ ht.one (BitsValid.agrees h.1 agree hp)
        (BitsValid.agrees h.2.1 agree hx) (BitsValid.agrees h.2.2.1 agree hy) hvalid).mpr
          ((valueSum_agrees agree hp hx hy).symm.trans
            (h.2.2.2.trans (congrArg UInt64.toNat eq.symm)))
    exact ⟨ht, (Build.rowsHold_pushRow ..).mpr ⟨hrows, hrow⟩, hvalid, eq⟩

theorem balanceProgram_verified (s : Build) (pub x y pub' x' y' : Vector Bit 64)
    (hone : s.InBounds one) (hp : ValueBounds s pub) (hx : ValueBounds s x) (hy : ValueBounds s y)
    (hp' : ValueBounds s pub') (hx' : ValueBounds s x') (hy' : ValueBounds s y') :
    Program.Verified s (balanceProgram pub x y pub' x' y')
      (fun get => ValueValid get pub ∧ ValueValid get x ∧ ValueValid get y ∧
        ValueValid get pub' ∧ ValueValid get x' ∧ ValueValid get y' ∧
        valueSum get pub x y = valueSum get pub' x' y')
      (fun _ get => valueSum get pub x y = valueSum get pub' x' y') := by
  let row := balanceRow pub x y pub' x' y'
  have scope : row.InBounds s.primaryCount s.auxCount :=
    ⟨valueSumLC_bounds s hone hp hx hy, wire_one_bounds hone,
      valueSumLC_bounds s hone hp' hx' hy'⟩
  have emitRow := Program.emit_verified s row scope
  refine ⟨emitRow.extends, emitRow.fits, emitRow.scoped, ?_, ?_⟩
  · intro _ _ _ h
    exact h.2.2.2.2.2.2
  · intro hw hs hr h
    have valid := (balanceRow_iff _ hs.one h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1).mpr h.2.2.2.2.2.2
    exact ⟨hs, (Build.rowsHold_pushRow ..).mpr ⟨hr, valid⟩, h.2.2.2.2.2.2⟩

/-- After connecting the six recovered value ports to a public tuple and a
    witness, the two ordered historical rows imply the independent balance
    clause, including its common-sum bound. -/
theorem balance_of_rows {p : Zcash.Validation.Historical.JoinSplitPlan.PublicInputs}
    {w : Statement.Witness} (get : Lookup) (hone : get one = 1)
    {pub x y pub' x' y' total : Vector Bit 64}
    (hp : ValueValid get pub) (hx : ValueValid get x) (hy : ValueValid get y)
    (hp' : ValueValid get pub') (hx' : ValueValid get x') (hy' : ValueValid get y')
    (htotal : ValueValid get total)
    (left : valueSum get pub x y = p.vpubOld.toNat + w.oldValue)
    (right : valueSum get pub' x' y' = p.vpubNew.toNat + w.newValue)
    (bound : (balanceBoundRow pub x y total).Holds get)
    (conserved : (balanceRow pub x y pub' x' y').Holds get) : Statement.Balance p w := by
  have hb := (balanceBoundRow_iff get hone hp hx hy htotal).mp bound
  have he := (balanceRow_iff get hone hp hx hy hp' hx' hy').mp conserved
  refine ⟨left.symm.trans (he.trans right), ?_⟩
  rw [← left, hb]
  exact (readAmount get total).toNat_lt

/-- `Statement.Balance` gives exactly the integer equations used to realize
    the two rows when the projected inputs are the requested public and private
    amounts. No bound is placed on either side separately beyond the statement. -/
theorem balance_witness_equations {p : Zcash.Validation.Historical.JoinSplitPlan.PublicInputs}
    {w : Statement.Witness} (hb : Statement.Balance p w) (get : Lookup)
    {pub x y pub' x' y' : Vector Bit 64}
    (left : valueSum get pub x y = p.vpubOld.toNat + w.oldValue)
    (right : valueSum get pub' x' y' = p.vpubNew.toNat + w.newValue) :
    valueSum get pub x y = (p.vpubOld + (w.old 0).note.value + (w.old 1).note.value).toNat ∧
    valueSum get pub x y = valueSum get pub' x' y' :=
  ⟨left.trans (wrapped_sum_toNat _ _ _ hb.inValueType).symm,
    left.trans (hb.conserved.trans right.symm)⟩

end Zcash.Pools.Sprout.Circuit
