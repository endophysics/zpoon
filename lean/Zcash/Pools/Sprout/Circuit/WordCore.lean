module

public import Zcash.Pools.Sprout.Circuit.Wire
public import Zcash.Pools.Sapling.Circuit.BlakeWord
public import Zcash.Primitives.Sha256.Fips.Spec

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

open Zcash.Pools.Sapling (Fr)
open Zcash.Pools.Sapling.Circuit (bit bitsNat bitsField bitsField_bits)
open Zcash.Pools.Sapling.Circuit.R1CS
open Zcash.Pools.Sapling.Circuit.Blake (fromBits fromBits_get weighted eval_append eval_scale)

/-- The selected Bellman gadget permits constant, positive and negated Boolean
    expressions within the same word. Internally bit zero is least significant. -/
structure UInt32 where
  bits : Vector Bit 32

namespace Bit

/-- Read little-endian circuit bits as a fixed-width word. -/
def vectorRead (get : Lookup) (bits : Vector Bit n) : BitVec n :=
  fromBits fun i => bits[i].read get

@[simp] theorem vectorRead_get (get : Lookup) (bits : Vector Bit n) (i : Fin n) :
    (vectorRead get bits).getLsbD i.val = bits[i].read get := fromBits_get _ _

/-- Append one LC per bit, with weights 1, 2, … and no normalization. -/
def vectorLC (bits : Vector Bit n) : LC :=
  weighted (List.ofFn fun i : Fin n => bits[i].lc)

private theorem eval_weighted (get : Lookup) (l : List LC) :
    (weighted l).eval get = bitsField (l.map (LC.eval get)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [weighted, bitsField, ih]

private theorem bitsNat_eq_toNat (bs : List Bool) :
    bitsNat bs = (BitVec.ofBoolListLE bs).toNat := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [bitsNat, BitVec.ofBoolListLE, ih, Nat.add_comm, Nat.mul_comm]

theorem vectorLC_eval (get : Lookup) (hOne : get (.primary 0) = 1) (bits : Vector Bit n)
    (h : ∀ i : Fin n, bits[i].Valid get) :
    (vectorLC bits).eval get = ((vectorRead get bits).toNat : Fr) := by
  have hv : ∀ i : Fin n, bits[i].eval get = bit (bits[i].read get) := h
  simp only [vectorLC, eval_weighted, List.map_ofFn, Function.comp_def,
    Bit.eval_lc _ _ hOne, hv]
  change bitsField (List.ofFn (bit ∘ fun i : Fin n => bits[i].read get)) = _
  rw [← List.map_ofFn, bitsField_bits, bitsNat_eq_toNat]
  rfl

theorem vectorRead_agrees {s : Build} {p q : Lookup} (h : s.Agrees p q) (bits : Vector Bit n)
    (scope : ∀ i : Fin n, bits[i].InBounds s) : vectorRead p bits = vectorRead q bits := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [vectorRead_get _ _ ⟨i, hi⟩, vectorRead_get _ _ ⟨i, hi⟩]
  exact Bit.read_agrees h (scope ⟨i, hi⟩)

/-- The `Vector.ofFnM` traversal starts at bit zero and appends one result
    after every execution of the actual Bellman Boolean operation. -/
theorem ofFnM_verified {n : Nat} (f : Fin n → Program Bit)
    (room : Build → Prop) (pre : Lookup → Prop) (post : Fin n → Bit → Lookup → Prop)
    (room_mono : ∀ {s t : Build}, s.Extends t → room s → room t)
    (pre_agrees : ∀ {s p q}, room s → s.Agrees p q → pre p → pre q)
    (post_agrees : ∀ {s i b p q}, room s → b.InBounds s → s.Agrees p q → post i b p → post i b q)
    (one : ∀ i s, room s →
      ((f i).run s).1.InBounds ((f i).run s).2 ∧ Program.Verified s (f i) pre (post i))
    (s : Build) (hs : room s) :
    (∀ i : Fin n, ((Vector.ofFnM f : Program (Vector Bit n)).run s).1[i].InBounds
      ((Vector.ofFnM f : Program (Vector Bit n)).run s).2) ∧
    Program.Verified s (Vector.ofFnM f) pre (fun v g => ∀ i : Fin n, post i v[i] g) := by
  induction n generalizing s with
  | zero =>
    rw [Vector.ofFnM_zero]
    exact ⟨fun i => Fin.elim0 i, Program.Verified.pure fun _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    rw [Vector.ofFnM_succ]
    obtain ⟨bounds, pf⟩ := ih (fun i => f i.castSucc) (fun i => post i.castSucc)
      (fun hr hb ha hp => post_agrees hr hb ha hp) (fun i => one i.castSucc) s hs
    let a := ((Vector.ofFnM fun i : Fin n => f i.castSucc).run s).1
    let t := ((Vector.ofFnM fun i : Fin n => f i.castSucc).run s).2
    have ht := room_mono pf.extends hs
    obtain ⟨tailBounds, tail⟩ := one (Fin.last n) t ht
    let b := ((f (Fin.last n)).run t).1
    let u := ((f (Fin.last n)).run t).2
    have frame : ∀ p q, t.Agrees p q →
        (∀ i : Fin n, post i.castSucc a[i] p) → ∀ i : Fin n, post i.castSucc a[i] q :=
      fun _ _ ha hp i => post_agrees ht (bounds i) ha (hp i)
    refine ⟨?_, ?_⟩
    · intro i
      change (a.push b)[i].InBounds u
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [b, u] using tailBounds
      · simpa [a, u] using Bit.InBounds.mono (bounds j) tail.extends
    · apply Program.Verified.bind (pf.frame (fun _ _ ha hg => pre_agrees hs ha hg)
        |>.mono (fun _ hp => ⟨hp, hp⟩) (fun _ _ hp => And.comm.mp hp))
      apply Program.Verified.bind (tail.frame frame)
      apply Program.Verified.pure
      intro g hh i
      change post i (a.push b)[i] g
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [b] using hh.1
      · simpa [a] using hh.2 j

theorem ofFnM_shape {n : Nat} {f k : Fin n → Program Bit}
    (h : ∀ i, Program.ShapeEq (f i) (k i)) :
    Program.ShapeEq (Vector.ofFnM f) (Vector.ofFnM k) := by
  induction n with
  | zero => rw [Vector.ofFnM_zero, Vector.ofFnM_zero]; exact Program.ShapeEq.pure _
  | succ n ih =>
    rw [Vector.ofFnM_succ, Vector.ofFnM_succ]
    exact (ih fun i => h i.castSucc).bind fun _ =>
      (h (Fin.last n)).bind fun _ => Program.ShapeEq.pure _

theorem ofFnM_primaryCount {f : Fin n → Program Bit}
    (h : ∀ i s, ((f i).run s).2.primaryCount = s.primaryCount) (s : Build) :
    ((Vector.ofFnM f : Program (Vector Bit n)).run s).2.primaryCount = s.primaryCount := by
  induction n generalizing s with
  | zero => rw [Vector.ofFnM_zero]; rfl
  | succ n ih =>
    rw [Vector.ofFnM_succ]
    simp only [Program.run_bind, Program.run_pure]
    rw [h, ih (fun i => h i.castSucc)]

end Bit

namespace UInt32

def constant (v : BitVec 32) : UInt32 :=
  ⟨Vector.ofFn fun i => .literal (v.getLsbD i.val)⟩

def fromBitsBE (bits : Vector Bit 32) : UInt32 := ⟨bits.reverse⟩

def toBitsBE (w : UInt32) : Vector Bit 32 := w.bits.reverse

@[simp] theorem toBitsBE_fromBitsBE (bits : Vector Bit 32) :
    (fromBitsBE bits).toBitsBE = bits := by simp [toBitsBE, fromBitsBE]

@[simp] theorem fromBitsBE_toBitsBE (w : UInt32) : fromBitsBE w.toBitsBE = w := by
  cases w
  simp [toBitsBE, fromBitsBE]

def read (get : Lookup) (w : UInt32) : BitVec 32 := Bit.vectorRead get w.bits

def Valid (get : Lookup) (w : UInt32) : Prop := ∀ i : Fin 32, w.bits[i].Valid get

def InBounds (s : Build) (w : UInt32) : Prop := ∀ i : Fin 32, w.bits[i].InBounds s

@[simp] theorem read_get (get : Lookup) (w : UInt32) (i : Fin 32) :
    (w.read get).getLsbD i.val = w.bits[i].read get := Bit.vectorRead_get _ _ _

@[simp] theorem read_constant (get : Lookup) (v : BitVec 32) : (constant v).read get = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [read_get _ _ ⟨i, hi⟩]
  simp [constant, Bit.read, BitVec.getLsbD_eq_getElem hi]

@[simp] theorem valid_constant (get : Lookup) (v : BitVec 32) : (constant v).Valid get := by
  intro i
  simp [constant, Bit.Valid, Bit.eval, Bit.read]

@[simp] theorem inBounds_constant (s : Build) (v : BitVec 32) : (constant v).InBounds s := by
  intro i
  simp [constant, Bit.InBounds]

@[simp] theorem read_fromBitsBE (get : Lookup) (bits : Vector Bit 32) (i : Fin 32) :
    ((fromBitsBE bits).read get).getLsbD i.val = bits[31 - i.val].read get := by
  rw [read_get _ _ i]
  simp [fromBitsBE, Vector.getElem_reverse]

@[simp] theorem read_toBitsBE (get : Lookup) (w : UInt32) (i : Fin 32) :
    w.toBitsBE[i].read get = (w.read get).getLsbD (31 - i.val) := by
  rw [read_get _ _ ⟨31 - i.val, by omega⟩]
  simp [toBitsBE, Vector.getElem_reverse]

theorem valid_fromBitsBE (get : Lookup) (bits : Vector Bit 32)
    (h : ∀ i : Fin 32, bits[i].Valid get) : (fromBitsBE bits).Valid get := by
  intro i
  simpa [fromBitsBE, Vector.getElem_reverse] using h ⟨31 - i.val, by omega⟩

theorem inBounds_fromBitsBE (s : Build) (bits : Vector Bit 32)
    (h : ∀ i : Fin 32, bits[i].InBounds s) : (fromBitsBE bits).InBounds s := by
  intro i
  simpa [fromBitsBE, Vector.getElem_reverse] using h ⟨31 - i.val, by omega⟩

theorem valid_toBitsBE (get : Lookup) (w : UInt32) (h : w.Valid get) (i : Fin 32) :
    w.toBitsBE[i].Valid get := by
  simpa [toBitsBE, Vector.getElem_reverse] using h ⟨31 - i.val, by omega⟩

theorem inBounds_toBitsBE (s : Build) (w : UInt32) (h : w.InBounds s) (i : Fin 32) :
    w.toBitsBE[i].InBounds s := by
  simpa [toBitsBE, Vector.getElem_reverse] using h ⟨31 - i.val, by omega⟩

def rotr (w : UInt32) (n : Nat) : UInt32 :=
  ⟨Vector.ofFn fun i => w.bits[(i.val + n) % 32]'(Nat.mod_lt _ (by decide))⟩

def shr (w : UInt32) (n : Nat) : UInt32 :=
  ⟨Vector.ofFn fun i => if h : i.val + n % 32 < 32 then w.bits[i.val + n % 32] else .literal false⟩

@[simp] theorem read_rotr (get : Lookup) (w : UInt32) (n : Nat) :
    (w.rotr n).read get = (w.read get).rotateRight n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [read_get _ _ ⟨i, hi⟩, BitVec.getLsbD_rotateRight]
  have e := read_get get w ⟨(i + n) % 32, Nat.mod_lt _ (by decide)⟩
  simp only [rotr, Fin.getElem_fin, Vector.getElem_ofFn]
  simp only [Fin.getElem_fin] at e
  rw [← e]
  have hn : n % 32 < 32 := Nat.mod_lt _ (by decide)
  have hmod : (i + n) % 32 = (i + n % 32) % 32 := by omega
  rw [hmod]
  split
  · congr 1
    omega
  · simp only [hi, decide_true, Bool.true_and]
    congr 1
    omega

@[simp] theorem read_shr (get : Lookup) (w : UInt32) (n : Nat) :
    (w.shr n).read get = w.read get >>> (n % 32) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [read_get _ _ ⟨i, hi⟩, BitVec.getLsbD_ushiftRight]
  simp only [shr, Fin.getElem_fin, Vector.getElem_ofFn]
  split
  · simpa only [Nat.add_comm, Fin.getElem_fin] using (read_get get w ⟨i + n % 32, ‹_›⟩).symm
  · simp [Bit.read, BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ (n % 32) + i)]

@[simp] theorem valid_rotr (get : Lookup) (w : UInt32) (n : Nat) (h : w.Valid get) :
    (w.rotr n).Valid get := by
  intro i
  simpa [rotr] using h ⟨_, Nat.mod_lt (i.val + n) (by decide)⟩

@[simp] theorem inBounds_rotr (s : Build) (w : UInt32) (n : Nat) (h : w.InBounds s) :
    (w.rotr n).InBounds s := by
  intro i
  simpa [rotr] using h ⟨_, Nat.mod_lt (i.val + n) (by decide)⟩

@[simp] theorem valid_shr (get : Lookup) (w : UInt32) (n : Nat) (h : w.Valid get) :
    (w.shr n).Valid get := by
  intro i
  simp only [shr, Fin.getElem_fin, Vector.getElem_ofFn]
  split
  · exact h ⟨_, ‹_›⟩
  · simp [Bit.Valid, Bit.read, Bit.eval]

@[simp] theorem inBounds_shr (s : Build) (w : UInt32) (n : Nat) (h : w.InBounds s) :
    (w.shr n).InBounds s := by
  intro i
  simp only [shr, Fin.getElem_fin, Vector.getElem_ofFn]
  split
  · exact h ⟨_, ‹_›⟩
  · simp [Bit.InBounds]

theorem inBounds_mono {s t : Build} {w : UInt32} (h : w.InBounds s) (he : s.Extends t) :
    w.InBounds t := fun i => Bit.InBounds.mono (h i) he

theorem read_agrees {s : Build} {p q : Lookup} (h : s.Agrees p q) {w : UInt32}
    (hw : w.InBounds s) : w.read p = w.read q := Bit.vectorRead_agrees h _ hw

theorem valid_agrees {s : Build} {p q : Lookup} (h : s.Agrees p q) {w : UInt32}
    (hw : w.InBounds s) (hp : w.Valid p) : w.Valid q :=
  fun i => (Bit.valid_agrees h (hw i)).mp (hp i)

end UInt32
end Zcash.Pools.Sprout.Circuit
