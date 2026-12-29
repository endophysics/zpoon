module

public import Zcash.Pools.Sapling.Circuit.BlakeMultiEq
public import Zcash.Pools.Sapling.Circuit.GadgetBits

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.Blake

open R1CS

/-- An allocated Bellman Boolean, possibly complemented without an allocation. -/
structure Wire where
  var : Var
  inverted : Bool := false
  deriving DecidableEq

def Wire.read (get : Lookup) (w : Wire) : Bool := readBit (get w.var) ^^ w.inverted

def Wire.IsBit (get : Lookup) (w : Wire) : Prop := get w.var = bit (readBit (get w.var))

def Wire.lc (w : Wire) : LC :=
  if w.inverted then [⟨one, 1⟩, ⟨w.var, -1⟩] else [⟨w.var, 1⟩]

@[simp] theorem Wire.eval (get : Lookup) (hOne : get one = 1) (w : Wire)
    (h : w.IsBit get) : w.lc.eval get = bit (w.read get) := by
  obtain ⟨v, neg⟩ := w
  cases neg <;> cases b : readBit (get v) <;>
    simp_all [Wire.IsBit, Wire.lc, Wire.read, bit]

/-- The selected Sapling calls start with two 256-bit representations; all
    message words are wire words. Each intermediate word is entirely constant
    or entirely wired. Constant XOR may change a wire's polarity. -/
inductive UInt32Ref where
  | constant (x : BitVec 32)
  | wires (x : Vector Wire 32)
  deriving DecidableEq

def fromBits (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

@[simp] theorem fromBits_get (f : Fin n → Bool) (i : Fin n) :
    (fromBits f).getLsbD i.val = f i := by
  simp only [fromBits, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  simp [i.isLt]

private theorem bitsNat_eq_toNat (bs : List Bool) :
    bitsNat bs = (BitVec.ofBoolListLE bs).toNat := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [bitsNat, BitVec.ofBoolListLE, ih, Nat.add_comm, Nat.mul_comm]

def readWires (get : Lookup) (w : Vector Wire n) : BitVec n :=
  fromBits fun i => (w[i]).read get

@[simp] theorem readWires_get (get : Lookup) (w : Vector Wire n) (i : Fin n) :
    (readWires get w).getLsbD i.val = w[i].read get := fromBits_get _ _

def UInt32Ref.read (get : Lookup) : UInt32Ref → BitVec 32
  | .constant x => x
  | .wires w => readWires get w

def UInt32Ref.IsBitWord (get : Lookup) : UInt32Ref → Prop
  | .constant _ => True
  | .wires w => ∀ i : Fin 32, w[i].IsBit get

def weighted : List LC → LC
  | [] => []
  | x :: xs => x ++ scale 2 (weighted xs)

def wiresLC (w : Vector Wire n) : LC := weighted <| List.ofFn fun i : Fin n => w[i].lc

def UInt32Ref.lc : UInt32Ref → LC
  | .constant x => weighted <| List.ofFn fun i : Fin 32 => if x.getLsbD i.val then [⟨one, 1⟩] else []
  | .wires w => wiresLC w

private theorem eval_weighted (get : Lookup) (l : List LC) :
    (weighted l).eval get = bitsField (l.map (LC.eval get)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [weighted, bitsField, ih]

theorem eval_wiresLC (get : Lookup) (hOne : get one = 1) (w : Vector Wire n)
    (h : ∀ i : Fin n, w[i].IsBit get) :
    (wiresLC w).eval get = ((readWires get w).toNat : Fr) := by
  simp only [wiresLC, eval_weighted, List.map_ofFn, Function.comp_def, Wire.eval _ hOne _ (h _)]
  change bitsField (List.ofFn (bit ∘ fun i : Fin n => w[i].read get)) = _
  rw [← List.map_ofFn, bitsField_bits, bitsNat_eq_toNat]
  rfl

theorem UInt32Ref.eval (get : Lookup) (hOne : get one = 1) (x : UInt32Ref)
    (h : x.IsBitWord get) : x.lc.eval get = ((x.read get).toNat : Fr) := by
  cases x with
  | wires w => exact eval_wiresLC get hOne w h
  | constant x =>
    have each (i : Fin 32) :
        LC.eval get (if x.getLsbD i.val then [⟨one, 1⟩] else []) = bit (x.getLsbD i.val) := by
      cases x.getLsbD i.val <;> simp [bit, hOne]
    have read : fromBits (fun i : Fin 32 => x.getLsbD i.val) = x := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      exact fromBits_get _ ⟨i, hi⟩
    have val := congrArg BitVec.toNat read
    change (BitVec.ofBoolListLE (List.ofFn fun i : Fin 32 => x.getLsbD i.val)).toNat = x.toNat at val
    simp only [UInt32Ref.lc, UInt32Ref.read, eval_weighted, List.map_ofFn, Function.comp_def, each]
    change bitsField (List.ofFn (bit ∘ fun i : Fin 32 => x.getLsbD i.val)) = _
    rw [← List.map_ofFn, bitsField_bits, bitsNat_eq_toNat, val]

def booleanRow (v : Var) : Constraint := ⟨[⟨one, 1⟩, ⟨v, -1⟩], [⟨v, 1⟩], []⟩

theorem booleanRow_iff (get : Lookup) (hOne : get one = 1) (w : Wire) :
    (booleanRow w.var).Holds get ↔ w.IsBit get := by
  simpa [booleanRow, Constraint.Holds, hOne, sub_eq_add_neg, Wire.IsBit, eq_comm (a := get w.var)]
    using (boolean_row (x := get w.var))

def xorRow (x y z : Var) : Constraint :=
  ⟨[⟨x, 1⟩, ⟨x, 1⟩], [⟨y, 1⟩], [⟨x, 1⟩, ⟨y, 1⟩, ⟨z, -1⟩]⟩

theorem xorRow_iff (get : Lookup) (x y z : Var)
    (hx : (Wire.mk x false).IsBit get) (hy : (Wire.mk y false).IsBit get) :
    (xorRow x y z).Holds get ↔ get z = bit (readBit (get x) ^^ readBit (get y)) := by
  have ex : get x = bit (readBit (get x)) := hx
  have ey : get y = bit (readBit (get y)) := hy
  have h := xor_row (readBit (get x)) (readBit (get y)) (get z)
  rw [← ex, ← ey] at h
  simpa [xorRow, Constraint.Holds, two_mul, sub_eq_add_neg, add_assoc] using h

def allocate (n start : Nat) : Vector Wire n := Vector.ofFn fun i => ⟨.aux (start + i.val), false⟩

def truncate (w : Vector Wire n) (h : 32 ≤ n) : UInt32Ref :=
  .wires <| Vector.ofFn fun i : Fin 32 => w[i.val]'(Nat.lt_of_lt_of_le i.isLt h)

theorem read_truncate (get : Lookup) (w : Vector Wire n) (h : 32 ≤ n) :
    (truncate w h).read get = (readWires get w).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (readWires get (Vector.ofFn fun j : Fin 32 => w[j.val]'(Nat.lt_of_lt_of_le j.isLt h))).getLsbD i = _
  rw [readWires_get _ _ ⟨i, hi⟩, BitVec.getLsbD_setWidth, readWires_get _ _ ⟨i, hi.trans_le h⟩]
  simp [hi]

/-- Two and three operands are the only `addmany` arities in Spend BLAKE. -/
inductive Sum where
  | two (x y : UInt32Ref)
  | three (x y z : UInt32Ref)

def Sum.words : Sum → List UInt32Ref
  | .two x y => [x, y]
  | .three x y z => [x, y, z]

def Sum.width : Sum → Nat
  | .two .. => 33
  | .three .. => 34

theorem Sum.width_ge (s : Sum) : 32 ≤ s.width := by cases s <;> simp [Sum.width]

def Sum.value (get : Lookup) (s : Sum) : Nat := (s.words.map fun x => (x.read get).toNat).sum

def Sum.lane (s : Sum) (w : Vector Wire s.width) : Lane :=
  ⟨s.width, s.words.flatMap UInt32Ref.lc, wiresLC w⟩

theorem Sum.value_lt (get : Lookup) (s : Sum) : s.value get < 2 ^ s.width := by
  cases s with
  | two x y =>
    have := (x.read get).isLt
    have := (y.read get).isLt
    simp [Sum.value, Sum.words, Sum.width]
    omega
  | three x y z =>
    have := (x.read get).isLt
    have := (y.read get).isLt
    have := (z.read get).isLt
    simp [Sum.value, Sum.words, Sum.width]
    omega

theorem Sum.eval (get : Lookup) (hOne : get one = 1) (s : Sum)
    (inputs : ∀ x ∈ s.words, x.IsBitWord get) :
    LC.eval get (s.words.flatMap UInt32Ref.lc) = (s.value get : Fr) := by
  have localEval (l : List UInt32Ref) (h : ∀ x ∈ l, x.IsBitWord get) :
      LC.eval get (l.flatMap UInt32Ref.lc) = ((l.map fun x => (x.read get).toNat).sum : Fr) := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, eval_append, UInt32Ref.eval _ hOne _ (h _ (by simp)),
        ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]
      simp
  cases s with
  | two x y => simpa [Sum.value, Sum.words] using localEval [x, y] inputs
  | three x y z => simpa [Sum.value, Sum.words] using localEval [x, y, z] inputs

theorem Sum.bounded (get : Lookup) (hOne : get one = 1) (s : Sum) (w : Vector Wire s.width)
    (inputs : ∀ x ∈ s.words, x.IsBitWord get) (outputs : ∀ i : Fin s.width, w[i].IsBit get) :
    (s.lane w).Bounded get :=
  ⟨s.value get, (readWires get w).toNat, s.value_lt get, (readWires get w).isLt,
    s.eval get hOne inputs, eval_wiresLC get hOne w outputs⟩

theorem Sum.lane_iff (get : Lookup) (hOne : get one = 1) (s : Sum) (w : Vector Wire s.width)
    (inputs : ∀ x ∈ s.words, x.IsBitWord get) (outputs : ∀ i : Fin s.width, w[i].IsBit get) :
    (s.lane w).Equal get ↔ (readWires get w).toNat = s.value get := by
  change LC.eval get (s.words.flatMap UInt32Ref.lc) = (wiresLC w).eval get ↔ _
  rw [s.eval get hOne inputs, eval_wiresLC get hOne w outputs]
  constructor
  · intro h
    have hcap : 2 ^ s.width < Statement.jubjubQ := by
      cases s
      · exact (by decide : 2 ^ 33 < Statement.jubjubQ)
      · exact (by decide : 2 ^ 34 < Statement.jubjubQ)
    have ha := Nat.lt_trans (s.value_lt get) hcap
    have hb := Nat.lt_trans (readWires get w).isLt hcap
    simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val h.symm
  · rintro h
    rw [h]

def Sum.modular (get : Lookup) (s : Sum) : BitVec 32 := BitVec.ofNat 32 (s.value get)

theorem Sum.read_truncate (get : Lookup) (s : Sum) (w : Vector Wire s.width)
    (h : (readWires get w).toNat = s.value get) :
    (truncate w s.width_ge).read get = s.modular get := by
  rw [Blake.read_truncate]
  apply BitVec.eq_of_toNat_eq
  simp [Sum.modular, h]

def Wire.flip (w : Wire) (b : Bool) : Wire := ⟨w.var, w.inverted ^^ b⟩

@[simp] theorem Wire.read_flip (get : Lookup) (w : Wire) (b : Bool) :
    (w.flip b).read get = (w.read get ^^ b) := by
  simp [Wire.flip, Wire.read]

def UInt32Ref.rotate (x : UInt32Ref) (n : Nat) : UInt32Ref :=
  match x with
  | .constant x => .constant (x.rotateRight n)
  | .wires w => .wires <| Vector.ofFn fun i : Fin 32 =>
      w[(i.val + n) % 32]'(Nat.mod_lt _ (by decide))

@[simp] theorem UInt32Ref.read_rotate (get : Lookup) (x : UInt32Ref) (n : Nat) :
    (x.rotate n).read get = (x.read get).rotateRight n := by
  cases x with
  | constant x => rfl
  | wires w =>
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change (readWires get (Vector.ofFn _)).getLsbD i = ((readWires get w).rotateRight n).getLsbD i
    rw [readWires_get _ _ ⟨i, hi⟩, BitVec.getLsbD_rotateRight]
    have e := readWires_get get w ⟨(i + n) % 32, Nat.mod_lt _ (by decide)⟩
    simp only [Fin.getElem_fin, Vector.getElem_ofFn]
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

theorem UInt32Ref.bits_rotate (get : Lookup) (x : UInt32Ref) (n : Nat)
    (h : x.IsBitWord get) : (x.rotate n).IsBitWord get := by
  cases x with
  | constant x => trivial
  | wires w =>
    intro i
    simpa [UInt32Ref.rotate] using h ⟨(i.val + n) % 32, Nat.mod_lt _ (by decide)⟩

def xorConstant (x : Vector Wire 32) (c : BitVec 32) : UInt32Ref :=
  .wires <| Vector.ofFn fun i => x[i].flip (c.getLsbD i.val)

theorem xorConstant_read (get : Lookup) (x : Vector Wire 32) (c : BitVec 32) :
    (xorConstant x c).read get = readWires get x ^^^ c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (readWires get (Vector.ofFn _)).getLsbD i = (readWires get x ^^^ c).getLsbD i
  rw [readWires_get _ _ ⟨i, hi⟩, BitVec.getLsbD_xor, readWires_get _ _ ⟨i, hi⟩]
  simp [hi]

theorem xorConstant_bits (get : Lookup) (x : Vector Wire 32) (c : BitVec 32)
    (h : (UInt32Ref.wires x).IsBitWord get) : (xorConstant x c).IsBitWord get := by
  intro i
  simpa [xorConstant, Wire.flip, Wire.IsBit] using h i

def xorWires (x y : Vector Wire 32) (start : Nat) : Vector Wire 32 :=
  Vector.ofFn fun i => ⟨.aux (start + i.val), x[i].inverted ^^ y[i].inverted⟩

/-- Bellman's mixed-polarity branch always recurses with `Is` first. The
    operands commute semantically, but their literal A/B row order does not. -/
def xorWireRow (x y : Wire) (z : Var) : Constraint :=
  if x.inverted && !y.inverted then xorRow y.var x.var z else xorRow x.var y.var z

theorem xorWireRow_iff (get : Lookup) (x y : Wire) (z : Var)
    (hx : x.IsBit get) (hy : y.IsBit get) :
    (xorWireRow x y z).Holds get ↔ get z = bit (readBit (get x.var) ^^ readBit (get y.var)) := by
  unfold xorWireRow
  split
  · rw [xorRow_iff get _ _ _ hy hx, Bool.xor_comm (readBit (get y.var))]
  · exact xorRow_iff get _ _ _ hx hy

def xorRows (x y : Vector Wire 32) (start : Nat) : List Constraint :=
  List.ofFn fun i : Fin 32 => xorWireRow x[i] y[i] (.aux (start + i.val))

theorem xorWires_correct (get : Lookup) (x y : Vector Wire 32) (start : Nat)
    (hx : (UInt32Ref.wires x).IsBitWord get) (hy : (UInt32Ref.wires y).IsBitWord get)
    (rows : ∀ r ∈ xorRows x y start, r.Holds get) :
    (UInt32Ref.wires (xorWires x y start)).IsBitWord get ∧
      readWires get (xorWires x y start) = readWires get x ^^^ readWires get y := by
  have raw (i : Fin 32) :
      get (.aux (start + i.val)) = bit (readBit (get x[i].var) ^^ readBit (get y[i].var)) := by
    exact (xorWireRow_iff get _ _ _ (hx i) (hy i)).mp <|
      rows _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  constructor
  · intro i
    simp only [xorWires, Wire.IsBit, Fin.getElem_fin, Vector.getElem_ofFn]
    rw [raw i, readBit_bit]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [readWires_get _ _ ⟨i, hi⟩, BitVec.getLsbD_xor, readWires_get _ _ ⟨i, hi⟩,
      readWires_get _ _ ⟨i, hi⟩]
    simp only [xorWires, Wire.read, Fin.getElem_fin, Vector.getElem_ofFn]
    have e := raw ⟨i, hi⟩
    simp only [Fin.getElem_fin] at e
    rw [e, readBit_bit]
    have swap : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
    exact swap _ _ _ _

theorem Sum.modular_two (get : Lookup) (x y : UInt32Ref) :
    (Sum.two x y).modular get = x.read get + y.read get := by
  apply BitVec.eq_of_toNat_eq
  simp [Sum.modular, Sum.value, Sum.words, BitVec.toNat_add]

theorem Sum.modular_three (get : Lookup) (x y z : UInt32Ref) :
    (Sum.three x y z).modular get = x.read get + y.read get + z.read get := by
  apply BitVec.eq_of_toNat_eq
  simp [Sum.modular, Sum.value, Sum.words, BitVec.toNat_add, Nat.add_assoc, Nat.mod_add_mod]

end Zcash.Pools.Sapling.Circuit.Blake
