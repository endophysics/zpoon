module

public import Zcash.Pools.Sapling.Circuit.R1CS
public import Zcash.Pools.Sapling.Circuit.GadgetEdwards

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.GadgetRows

open Statement Statement.Jubjub R1CS

abbrev one : Var := .primary 0
abbrev term (v : Var) (c : Fr := 1) : Term := ⟨v, c⟩
abbrev wire (v : Var) : LC := [term v]

/-- The order of constraints and terms is retained by these constructors. -/
def Holds (σ : Var → Fr) (rows : List Constraint) : Prop := ∀ row ∈ rows, row.Holds σ

@[simp] theorem eval_nil (σ : Var → Fr) : LC.eval σ [] = 0 := rfl

@[simp] theorem holds_nil (σ : Var → Fr) : Holds σ [] := by simp [Holds]

@[simp] theorem holds_cons (σ : Var → Fr) (r : Constraint) (rs : List Constraint) :
    Holds σ (r :: rs) ↔ r.Holds σ ∧ Holds σ rs := by simp [Holds, forall_eq_or_imp]

@[simp] theorem holds_single (σ : Var → Fr) (r : Constraint) : Holds σ [r] ↔ r.Holds σ := by simp

structure XY where
  x : Var
  y : Var

/-- Total projection canonicalizes the point representation; on-curve status
    is derived separately from the rows rather than assumed by this map. -/
def XY.read (w : XY) (σ : Var → Fr) : Point := Coordinates.point (σ w.x).val (σ w.y).val

@[simp] theorem XY.read_x (w : XY) (σ : Var → Fr) : toField (w.read σ).u = σ w.x := by
  simp [XY.read]

@[simp] theorem XY.read_y (w : XY) (σ : Var → Fr) : toField (w.read σ).v = σ w.y := by
  simp [XY.read]

theorem XY.matches (w : XY) (σ : Var → Fr) (p : Affine) (hx : p.x = σ w.x) (hy : p.y = σ w.y) :
    w.read σ = (ofAffine p).val := by
  simp only [XY.read, ofAffine, hx, hy]

def boolean (x : Var) : Constraint := ⟨[term one, term x (-1)], wire x, []⟩

def conditionalBoolean (stop x : Var) : Constraint :=
  ⟨[term one, term stop (-1), term x (-1)], wire x, []⟩

def nonzero (x inv : Var) : Constraint := ⟨wire x, wire inv, wire one⟩

def inputize (primary x : Var) : Constraint := ⟨wire primary, wire one, wire x⟩

def interpret (p : XY) (u2 v2 uv : Var) : List Constraint := [
  ⟨wire p.x, wire p.x, wire u2⟩,
  ⟨wire p.y, wire p.y, wire v2⟩,
  ⟨wire u2, wire v2, wire uv⟩,
  ⟨[term u2 (-1), term v2], wire one, [term one, term uv d]⟩]

def add (p q out : XY) (U A B C : Var) : List Constraint := [
  ⟨[term p.x, term p.y], [term q.x, term q.y], wire U⟩,
  ⟨wire q.y, wire p.x, wire A⟩,
  ⟨wire q.x, wire p.y, wire B⟩,
  ⟨[term A d], wire B, wire C⟩,
  ⟨[term one, term C], wire out.x, [term A, term B]⟩,
  ⟨[term one, term C (-1)], wire out.y, [term U, term A (-1), term B (-1)]⟩]

def double (p out : XY) (T A C : Var) : List Constraint := [
  ⟨[term p.x, term p.y], [term p.x, term p.y], wire T⟩,
  ⟨wire p.x, wire p.y, wire A⟩,
  ⟨[term A d], wire A, wire C⟩,
  ⟨[term one, term C], wire out.x, [term A, term A]⟩,
  ⟨[term one, term C (-1)], wire out.y, [term T, term A (-1), term A (-1)]⟩]

/-- Variable-base multiplication consumes Bellman Boolean expressions.
    `Not` changes both the selection and the complementary expression. -/
def select (p out : XY) (b : Var) (inverted : Bool := false) : List Constraint :=
  let choose := if inverted then [term one, term b (-1)] else wire b
  let complement := if inverted then [term out.y, term b (-1)] else [term out.y, term one (-1), term b]
  [⟨wire p.x, choose, wire out.x⟩, ⟨wire p.y, choose, complement⟩]

def readSelect (σ : Var → Fr) (inverted : Var → Bool) (b : Var) : Bool :=
  if inverted b then !readBit (σ b) else readBit (σ b)

def reverse (a b : Var) (out : XY) (s : Var) : List Constraint := [
  ⟨[term a, term b (-1)], wire s, [term a, term out.x (-1)]⟩,
  ⟨[term b, term a (-1)], wire s, [term b, term out.y (-1)]⟩]

/-- The input bit expressions here are all non-negated allocated bits. -/
def packLC (xs : List Var) (coeff : Fr := 1) : LC :=
  match xs with
  | [] => []
  | x :: rest => term x coeff :: packLC rest (coeff * 2)

def unpack (x : Var) (xs : List Var) : Constraint := ⟨[], [], packLC xs ++ [term x (-1)]⟩

def root (root anchor : Var) (xs : List Var) : Constraint :=
  ⟨[term root, term anchor (-1)], packLC xs, []⟩

theorem eval_packLC (σ : Var → Fr) (xs : List Var) (c : Fr) :
    (packLC xs c).eval σ = c * bitsField (xs.map σ) := by
  induction xs generalizing c with
  | nil => simp [packLC, bitsField]
  | cons x rest ih =>
    simp only [packLC, LC.eval_cons, List.map_cons, bitsField, ih, mul_add, mul_assoc]

theorem eval_append (σ : Var → Fr) (xs ys : LC) : (xs ++ ys).eval σ = xs.eval σ + ys.eval σ := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, LC.eval_cons, ih, add_assoc]

theorem unpack_holds (σ : Var → Fr) (x : Var) (xs : List Var)
    (hbits : ∀ b ∈ xs, (1 - σ b) * σ b = 0) :
    (unpack x xs).Holds σ ↔ σ x = (bitsNat (xs.map (readBit ∘ σ)) : Fr) := by
  have hb : ∀ b ∈ xs.map σ, (1 - b) * b = 0 := by
    intro b mem
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem
    exact hbits v hv
  have e := unpack_rows (x := σ x) hb
  simpa only [unpack, Constraint.Holds, eval_append, eval_packLC, LC.eval_cons, eval_nil,
    one_mul, neg_mul, add_zero, sub_eq_add_neg, List.map_map] using e

theorem boolean_holds (σ : Var → Fr) (h1 : σ one = 1) (x : Var) :
    (boolean x).Holds σ ↔ bit (readBit (σ x)) = σ x := by
  simpa [boolean, Constraint.Holds, h1, sub_eq_add_neg] using (boolean_row (x := σ x))

theorem conditional_boolean_holds (σ : Var → Fr) (h1 : σ one = 1) (stop x : Var)
    (hs : bit (readBit (σ stop)) = σ stop) :
    (conditionalBoolean stop x).Holds σ ↔
      bit (readBit (σ x)) = σ x ∧ (readBit (σ stop) = true → readBit (σ x) = false) := by
  rw [← conditional_boolean_row]
  simp only [conditionalBoolean, Constraint.Holds, LC.eval_cons, eval_nil, h1, one_mul, neg_mul,
    add_zero, hs, sub_eq_add_neg, add_assoc]

theorem interpret_holds (σ : Var → Fr) (h1 : σ one = 1) (w : XY) (u2 v2 uv : Var) :
    Holds σ (interpret w u2 v2 uv) ↔ EdwardsGadget.Interpret (σ w.x) (σ w.y) (σ u2) (σ v2) (σ uv) := by
  simp [interpret, EdwardsGadget.Interpret, Constraint.Holds, h1]

theorem interpreted_point (σ : Var → Fr) (h1 : σ one = 1) {w : XY} {u2 v2 uv : Var}
    (h : Holds σ (interpret w u2 v2 uv)) : (w.read σ).WellFormed := by
  obtain ⟨p, hx, hy⟩ := (EdwardsGadget.interpret_iff _ _).mp
    ⟨_, _, _, (interpret_holds σ h1 ..).mp h⟩
  rw [w.matches σ p hx hy]
  exact (ofAffine p).property

theorem add_holds (σ : Var → Fr) (h1 : σ one = 1) (p q out : XY) (U A B C : Var)
    (a b : Affine) (ax : a.x = σ p.x) (ay : a.y = σ p.y) (bx : b.x = σ q.x) (byy : b.y = σ q.y) :
    Holds σ (add p q out U A B C) ↔ EdwardsGadget.Add a b (σ U) (σ A) (σ B) (σ C) (σ out.x) (σ out.y) := by
  simp [add, EdwardsGadget.Add, Constraint.Holds, h1, ax, ay, bx, byy, sub_eq_add_neg, add_assoc]

theorem double_holds (σ : Var → Fr) (h1 : σ one = 1) (p out : XY) (T A C : Var)
    (a : Affine) (ax : a.x = σ p.x) (ay : a.y = σ p.y) :
    Holds σ (double p out T A C) ↔ EdwardsGadget.Double a (σ T) (σ A) (σ C) (σ out.x) (σ out.y) := by
  simp [double, EdwardsGadget.Double, Constraint.Holds, h1, ax, ay, sub_eq_add_neg, add_assoc]

theorem select_holds (σ : Var → Fr) (h1 : σ one = 1) (p out : XY) (b : Var)
    (a : Affine) (ax : a.x = σ p.x) (ay : a.y = σ p.y)
    (hb : bit (readBit (σ b)) = σ b) (inverted : Var → Bool) :
    Holds σ (select p out b (inverted b)) ↔
      σ out.x = (if readSelect σ inverted b then a else 0).x ∧
        σ out.y = (if readSelect σ inverted b then a else 0).y := by
  rw [← EdwardsGadget.select_rows]
  cases hinv : inverted b
  · simp [select, readSelect, hinv, Constraint.Holds, h1, ax, ay, hb, sub_eq_add_neg, neg_add_rev, add_comm]
  · have e : bit (!readBit (σ b)) = 1 - σ b := by
      cases br : readBit (σ b) <;> simp [br, bit] at hb ⊢ <;> rw [← hb] <;> simp
    simp [select, readSelect, hinv, Constraint.Holds, h1, ax, ay, e, sub_eq_add_neg]

theorem inputize_holds (σ : Var → Fr) (h1 : σ one = 1) (p x : Var) :
    (inputize p x).Holds σ ↔ σ p = σ x := by
  simp [inputize, Constraint.Holds, h1]

theorem nonzero_holds (σ : Var → Fr) (h1 : σ one = 1) (x inv : Var) :
    (nonzero x inv).Holds σ ↔ σ x * σ inv = 1 := by
  simp [nonzero, Constraint.Holds, h1]

theorem reversed (σ : Var → Fr) (h : Holds σ (reverse a b out s))
    (hb : bit (readBit (σ s)) = σ s) :
    σ out.x = (if readBit (σ s) then σ b else σ a) ∧
      σ out.y = (if readBit (σ s) then σ a else σ b) := by
  apply (reverse_rows (readBit (σ s))).mp
  simpa [reverse, Constraint.Holds, sub_eq_add_neg, hb] using h

end Zcash.Pools.Sapling.Circuit.GadgetRows
