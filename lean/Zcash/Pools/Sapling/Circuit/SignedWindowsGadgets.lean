module

public import Zcash.Pools.Sapling.Circuit.SignedWindowsRows
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.SignedWindows

open Statement Statement.Jubjub R1CS GadgetRows MontgomeryGadget
open Zcash.Primitives.Pedersen

@[simp] theorem eval_scaledLC (σ : Var → Fr) (c : Fr) (xs : LC) :
    (scaledLC c xs).eval σ = c * xs.eval σ := by
  induction xs with
  | nil => simp [scaledLC]
  | cons x xs ih =>
    simp only [scaledLC, List.map_cons, LC.eval_cons] at ih ⊢
    rw [ih]
    ring

@[simp] theorem eval_negativeLC (σ : Var → Fr) (xs : LC) :
    (negativeLC xs).eval σ = -xs.eval σ := by
  induction xs with
  | nil => simp [negativeLC]
  | cons x xs ih =>
    simp only [negativeLC, List.map_cons, LC.eval_cons, neg_mul, neg_add] at ih ⊢
    rw [ih]

@[simp] theorem eval_ofXY (σ : Var → Fr) (out : XY) :
    (PointLC.ofXY out).eval σ = ⟨σ out.x, σ out.y⟩ := by
  simp [PointLC.ofXY, PointLC.eval]

/-- Little-endian magnitude-table index, independently of the sign. -/
def windowIndex (a b : Bool) : Fin 4 :=
  if b then (if a then 3 else 2) else (if a then 1 else 0)

def signedEntry (table : Fin 4 → Coord) (a b sign : Bool) : Coord :=
  let p := table (windowIndex a b)
  ⟨p.x, if sign then -p.y else p.y⟩

private theorem eval_windowY (σ : Var → Fr) (h1 : σ one = 1) (a b ab : Port)
    (ha : a.Boolean σ) (hb : b.Boolean σ) (hab : ab.Boolean σ) (t0 t1 t2 t3 : Fr) :
    (windowY a b ab t0 t1 t2 t3).eval σ =
      window2 t0 t1 t2 t3 (bit (a.read σ)) (bit (b.read σ)) (bit (ab.read σ)) := by
  simp only [windowY, eval_append, Selector.eval _ _ h1 _ ha, Selector.eval _ _ h1 _ hb,
    Selector.eval _ _ h1 _ hab, LC.eval_cons, eval_nil, h1, mul_one, add_zero, window2]
  ring

/-- To satisfy the lookup, fill the optional conjunction slot (if allocated)
    and the signed y slot. There is no x slot to fill. -/
theorem lookup_values_iff (σ : Var → Fr) (h1 : σ one = 1) (table : Fin 4 → Coord)
    (a b sign : Port) (aux : Nat) (ha : a.Boolean σ) (hb : b.Boolean σ) (hs : sign.Boolean σ) :
    Holds σ (lookup table a b sign aux).rows ↔
      Holds σ (lookupAnd a b (.aux (aux + 1))).2 ∧
      σ (.aux aux) = (signedEntry table (a.read σ) (b.read σ) (sign.read σ)).y := by
  let ab := (lookupAnd a b (.aux (aux + 1))).1
  let pre := (lookupAnd a b (.aux (aux + 1))).2
  let y := windowY a b ab (table 0).y (table 1).y (table 2).y (table 3).y
  change Holds σ (pre ++ [⟨y ++ y, sign.lc 1, y ++ [term (.aux aux) (-1)]⟩]) ↔ _
  rw [holds_append, holds_single]
  refine and_congr_right fun hp => ?_
  obtain ⟨hab, hread⟩ := lookupAnd_reads a b (.aux (aux + 1)) σ ha hb hp
  change ab.Boolean σ at hab
  change ab.read σ = _ at hread
  have hy : y.eval σ = (table (windowIndex (a.read σ) (b.read σ))).y := by
    dsimp only [y]
    rw [eval_windowY σ h1 _ _ _ ha hb hab, hread, window2_eq]
    cases a.read σ <;> cases b.read σ <;> rfl
  simp only [Constraint.Holds, eval_append, Selector.eval _ _ h1 _ hs, one_mul, LC.eval_cons,
    eval_nil, neg_one_mul, add_zero, signedEntry, hy, ← sub_eq_add_neg, signed_y_row]

/-- The nonallocated x result and the allocated signed y result recover the
    specified table image. The condition also suffices for the actual rows. -/
theorem lookup_iff (σ : Var → Fr) (h1 : σ one = 1) (table : Fin 4 → Coord)
    (a b sign : Port) (aux : Nat) (ha : a.Boolean σ) (hb : b.Boolean σ) (hs : sign.Boolean σ) :
    Holds σ (lookup table a b sign aux).rows ↔
      Holds σ (lookupAnd a b (.aux (aux + 1))).2 ∧
      (lookup table a b sign aux).out.eval σ = signedEntry table (a.read σ) (b.read σ) (sign.read σ) := by
  rw [lookup_values_iff σ h1 table a b sign aux ha hb hs]
  refine and_congr_right fun hp => ?_
  let ab := (lookupAnd a b (.aux (aux + 1))).1
  obtain ⟨hab, hread⟩ := lookupAnd_reads a b (.aux (aux + 1)) σ ha hb hp
  change ab.read σ = _ at hread
  have hx : (windowLC a b ab (table 0).x (table 1).x (table 2).x (table 3).x).eval σ =
      (table (windowIndex (a.read σ) (b.read σ))).x := by
    rw [eval_windowLC σ h1 _ _ _ ha hb hab, hread, window2_eq]
    cases a.read σ <;> cases b.read σ <;> rfl
  change σ (.aux aux) = _ ↔
    Coord.mk ((windowLC a b ab (table 0).x (table 1).x (table 2).x (table 3).x).eval σ)
      ((wire (.aux aux)).eval σ) = _
  rw [hx]
  simp [signedEntry]

/-- The optional extra witness is the product of the magnitude ports. -/
theorem lookupAnd_wire_iff (σ : Var → Fr) (a b pre : Var) :
    Holds σ (lookupAnd (.wire a) (.wire b) pre).2 ↔ σ pre = σ a * σ b := by
  simp [lookupAnd, Constraint.Holds, eq_comm]

theorem addRows_iff (σ : Var → Fr) (h1 : σ one = 1) (a b : PointLC) (lambda : Var) (out : XY) :
    Holds σ (addRows a b lambda out) ↔
      Addition (a.eval σ) (b.eval σ) (σ lambda) ((PointLC.ofXY out).eval σ) := by
  simp [addRows, Addition, PointLC.eval, PointLC.ofXY, Constraint.Holds, eval_append,
    sub_eq_add_neg, h1, add_assoc]

theorem conversionRows_iff (σ : Var → Fr) (h1 : σ one = 1) (p : PointLC) (out : XY) :
    Holds σ (conversionRows p out) ↔ Conversion (p.eval σ) (σ out.x) (σ out.y) := by
  simp [conversionRows, Conversion, PointLC.eval, Constraint.Holds, eval_append, sub_eq_add_neg, h1]

theorem windowTable_entry (base : Affine) (a b : Bool) :
    (windowTable base)[(windowIndex a b).val] = image (signedDigit a b false • base) := by
  have h2 : (2 : Int) • base = base + base := two_zsmul _
  have h3 : (3 : Int) • base = base + base + base := by
    rw [show (3 : Int) = 2 + 1 from rfl, add_zsmul, h2, one_zsmul]
  have h4 : (4 : Int) • base = (base + base) + (base + base) := by
    rw [show (4 : Int) = 2 + 2 from rfl, add_zsmul, h2]
  cases a <;> cases b
  · change image base = image ((1 : Int) • base)
    rw [one_zsmul]
  · change image (base + base + base) = image ((3 : Int) • base)
    rw [h3]
  · change image (base + base) = image ((2 : Int) • base)
    rw [h2]
  · change image ((base + base) + (base + base)) = image ((4 : Int) • base)
    rw [h4]

theorem signedEntry_windowTable (base : Affine) (a b sign : Bool) :
    signedEntry (fun i => (windowTable base)[i.val]) a b sign = image (signedDigit a b sign • base) := by
  have hneg : signedDigit a b true = -signedDigit a b false := by cases a <;> cases b <;> decide
  cases sign with
  | false => simp [signedEntry, windowTable_entry]
  | true => rw [hneg, neg_zsmul, image_neg]; simp [signedEntry, windowTable_entry]

theorem nextBase_eq (base : Affine) : nextBase base = (16 : Int) • base := by
  simp only [nextBase, ← two_zsmul, smul_smul]
  rfl

private theorem windowAt_layout (base : Affine) (ports : Nat → Port) (chunk aux : Nat) :
    (windowAt base ports chunk aux).rows.length + aux = (windowAt base ports chunk aux).next := by
  simp only [windowAt, lookup, List.length_append, List.length_singleton]
  omega

private theorem compileTail_layout (ports : Nat → Port) (n : Nat) (base : Affine)
    (chunk aux : Nat) (acc : PointLC) :
    let t := compileTail ports n base chunk aux acc
    t.rows.length + aux = t.next ∧ t.out = adjacentPair (t.next - 2) := by
  induction n generalizing base chunk aux acc with
  | zero => simp [compileTail, conversionRows, Nat.add_comm]
  | succ n ih =>
    let w := windowAt base ports chunk aux
    let out := adjacentPair (w.next + 1)
    let t := compileTail ports n (nextBase base) (chunk + 1) (w.next + 3) (.ofXY out)
    have hw : w.rows.length + aux = w.next := windowAt_layout base ports chunk aux
    obtain ⟨ht, ho⟩ := ih (nextBase base) (chunk + 1) (w.next + 3) (.ofXY out)
    refine ⟨?_, ho⟩
    change (w.rows ++ addRows w.out acc (.aux w.next) out ++ t.rows).length + aux = t.next
    simp only [List.length_append, addRows, List.length_cons, List.length_nil]
    change t.rows.length + (w.next + 3) = t.next at ht
    omega

/-- Each row consumes one contiguous auxiliary slot, including constant
    windows. u and v are the final two slots. -/
theorem compile_layout (base : Affine) (ports : Nat → Port) (first len aux : Nat) :
    let c := compile base ports first len aux
    c.rows.length + aux = c.next ∧ c.out = adjacentPair (c.next - 2) := by
  let w := windowAt base ports first aux
  let t := compileTail ports (len - 1) (nextBase base) (first + 1) w.next w.out
  have hw : w.rows.length + aux = w.next := windowAt_layout base ports first aux
  obtain ⟨ht, ho⟩ := compileTail_layout ports (len - 1) (nextBase base) (first + 1) w.next w.out
  refine ⟨?_, ho⟩
  change (w.rows ++ t.rows).length + aux = t.next
  simp only [List.length_append]
  change t.rows.length + w.next = t.next at ht
  omega

end Zcash.Pools.Sapling.Circuit.SignedWindows
