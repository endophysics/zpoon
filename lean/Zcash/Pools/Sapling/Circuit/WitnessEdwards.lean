module

public import Zcash.Pools.Sapling.Circuit.WitnessPatch
public import Zcash.Pools.Sapling.Circuit.OutputRows
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessEdwards

open Statement Statement.Jubjub R1CS GadgetRows WitnessPatch

/-- The allocated products for the four on-curve interpretation rows. -/
def interpretValues (p : Affine) : Array Fr := #[p.x * p.x, p.y * p.y, (p.x * p.x) * (p.y * p.y)]

/-- The SDK's multiplication intermediates followed by the complete Edwards
    sum (defined on the entire represented group, including torsion points). -/
def addValues (p q : Affine) : Array Fr :=
  let U := (p.x + p.y) * (q.x + q.y)
  let A := q.y * p.x
  let B := q.x * p.y
  let z := p + q
  #[U, A, B, (d * A) * B, z.x, z.y]

/-- The same row trace computed from two coordinate ports. When the input
    points are on the curve, completeness of the Edwards law makes both
    denominators nonzero, including when a point is the identity. -/
def addFromPorts (σ : Var → Fr) (p q : XY) : Array Fr :=
  let U := (σ p.x + σ p.y) * (σ q.x + σ q.y)
  let A := σ q.y * σ p.x
  let B := σ q.x * σ p.y
  let C := (d * A) * B
  #[U, A, B, C, (A+B)/(1+C), (U-A-B)/(1-C)]

@[simp] theorem addFromPorts_size (σ : Var → Fr) (p q : XY) : (addFromPorts σ p q).size = 6 := rfl

def doubleValues (p : Affine) : Array Fr :=
  let T := (p.x + p.y) * (p.x + p.y)
  let A := p.x * p.y
  let z := p + p
  #[T, A, (d * A) * A, z.x, z.y]

def pointValues (p : Affine) : Array Fr := #[p.x, p.y]

@[simp] theorem addValues_size (p q : Affine) : (addValues p q).size = 6 := rfl
@[simp] theorem doubleValues_size (p : Affine) : (doubleValues p).size = 5 := rfl
@[simp] theorem pointValues_size (p : Affine) : (pointValues p).size = 2 := rfl

theorem interpretation_rows (σ : Var → Fr) (h1 : σ one = 1) (w : XY) (p : Affine)
    (idx : Nat) (hw : Reads σ w p)
    (h₀ : σ (.aux idx) = p.x * p.x)
    (h₁ : σ (.aux (idx+1)) = p.y * p.y)
    (h₂ : σ (.aux (idx+2)) = (p.x * p.x) * (p.y * p.y)) :
    Holds σ (interpret w (.aux idx) (.aux (idx+1)) (.aux (idx+2))) := by
  apply (interpret_holds σ h1 ..).mpr
  rw [hw.1, hw.2, h₀, h₁, h₂]
  refine ⟨rfl, rfl, rfl, ?_⟩
  linear_combination p.curve

theorem add_forward (p q : Affine) :
    EdwardsGadget.Add p q ((addValues p q)[0]'(by simp)) ((addValues p q)[1]'(by simp))
      ((addValues p q)[2]'(by simp)) ((addValues p q)[3]'(by simp))
      ((addValues p q)[4]'(by simp)) ((addValues p q)[5]'(by simp)) := by
  obtain ⟨U, A, B, C, h⟩ := (EdwardsGadget.add_iff p q (p+q).x (p+q).y).mpr ⟨rfl, rfl⟩
  rcases h with ⟨rfl, rfl, rfl, rfl, hx, hy⟩
  exact ⟨rfl, rfl, rfl, rfl, hx, hy⟩

theorem addFromPorts_eq (σ : Var → Fr) (w z : XY) (p q : Affine)
    (hp : Reads σ w p) (hq : Reads σ z q) : addFromPorts σ w z = addValues p q := by
  obtain ⟨hp', hm'⟩ := Edwards.addDenominators sqrtMinusOne sqrtMinusOne_sq d_nonsquare p q
  let A := q.y * p.x
  let B := q.x * p.y
  let U := (p.x + p.y) * (q.x + q.y)
  let C := (d * A) * B
  have hc : C = d*p.x*q.x*p.y*q.y := by dsimp [C,A,B]; ring
  obtain ⟨u, a, b, c, h⟩ := (EdwardsGadget.add_iff p q (p+q).x (p+q).y).mpr ⟨rfl,rfl⟩
  rcases h with ⟨rfl,rfl,rfl,rfl,hx,hy⟩
  have x : (A+B)/(1+C) = (p+q).x := by
    symm
    rw [eq_div_iff (by rw [hc]; exact hp'), mul_comm]
    exact hx
  have y : (U-A-B)/(1-C) = (p+q).y := by
    symm
    rw [eq_div_iff (by rw [hc]; exact hm'), mul_comm]
    exact hy
  unfold addFromPorts
  rw [hp.1, hp.2, hq.1, hq.2]
  change #[U, A, B, C, (A+B)/(1+C), (U-A-B)/(1-C)] = _
  rw [x,y]
  rfl

theorem double_forward (p : Affine) :
    EdwardsGadget.Double p ((doubleValues p)[0]'(by simp)) ((doubleValues p)[1]'(by simp))
      ((doubleValues p)[2]'(by simp)) ((doubleValues p)[3]'(by simp)) ((doubleValues p)[4]'(by simp)) := by
  obtain ⟨T, A, C, h⟩ := (EdwardsGadget.double_iff p (p+p).x (p+p).y).mpr ⟨rfl, rfl⟩
  rcases h with ⟨rfl, rfl, rfl, hx, hy⟩
  exact ⟨rfl, rfl, rfl, hx, hy⟩

/-- Value of a constant-offset slot, without reducing the ambient valuation. -/
theorem overlay_at (σ : Var → Fr) (idx : Nat) (values : Array Fr) (k : Nat) (h : k < values.size) :
    overlay σ idx values (.aux (idx+k)) = values[k] := by
  rw [overlay_aux_inside _ _ _ (by omega) (by omega)]
  simp

theorem reads_preserved (σ : Var → Fr) (idx : Nat) (values : Array Fr) {w : XY} {p : Affine}
    (hx : Before idx w.x) (hy : Before idx w.y) (h : Reads σ w p) :
    Reads (overlay σ idx values) w p :=
  ⟨(overlay_before _ _ _ hx).trans h.1, (overlay_before _ _ _ hy).trans h.2⟩

theorem point_writes (σ : Var → Fr) (idx : Nat) (p : Affine) :
    Reads (overlay σ idx (pointValues p)) (adjacentPair idx) p := by
  exact ⟨overlay_at σ idx (pointValues p) 0 (by simp),
    overlay_at σ idx (pointValues p) 1 (by simp)⟩

theorem add_writes (σ : Var → Fr) (idx : Nat) (p q : Affine) :
    Reads (overlay σ idx (addValues p q)) (adjacentPair (idx+4)) (p+q) := by
  exact ⟨overlay_at σ idx (addValues p q) 4 (by simp),
    overlay_at σ idx (addValues p q) 5 (by simp)⟩

theorem double_writes (σ : Var → Fr) (idx : Nat) (p : Affine) :
    Reads (overlay σ idx (doubleValues p)) (adjacentPair (idx+3)) (p+p) := by
  exact ⟨overlay_at σ idx (doubleValues p) 3 (by simp),
    overlay_at σ idx (doubleValues p) 4 (by simp)⟩

theorem add_rows (σ : Var → Fr) (idx : Nat) (left right : XY) (p q : Affine)
    (h1 : σ one = 1) (hl : Reads σ left p) (hr : Reads σ right q)
    (lx : Before idx left.x) (ly : Before idx left.y)
    (rx : Before idx right.x) (ry : Before idx right.y) :
    Holds (overlay σ idx (addValues p q))
      (add left right (adjacentPair (idx+4)) (.aux idx) (.aux (idx+1)) (.aux (idx+2)) (.aux (idx+3))) := by
  let τ := overlay σ idx (addValues p q)
  have hp := reads_preserved σ idx (addValues p q) lx ly hl
  have hq := reads_preserved σ idx (addValues p q) rx ry hr
  have h := add_forward p q
  have hz : Reads τ (adjacentPair (idx+4)) (p+q) := add_writes σ idx p q
  apply (add_holds τ h1 _ _ _ _ _ _ _ p q hp.1.symm hp.2.symm hq.1.symm hq.2.symm).mpr
  rw [show τ (.aux idx) = _ from overlay_at σ idx (addValues p q) 0 (by simp),
    show τ (.aux (idx+1)) = _ from overlay_at σ idx (addValues p q) 1 (by simp),
    show τ (.aux (idx+2)) = _ from overlay_at σ idx (addValues p q) 2 (by simp),
    show τ (.aux (idx+3)) = _ from overlay_at σ idx (addValues p q) 3 (by simp), hz.1, hz.2]
  exact h

theorem double_rows (σ : Var → Fr) (idx : Nat) (input : XY) (p : Affine)
    (h1 : σ one = 1) (hp : Reads σ input p) (px : Before idx input.x) (py : Before idx input.y) :
    Holds (overlay σ idx (doubleValues p))
      (double input (adjacentPair (idx+3)) (.aux idx) (.aux (idx+1)) (.aux (idx+2))) := by
  let τ := overlay σ idx (doubleValues p)
  have h := reads_preserved σ idx (doubleValues p) px py hp
  have hz : Reads τ (adjacentPair (idx+3)) (p+p) := double_writes σ idx p
  apply (double_holds τ h1 _ _ _ _ _ p h.1.symm h.2.symm).mpr
  rw [show τ (.aux idx) = _ from overlay_at σ idx (doubleValues p) 0 (by simp),
    show τ (.aux (idx+1)) = _ from overlay_at σ idx (doubleValues p) 1 (by simp),
    show τ (.aux (idx+2)) = _ from overlay_at σ idx (doubleValues p) 2 (by simp), hz.1, hz.2]
  exact double_forward p

theorem select_rows (σ : Var → Fr) (idx : Nat) (input : XY) (p : Affine) (b : Var) (inv : Var → Bool)
    (h1 : σ one = 1) (hp : Reads σ input p) (hb : bit (readBit (σ b)) = σ b)
    (px : Before idx input.x) (py : Before idx input.y) (bb : Before idx b) :
    let q := if readSelect σ inv b then p else 0
    Holds (overlay σ idx (pointValues q)) (select input (adjacentPair idx) b (inv b)) := by
  dsimp only
  let q := if readSelect σ inv b then p else 0
  let τ := overlay σ idx (pointValues q)
  have eq : τ b = σ b := overlay_before σ idx (pointValues q) bb
  have h := reads_preserved σ idx (pointValues q) px py hp
  apply (select_holds τ h1 _ _ _ p h.1.symm h.2.symm (by rw [eq]; exact hb) inv).mpr
  change Reads τ (adjacentPair idx) (if readSelect τ inv b then p else 0)
  rw [show readSelect τ inv b = readSelect σ inv b by simp [readSelect, eq]]
  exact point_writes σ idx q

theorem add_before (idx : Nat) (p q : XY)
    (px : Before idx p.x) (py : Before idx p.y) (qx : Before idx q.x) (qy : Before idx q.y) :
    RowsBefore (idx+6)
      (add p q (adjacentPair (idx+4)) (.aux idx) (.aux (idx+1)) (.aux (idx+2)) (.aux (idx+3))) := by
  have e : idx ≤ idx + 6 := by omega
  simp [add, RowBefore, adjacentPair, before_mono e px, before_mono e py, before_mono e qx,
    before_mono e qy]

theorem double_before (idx : Nat) (p : XY) (px : Before idx p.x) (py : Before idx p.y) :
    RowsBefore (idx+5) (double p (adjacentPair (idx+3)) (.aux idx) (.aux (idx+1)) (.aux (idx+2))) := by
  have e : idx ≤ idx + 5 := by omega
  simp [double, RowBefore, adjacentPair, before_mono e px, before_mono e py]

theorem select_before (idx : Nat) (p : XY) (b : Var) (inv : Bool)
    (px : Before idx p.x) (py : Before idx p.y) (bb : Before idx b) :
    RowsBefore (idx+2) (select p (adjacentPair idx) b inv) := by
  have e : idx ≤ idx + 2 := by omega
  cases inv <;>
    simp [select, RowBefore, adjacentPair, before_mono e px, before_mono e py, before_mono e bb]

end Zcash.Pools.Sapling.Circuit.WitnessEdwards
