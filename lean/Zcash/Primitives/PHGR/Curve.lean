module

public import Zcash.Primitives.PHGR.Field

/-! Historical affine source groups and compressed-point helpers. Infinity is an
internal group element; it has no historical compressed proof encoding. -/

@[expose] public section

namespace Zcash.Primitives.PHGR

open EthLib.Cryptography

inductive Affine (F : Type) where
  | infinity
  | point (x y : F)
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Affine

variable {F : Type} [Add F] [Sub F] [Mul F] [Neg F] [Inv F] [DecidableEq F]

@[inline] def rhs (b x : F) : F := x * x * x + b

def OnCurve (b : F) : Affine F → Prop
  | .infinity => True
  | .point x y => y * y = rhs b x

def onCurve (b : F) : Affine F → Bool
  | .infinity => true
  | .point x y => decide (y * y = rhs b x)

omit [Sub F] [Neg F] [Inv F] in
@[simp] theorem onCurve_eq_true (b : F) (p : Affine F) : onCurve b p = true ↔ OnCurve b p := by
  cases p <;> simp [onCurve, OnCurve]

/-- The nonvertical chord addition formula for `y²=x³+b`. -/
@[inline] def addAtSlope (x₁ y₁ x₂ m : F) : Affine F :=
  let x₃ := m * m - x₁ - x₂
  .point x₃ (m * (x₁ - x₃) - y₁)

/-- The tangent/chord slope; `none` is the vertical line. -/
def slope (x₁ y₁ x₂ y₂ : F) : Option F :=
  if x₁ = x₂ then
    if y₁ = -y₂ then none
    else
      let a := x₁ * x₁
      some ((a + a + a) * (y₁ + y₁)⁻¹)
  else some ((y₂ - y₁) * (x₂ - x₁)⁻¹)

def add : Affine F → Affine F → Affine F
  | .infinity, p | p, .infinity => p
  | .point x₁ y₁, .point x₂ y₂ =>
    match slope x₁ y₁ x₂ y₂ with
    | none => .infinity
    | some m => addAtSlope x₁ y₁ x₂ m

@[inline] def neg : Affine F → Affine F
  | .infinity => .infinity
  | .point x y => .point x (-y)

/-- Binary scalar multiplication, without reducing the integer: subgroup
admission must actually multiply by `r`, not by `r mod r`. -/
def mul (n : Nat) (p : Affine F) : Affine F :=
  if n = 0 then .infinity
  else if n = 1 then p
  else
    let b := mul (n / 2) (add p p)
    if n % 2 = 1 then add p b else b
termination_by n
decreasing_by omega

def InSubgroup (b : F) (p : Affine F) : Prop := OnCurve b p ∧ mul r p = .infinity

def inSubgroup (b : F) (p : Affine F) : Bool := onCurve b p && decide (mul r p = .infinity)

@[simp] theorem inSubgroup_eq_true (b : F) (p : Affine F) : inSubgroup b p = true ↔ InSubgroup b p := by
  simp [inSubgroup, InSubgroup]

/-- Select the sign of a square-root candidate and reject any non-root, or an
unavailable sign (e.g. the noncanonical sign of zero). -/
def recoverY (b : F) (sqrt : F → Option F) (sign : F → Bool) (x : F) (s : Bool) : Option F :=
  let f := rhs b x
  match sqrt f with
  | none => none
  | some y =>
    let z := if sign y = s then y else -y
    if z * z = f ∧ sign z = s then some z else none

omit [Sub F] [Inv F] in
theorem recoverY_spec (b : F) (sqrt : F → Option F) (sign : F → Bool) {x y : F} {s : Bool}
    (h : recoverY b sqrt sign x s = some y) : OnCurve b (.point x y) ∧ sign y = s := by
  unfold recoverY at h
  cases hroot : sqrt (rhs b x) with
  | none => simp [hroot] at h
  | some root =>
    simp only [hroot] at h
    generalize (if sign root = s then root else -root) = z at h
    by_cases hz : z * z = rhs b x ∧ sign z = s
    · rw [ite_eq_left hz, Option.some.injEq] at h
      subst y
      exact hz
    · simp [hz] at h

end Affine

abbrev G1 := Affine Fq
abbrev G2 := Affine Fq2

namespace G1

abbrev b : Fq := 3

def generator : G1 := .point 1 2

abbrev neg : G1 → G1 := Affine.neg
abbrev add : G1 → G1 → G1 := Affine.add
abbrev mul : Nat → G1 → G1 := Affine.mul
abbrev OnCurve : G1 → Prop := Affine.OnCurve b
abbrev onCurve : G1 → Bool := Affine.onCurve b
abbrev InSubgroup : G1 → Prop := Affine.InSubgroup b
abbrev inSubgroup : G1 → Bool := Affine.inSubgroup b

@[simp] theorem onCurve_eq_true (p : G1) : onCurve p = true ↔ OnCurve p := Affine.onCurve_eq_true _ _
@[simp] theorem inSubgroup_eq_true (p : G1) : inSubgroup p = true ↔ InSubgroup p :=
  Affine.inSubgroup_eq_true _ _

/-- G1 uses the least significant bit of the canonical ordinate. -/
def sign (y : Fq) : Bool := decide (y.toNat % 2 = 1)

abbrev recoverY (x : Fq) (s : Bool) : Option Fq := Affine.recoverY b Fq.sqrt sign x s

theorem recoverY_spec {x y : Fq} {s : Bool} (h : recoverY x s = some y) :
    OnCurve (.point x y) ∧ sign y = s := Affine.recoverY_spec _ _ _ h

end G1

namespace G2

/-- The sextic twist has coefficient `3 / (t + 9)`. -/
def b : Fq2 := Fq2.ofFq 3 / Fq2.xi

def generator : G2 := .point
  (Fq2.ofNats 10857046999023057135944570762232829481370756359578518086990519993285655852781
    11559732032986387107991004021392285783925812861821192530917403151452391805634)
  (Fq2.ofNats 8495653923123431417604973247489272438418190587263600148770280649306958101930
    4082367875863433681332203403145435568316851327593401208105741076214120093531)

abbrev neg : G2 → G2 := Affine.neg
abbrev add : G2 → G2 → G2 := Affine.add
abbrev mul : Nat → G2 → G2 := Affine.mul
abbrev OnCurve : G2 → Prop := Affine.OnCurve b
abbrev onCurve : G2 → Bool := Affine.onCurve b
abbrev InSubgroup : G2 → Prop := Affine.InSubgroup b
abbrev inSubgroup : G2 → Bool := Affine.inSubgroup b

@[simp] theorem onCurve_eq_true (p : G2) : onCurve p = true ↔ OnCurve p := Affine.onCurve_eq_true _ _
@[simp] theorem inSubgroup_eq_true (p : G2) : inSubgroup p = true ↔ InSubgroup p :=
  Affine.inSubgroup_eq_true _ _

/-- G2 uses the ordering of the radix-`q` integers, not an ordinate parity. -/
def ordinateInteger (y : Fq2) : Nat := y.im.toNat * q + y.re.toNat

def sign (y : Fq2) : Bool := decide (ordinateInteger (-y) < ordinateInteger y)

abbrev recoverY (x : Fq2) (s : Bool) : Option Fq2 := Affine.recoverY b Fp2.sqrt sign x s

theorem recoverY_spec {x y : Fq2} {s : Bool} (h : recoverY x s = some y) :
    OnCurve (.point x y) ∧ sign y = s := Affine.recoverY_spec _ _ _ h

end G2

end Zcash.Primitives.PHGR
