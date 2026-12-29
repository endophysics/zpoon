module

public import Zcash.Pools.Sapling.Circuit.MontgomeryMapChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.MontgomeryGadget

open Statement Statement.Jubjub

private theorem factor_ne : (1 + d : Fr) ≠ 0 := by decide
private theorem four_ne : (4 : Fr) ≠ 0 := by decide

private theorem coeff_eq : (1 + d) * coefficient = 2 * (1 - d) := by
  linear_combination -coefficient_parameter

private theorem scale_eq : (1 + d) * scale ^ 2 = -4 := by
  linear_combination -scale_parameter

private theorem curve_factor (p : Affine) : p.x ^ 2 * (1 + d * p.y ^ 2) = p.y ^ 2 - 1 := by
  linear_combination -p.curve

private theorem chart_curve (p : Affine) (hp : p.x ≠ 0) :
    (image p).y ^ 2 = (image p).x ^ 3 + coefficient * (image p).x ^ 2 + (image p).x := by
  let X := (image p).x
  let Y := (image p).y
  have hA : (1 + p.y)^2 + coefficient * (1 + p.y) * (1 - p.y) + (1 - p.y)^2 =
      -scale^2 * (1 + d*p.y^2) := by
    apply mul_left_cancel₀ factor_ne
    linear_combination (1 - p.y^2)*coeff_eq + (1 + d*p.y^2)*scale_eq
  have hw : Y ^ 2 * p.x ^ 2 = scale ^ 2 * X ^ 2 := by
    change (image p).y ^ 2 * p.x ^ 2 = scale ^ 2 * (image p).x ^ 2
    rw [← mul_pow, image_y_mul p hp, mul_pow]
  let f := 1 - p.y
  let a := 1 + p.y
  have hX : X * f = a := image_x_mul p hp
  change Y ^ 2 = X ^ 3 + coefficient * X ^ 2 + X
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hp)
    (pow_ne_zero 3 (show f ≠ 0 from (image_edwards_denominators p hp).1)))
  calc
    _ = scale^2*a^2*f := by
      rw [← hX]
      linear_combination f^3*hw
    _ = p.x^2*a*(a^2 + coefficient*a*f + f^2) := by
      dsimp only [a,f]
      linear_combination -(p.x^2*(1+p.y))*hA + (1+p.y)*scale^2*curve_factor p
    _ = _ := by rw [← hX]; ring

private theorem chart_delta (p q : Affine) (hp : p.x ≠ 0) (hq : q.x ≠ 0) :
    ((image q).x - (image p).x) * ((1 - p.y) * (1 - q.y)) = 2 * (q.y - p.y) := by
  linear_combination (1 - p.y) * image_x_mul q hq - (1 - q.y) * image_x_mul p hp

private theorem sum_x_cubic (a b : Coord) (hx : b.x ≠ a.x)
    (ha : a.y^2 = a.x^3 + coefficient*a.x^2 + a.x)
    (hb : b.y^2 = b.x^3 + coefficient*b.x^2 + b.x) :
    (b.x-a.x)^2 * (sum a b).x = (a.x+b.x)*(a.x*b.x+1) +
      2*coefficient*a.x*b.x - 2*a.y*b.y := by
  let m := slope a b
  have hm : (b.x-a.x)*m = b.y-a.y := by
    rw [mul_comm]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr hx)
  change (b.x-a.x)^2 * (m*m-coefficient-a.x-b.x) = _
  linear_combination ((b.x-a.x)*m+(b.y-a.y))*hm + ha + hb

private theorem curve_product (u v s t : Fr)
    (hp : u^2*(1+d*v^2) = v^2-1) (hq : s^2*(1+d*t^2) = t^2-1) :
    (1-v^2)*(1-t^2) = (u*s)^2*(1+d*v^2)*(1+d*t^2) := by
  linear_combination (1-t^2)*hp - u^2*(1+d*v^2)*hq

/-- The squared secant identity determines the x-coordinate of the sum. -/
private theorem chart_sum_x (p q : Affine) (hp : p.x ≠ 0) (hq : q.x ≠ 0)
    (hr : (p+q).x ≠ 0) (hx : (image q).x ≠ (image p).x) :
    (sum (image p) (image q)).x = (image (p+q)).x := by
  let a := image p
  let b := image q
  let r := p+q
  let k := (image r).x
  let l := (sum a b).x
  let U := p.x*q.x
  let V := p.y*q.y
  let M := (1-p.y)*(1-q.y)
  let N := (1+p.y)*(1+q.y)
  let J := (q.y-p.y)^2
  let Q := 1-d*U*V
  let S := V+U
  have hd : (b.x-a.x)*M = 2*(q.y-p.y) := chart_delta p q hp hq
  have hu : U ≠ 0 := mul_ne_zero hp hq
  have hj : J ≠ 0 := by
    apply pow_ne_zero
    intro h
    have hm := mul_ne_zero (image_edwards_denominators p hp).1 (image_edwards_denominators q hq).1
    exact mul_ne_zero (sub_ne_zero.mpr hx) hm (by rw [show (b.x-a.x)*M = _ from hd, h, mul_zero])
  have ha : a.x*(1-p.y) = 1+p.y := image_x_mul p hp
  have hb : b.x*(1-q.y) = 1+q.y := image_x_mul q hq
  have hs : (a.x+b.x)*M = 2*(1-V) := by
    dsimp only [M, V]
    linear_combination (1-q.y)*ha + (1-p.y)*hb
  have ht : a.x*b.x*M = N := by
    dsimp only [M, N]
    linear_combination b.x*(1-q.y)*ha + (1+p.y)*hb
  have hxy : a.y*b.y*M^2*U = scale^2*M*N := by
    have hay : a.y*p.x = scale*a.x := image_y_mul p hp
    have hby : b.y*q.x = scale*b.x := image_y_mul q hq
    dsimp only [U]
    linear_combination M^2*(b.y*q.x)*hay + M^2*scale*a.x*hby + M*scale^2*ht
  have hc : (b.x-a.x)^2*l = _ := sum_x_cubic a b hx (chart_curve p hp) (chart_curve q hq)
  have hl : 4*J*l = 4*(1-V^2) + 2*coefficient*(M*N) - 2*a.y*b.y*M^2 := by
    have hm : N+M = 2*(1+V) := by dsimp only [M, N, V]; ring
    calc
      _ = ((b.x-a.x)*M)^2*l := by rw [hd]; dsimp only [J]; ring
      _ = ((a.x+b.x)*M)*(a.x*b.x*M+M) + 2*coefficient*(a.x*b.x*M)*M -
            2*a.y*b.y*M^2 := by linear_combination M^2*hc
      _ = _ := by rw [hs, ht, hm]; ring
  have hl' : (1+d)*U*J*l = (1+d)*U*(1-V^2) + ((1-d)*U+2)*(M*N) := by
    apply mul_left_cancel₀ four_ne
    linear_combination (1+d)*U*hl - 2*(1+d)*hxy + 2*U*(M*N)*coeff_eq - 2*(M*N)*scale_eq
  have hQ : Q ≠ 0 := by
    have hm := (Edwards.addDenominators sqrtMinusOne sqrtMinusOne_sq d_nonsquare p q).2
    simpa only [Q,U,V,mul_assoc] using hm
  have hY : r.y*Q = S := by
    have e : r.y = (p.y*q.y+p.x*q.x)/(1-d*p.x*q.x*p.y*q.y) := rfl
    have e' : r.y = S/Q := by simpa only [S,Q,U,V,mul_assoc] using e
    exact (eq_div_iff hQ).mp e'
  have hQS : Q-S ≠ 0 := by
    rw [← hY, ← one_sub_mul]
    exact mul_ne_zero (image_edwards_denominators r hr).1 hQ
  have hK : k*(Q-S) = Q+S := by
    have e : k*(1-r.y) = 1+r.y := image_x_mul r hr
    linear_combination Q*e + (k+1)*hY
  have hM : M*N = (1-V)^2-J := by dsimp only [M,N,V,J]; ring
  have hprod : M*N = U^2*((1+d*V)^2 + d*J) := by
    dsimp only [M,N,U,V,J]
    linear_combination curve_product p.x p.y q.x q.y (curve_factor p) (curve_factor q)
  have hsq : (1-V)^2 - U^2*(1+d*V)^2 = (1+d*U^2)*J := by
    linear_combination hprod - hM
  have hk : (1+d)*U*J*k = (1+d)*U*(1-V^2) + ((1-d)*U+2)*(M*N) := by
    apply mul_right_cancel₀ hQS
    dsimp only [Q,S] at hK ⊢
    linear_combination (1+d)*U*J*hK - (1-d*U*V-(V+U))*((1-d)*U+2)*hM - 2*(1-V)*hsq
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero factor_ne hu) hj) (hl'.trans hk.symm)

/-- The chord determinant after replacing the sum's Edwards coordinates by
its affine addition formulas and clearing their complete denominators. -/
private theorem chord_numerator (u v s t : Fr)
    (hp : u^2*(1+d*v^2) = v^2-1) (hq : s^2*(1+d*t^2) = t^2-1) :
    let U := u*s
    let V := v*t
    let P := 1+d*U*V
    let Q := 1-d*U*V
    let R := u*t+s*v
    let S := V+U
    U*(t-v)*(Q+S)*P+R*(u*(1+t)*(S-v*Q)-s*(1+v)*(S-t*Q)) = 0 := by
  dsimp only
  have h₀ : v*t * (u^2*(t^2-1)-s^2*(v^2-1)) = d*(v*t)*(u*s)^2*(t-v)*(v+t) := by
    linear_combination (v*t)*s^2*hp - (v*t)*u^2*hq
  have h₁ : (t-v)*(1+v)*(1+t)+u^2*t*(1+t)*(1+d*v^2*t)-s^2*v*(1+v)*(1+d*t^2*v) =
      -(t-v)*(u*s)^2*d*(v*t)*(1-d*(v*t)) := by
    linear_combination (t^2*(1+t)-s^2*v)*hp + (u^2*t-v^2*(1+v))*hq +
      (t-v)*curve_product u v s t hp hq
  linear_combination h₀ + (u*s)*h₁

private theorem chart_chord (p q : Affine) (hp : p.x ≠ 0) (hq : q.x ≠ 0)
    (hr : (p+q).x ≠ 0) :
    ((image q).x-(image p).x)*(image (p+q)).y + ((image q).x-(image (p+q)).x)*(image p).y -
      ((image p).x-(image (p+q)).x)*(image q).y = 0 := by
  let r := p+q
  let P := 1+d*p.x*q.x*p.y*q.y
  let Q := 1-d*p.x*q.x*p.y*q.y
  obtain ⟨hP, hQ⟩ := Edwards.addDenominators sqrtMinusOne sqrtMinusOne_sq d_nonsquare p q
  have hx : r.x = (p.x*q.y+p.y*q.x)/P := rfl
  have hy : r.y = (p.y*q.y+p.x*q.x)/Q := rfl
  have h : p.x*q.x*(q.y-p.y)*(1+r.y) + r.x*(p.x*(1+q.y)*(r.y-p.y) -
      q.x*(1+p.y)*(r.y-q.y)) = 0 := by
    rw [hx, hy]
    field_simp [show P ≠ 0 from hP, show Q ≠ 0 from hQ]
    dsimp only [P,Q]
    linear_combination chord_numerator p.x p.y q.x q.y (curve_factor p) (curve_factor q)
  have diff (a b : Affine) (ha : a.x ≠ 0) (hb : b.x ≠ 0) :
      (image b).x - (image a).x = 2*(b.y-a.y)/((1-a.y)*(1-b.y)) :=
    (eq_div_iff (mul_ne_zero (image_edwards_denominators a ha).1 (image_edwards_denominators b hb).1)).mpr
      (chart_delta a b ha hb)
  have y (a : Affine) : (image a).y = scale*(1+a.y)/((1-a.y)*a.x) := by
    change scale*((1+a.y)/(1-a.y))/a.x = _
    rw [mul_div_assoc, div_div, ← mul_div_assoc]
  change ((image q).x-(image p).x)*(image r).y + ((image q).x-(image r).x)*(image p).y -
      ((image p).x-(image r).x)*(image q).y = 0
  rw [diff p q hp hq, diff r q hr hq, diff r p hr hp, y p, y q, y r]
  field_simp [hp,hq,show r.x ≠ 0 from hr, (image_edwards_denominators p hp).1, (image_edwards_denominators q hq).1,
    (image_edwards_denominators r hr).1]
  linear_combination 2*scale*h

/-- On the nonexceptional affine chart the secant gadget computes Edwards addition. -/
theorem sum_image (p q : Affine) (hp : p.x ≠ 0) (hq : q.x ≠ 0) (hr : (p+q).x ≠ 0)
    (hne : p ≠ q) (hneg : p ≠ -q) : sum (image p) (image q) = image (p+q) := by
  have hd := image_x_ne p q hp hq hne hneg
  have hx := chart_sum_x p q hp hq hr hd
  have hy : (sum (image p) (image q)).y = (image (p+q)).y := by
    change ((image p).x-(sum (image p) (image q)).x)*slope (image p) (image q)-(image p).y = _
    rw [hx]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
    have hm : ((image q).x-(image p).x)*slope (image p) (image q) = (image q).y-(image p).y := by
      rw [mul_comm]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr hd)
    linear_combination ((image p).x-(image (p+q)).x)*hm - chart_chord p q hp hq hr
  cases hs : sum (image p) (image q)
  cases ht : image (p+q)
  rw [hs, ht] at hx hy
  exact congrArg₂ Coord.mk hx hy

/-- Every satisfying set of addition rows has the stated output; conversely
    the secant slope and Edwards sum construct a satisfying set of rows. -/
theorem addition_image_iff (p q : Affine) (hp : p.x ≠ 0) (hq : q.x ≠ 0) (hr : (p+q).x ≠ 0)
    (hne : p ≠ q) (hneg : p ≠ -q) (lambda : Fr) (out : Coord) :
    Addition (image p) (image q) lambda out ↔ lambda = slope (image p) (image q) ∧ out = image (p+q) := by
  rw [addition_iff _ _ _ _ (image_x_ne p q hp hq hne hneg), sum_image p q hp hq hr hne hneg]

end Zcash.Pools.Sapling.Circuit.MontgomeryGadget
