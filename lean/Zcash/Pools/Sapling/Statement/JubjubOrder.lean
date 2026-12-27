module

public import Zcash.Pools.Sapling.Statement.JubjubCodec
import Zcash.Pools.Sapling.Statement.JubjubCertificate
import CompElliptic.Fields.Residue
import all Zcash.Pools.Sapling.Statement.Coordinates
import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace Zcash.Pools.Sapling.Statement.Jubjub

open CompElliptic.Fields

abbrev group := Coordinates.group

private theorem intCastZero (n : Int) : (n : F) = 0 ↔ n % Int.ofNat jubjubQ = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd n jubjubQ).trans Int.modEq_zero_iff_dvd.symm

private theorem coords (p q : Represented) : Point.Adds p.val q.val (group.add p.val q.val) := by
  let x := toField p.val.u
  let y := toField p.val.v
  let u := toField q.val.u
  let v := toField q.val.v
  let A := (toAffine p + toAffine q)
  let c := (ofAffine A).val
  have ea : group.add p.val q.val = c := add_refines p q
  obtain ⟨hp, hm⟩ := Edwards.addDenominators sqrtMinusOne sqrtMinusOne_sq d_nonsquare (toAffine p) (toAffine q)
  have ex : toField c.u = A.x := by
    change toField (Coordinates.point A.x.val A.y.val).u = _
    rw [point_x, ZMod.natCast_zmod_val]
  have ey : toField c.v = A.y := by
    change toField (Coordinates.point A.x.val A.y.val).v = _
    rw [point_y, ZMod.natCast_zmod_val]
  have hu : A.x * (1 + d*x*u*y*v) = x*v+y*u :=
    (eq_div_iff hp).mp (Edwards.add_x sqrtMinusOne sqrtMinusOne_sq d_nonsquare (toAffine p) (toAffine q))
  have hv : A.y * (1 - d*x*u*y*v) = y*v+x*u :=
    (eq_div_iff hm).mp (Edwards.add_y sqrtMinusOne sqrtMinusOne_sq d_nonsquare (toAffine p) (toAffine q))
  rw [ea]
  unfold Point.Adds
  dsimp only
  constructor
  · apply (intCastZero _).mp
    push_cast
    change toField c.u * (10241-10240*(x*u*y*v)) - 10241*(x*v+y*u) = 0
    rw [ex]
    linear_combination 10241*hu - A.x*x*u*y*v*d_fraction
  · apply (intCastZero _).mp
    push_cast
    change toField c.v * (10241+10240*(x*u*y*v)) - 10241*(y*v+x*u) = 0
    rw [ey]
    linear_combination 10241*hv + A.y*x*u*y*v*d_fraction

private def value : Represented := ⟨group.valueBase, by
  let : Decidable group.valueBase.WellFormed := by unfold Point.WellFormed Point.OnCurve Point.Canonical; infer_instance
  decide⟩

private def randomness : Represented := ⟨group.randomnessBase, by
  let : Decidable group.randomnessBase.WellFormed := by unfold Point.WellFormed Point.OnCurve Point.Canonical; infer_instance
  decide⟩

private def spend : Represented := ⟨group.spendBase, by
  let : Decidable group.spendBase.WellFormed := by unfold Point.WellFormed Point.OnCurve Point.Canonical; infer_instance
  decide⟩

private def proving : Represented := ⟨group.provingBase, by
  let : Decidable group.provingBase.WellFormed := by unfold Point.WellFormed Point.OnCurve Point.Canonical; infer_instance
  decide⟩

private theorem addClosed (p q : Represented) : (group.add p.val q.val).WellFormed :=
  show (Coordinates.add p.val q.val).WellFormed from by rw [add_refines]; exact (ofAffine _).property

private theorem negClosed (p : Represented) : (group.neg p.val).WellFormed :=
  show (Coordinates.neg p.val).WellFormed from by rw [neg_refines]; exact (ofAffine _).property

private theorem scaleClosed (n : Int) (p : Represented) : (group.scale n p.val).WellFormed :=
  show (Coordinates.scale n p.val).WellFormed from by rw [scale_refines]; exact (ofAffine _).property

private def ap (p q : Represented) : Represented := ⟨group.add p.val q.val, addClosed p q⟩
private def np (p : Represented) : Represented := ⟨group.neg p.val, negClosed p⟩
private def sp (n : Int) (p : Represented) : Represented := ⟨group.scale n p.val, scaleClosed n p⟩

@[simp] private theorem affine_add (p q : Represented) : toAffine (ap p q) = toAffine p + toAffine q := by
  have eq : ap p q = ofAffine (toAffine p + toAffine q) := Subtype.ext (add_refines p q)
  rw [eq, toAffine_ofAffine]

@[simp] private theorem affine_neg (p : Represented) : toAffine (np p) = -toAffine p := by
  have eq : np p = ofAffine (-toAffine p) := Subtype.ext (neg_refines p)
  rw [eq, toAffine_ofAffine]

@[simp] private theorem affine_scale (n : Int) (p : Represented) : toAffine (sp n p) = n • toAffine p := by
  have eq : sp n p = ofAffine (n • toAffine p) := Subtype.ext (scale_refines n p)
  rw [eq, toAffine_ofAffine]

private theorem inj {a b : Represented} (eq : toAffine a = toAffine b) : a = b :=
  representation.injective eq

private theorem id_eq : group.identity = (ofAffine 0).val := identity_refines

private theorem base_checked (p : Represented)
    (ok : Certificate.matchesPoint (Certificate.steps (Certificate.enc p.val) 252 jubjubR)
      (ofAffine 0).val = true) : group.InSubgroup p.val := by
  refine ⟨p.property, ?_⟩
  have eq := Certificate.certifies p (ofAffine 0) 252 jubjubR (by decide) ok
  rw [toAffine_ofAffine] at eq
  change Coordinates.scale (Int.ofNat jubjubR) p.val = group.identity
  rw [scale_refines, id_eq]
  change (ofAffine ((jubjubR : Int) • toAffine p)).val = _
  rw [natCast_zsmul, eq]

-- The kernel evaluates 252 steps of the projective certificate, without
-- reducing the much larger Fermat inversions of the executable affine code.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem value_subgroup : group.InSubgroup group.valueBase :=
  base_checked value (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem randomness_subgroup : group.InSubgroup group.randomnessBase :=
  base_checked randomness (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem spend_subgroup : group.InSubgroup group.spendBase :=
  base_checked spend (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem proving_subgroup : group.InSubgroup group.provingBase :=
  base_checked proving (by decide +kernel)

/-- An order-eight point from the SDK's public `EIGHT_TORSION` test table. -/
private def torsionPoint := Coordinates.point
  0x71d4df38ba9e7973eaaae086a16618d17aa41ac43dae8582d92e6a7927200d43
  0x4958bdb21966982e16a13035ad4d72669106ee90f384a4a1ff0d2068eff496dd

private def torsion : Represented := ⟨torsionPoint, by
  let : Decidable torsionPoint.WellFormed := by unfold Point.WellFormed Point.OnCurve Point.Canonical; infer_instance
  decide⟩

def twoTorsion : Affine := ⟨0, -1, by ring⟩

theorem eq_zero_or_orderTwo (p : Affine) (hp : (2 : Nat) • p = 0) : p = 0 ∨ p = twoTorsion := by
  have h := eq_neg_of_add_eq_zero_left (by simpa only [two_nsmul] using hp)
  have hx : p.x = -p.x := congrArg Edwards.Affine.x h
  have h2 : (2 : F) ≠ 0 := by decide
  have hx0 : p.x = 0 := by
    have hz : (2 : F)*p.x = 0 := by linear_combination hx
    exact (mul_eq_zero.mp hz).resolve_left h2
  have hy : p.y ^ 2 = 1 := by simpa [hx0] using p.curve
  rcases sq_eq_one_iff.mp hy with hy | hy
  · exact .inl (Edwards.Affine.ext hx0 hy)
  · exact .inr (Edwards.Affine.ext hx0 hy)

private theorem torsion_four : (4 : Nat) • toAffine torsion = twoTorsion :=
  (Certificate.certifies torsion (ofAffine twoTorsion) 3 4 (by decide) (by decide +kernel)).trans
    (toAffine_ofAffine _)

private theorem torsion_order : addOrderOf (toAffine torsion) = 8 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply addOrderOf_eq_prime_pow (p := 2) (n := 2)
  · rw [show (2:Nat)^2 = 4 by decide, torsion_four]
    intro h; exact (by decide : (-1 : F) ≠ 1) (congrArg Edwards.Affine.y h)
  · exact (Certificate.certifies torsion (ofAffine 0) 4 8 (by decide) (by decide +kernel)).trans
      (toAffine_ofAffine _)

private def halfTest (v : F) : F := -(1+d)*(1+v)/(1-v)

-- This square criterion only rules out halving the chosen 8-torsion point;
-- it is not invoked as a decoding/admission rule.
private theorem double_square (p : Affine) (hy : (p+p).y ≠ 1) : IsSquare (halfTest (p+p).y) := by
  let x := p.x
  let y := p.y
  let w := (p+p).y
  have den : 1 - d*x*x*y*y ≠ 0 :=
    (Edwards.addDenominators sqrtMinusOne sqrtMinusOne_sq d_nonsquare p p).2
  have h : w*(1-d*x*x*y*y) = y*y+x*x :=
    (eq_div_iff den).mp (Edwards.add_y sqrtMinusOne sqrtMinusOne_sq d_nonsquare p p)
  have hc : y^2 - x^2 = 1+d*x^2*y^2 := p.curve
  have hm : (1-w)*(1-d*x*x*y*y) = 2*(1-y^2) := by linear_combination -h + hc
  have hp : (1+w)*(1-d*x*x*y*y) = 2*(1+x^2) := by linear_combination h + hc
  have hx : x ≠ 0 := by
    intro hx
    have hh : w = 1 := by
      rw [hx] at hc h
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, sub_zero, add_zero, mul_one] at hc h
      linear_combination h + hc
    exact hy hh
  have ha : y^2*(1-d*x^2) = 1+x^2 := by linear_combination hc
  have hb : (1-y^2)*(1-d*x^2) = -(1+d)*x^2 := by linear_combination -hc
  refine ⟨y*(1-d*x^2)/x, ?_⟩
  change halfTest w = _
  unfold halfTest
  rw [← pow_two, div_pow, div_eq_div_iff (sub_ne_zero.mpr (Ne.symm hy)) (pow_ne_zero _ hx)]
  apply mul_right_cancel₀ den
  calc
    (-(1+d)*(1+w)*x^2)*(1-d*x*x*y*y) = -(1+d)*x^2*(2*(1+x^2)) := by linear_combination (-(1+d)*x^2)*hp
    _ = (y*(1-d*x^2))^2*(2*(1-y^2)) := by
      linear_combination 2*(1+d)*x^2*ha - 2*y^2*(1-d*x^2)*hb
    _ = (y*(1-d*x^2))^2*(1-w)*(1-d*x*x*y*y) := by
      linear_combination -((y*(1-d*x^2))^2)*hm

set_option maxRecDepth 18000 in
private theorem torsion_not_double (p : Affine) : p + p ≠ toAffine torsion := by
  intro h
  have hn : (toAffine torsion).y ≠ 1 := by decide
  have test : halfTest (toAffine torsion).y =
      7585515693199273481602692292937542049366394947223251228418023266563830035687 := by
    unfold halfTest
    apply (div_eq_iff (sub_ne_zero.mpr hn.symm)).mpr
    decide
  obtain ⟨x, hx⟩ := double_square p (by rw [h]; exact hn)
  rw [h, test] at hx
  have card : Fintype.card F = jubjubQ := ZMod.card _
  refine not_exists_pow_eq_of_pow_ne_one (F := F)
    (a := 7585515693199273481602692292937542049366394947223251228418023266563830035687) (n := 2)
    (by rw [card]; exact ⟨(jubjubQ - 1) / 2, by decide⟩) (by decide) ?_ ⟨x, (pow_two x).trans hx.symm⟩
  rw [card]
  change (7585515693199273481602692292937542049366394947223251228418023266563830035687 :
    ZMod 52435875175126190479447740508185965837690552500527637822603658699938581184513) ^
    26217937587563095239723870254092982918845276250263818911301829349969290592256 ≠ 1
  reduce_mod_char
  decide

-- A fibre bound suffices once the factor 2 ambiguity is excluded using a
-- non-double point of order eight and the unique nonzero involution.
private def countKey (p : Affine) : Fin jubjubQ × Fin 2 :=
  (⟨p.y.val, p.y.val_lt⟩, Fin.ofNat 2 p.x.val)

private theorem countKey_injective : Function.Injective countKey := by
  intro p q eq
  have hy : p.y.val = q.y.val := congrArg (fun r => r.1.val) eq
  have hx := congrArg (fun r => r.2.val) eq
  apply representation.symm.injective
  apply unique
  change (Coordinates.point p.x.val p.y.val).representation = (Coordinates.point q.x.val q.y.val).representation
  change p.x.val % 2 = q.x.val % 2 at hx
  change BitVec.ofNat 256 (p.y.val % jubjubQ + 2^255 * (p.x.val % jubjubQ % 2)) =
    BitVec.ofNat 256 (q.y.val % jubjubQ + 2^255 * (q.x.val % jubjubQ % 2))
  rw [hy, Nat.mod_eq_of_lt p.x.val_lt, Nat.mod_eq_of_lt q.x.val_lt, hx]

instance : Finite Affine := Finite.of_injective _ countKey_injective

private theorem killed_by_card {G : Type} [AddGroup G] (a : G) : Nat.card G • a = 0 := by
  rw [(AddSubgroup.zmultiples a).card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_zmultiples, ← smul_smul, addOrderOf_nsmul_eq_zero, smul_zero]

private theorem card_bound : Nat.card Affine ≤ 2 * jubjubQ := by
  calc
    Nat.card Affine ≤ Nat.card (Fin jubjubQ × Fin 2) := Nat.card_le_card_of_injective _ countKey_injective
    _ = Nat.card (Fin jubjubQ) * Nat.card (Fin 2) := Nat.card_prod _ _
    _ = jubjubQ * 2 := congrArg₂ Nat.mul (Nat.card_fin _) (Nat.card_fin _)
    _ = 2 * jubjubQ := Nat.mul_comm _ _

/-- A stronger domain than canonical decoding or contextual non-smallness. -/
abbrev SubgroupPoint := {p : Point // group.InSubgroup p}

def SubgroupPoint.represented (p : SubgroupPoint) : Represented := ⟨p.val, p.property.1⟩

theorem SubgroupPoint.order (p : SubgroupPoint) (nonzero : p.val ≠ group.identity) :
    addOrderOf (toAffine p.represented) = jubjubR := by
  have : Fact (Nat.Prime jubjubR) := ⟨rPrime⟩
  apply addOrderOf_eq_prime
  · have eq : sp (jubjubR : Int) p.represented = ofAffine 0 := Subtype.ext (p.property.2.trans id_eq)
    have same := congrArg toAffine eq
    simpa only [affine_scale, toAffine_ofAffine, natCast_zsmul] using same
  · intro h
    apply nonzero
    rw [id_eq, ← h, ofAffine_toAffine]
    rfl

private theorem spend_order : addOrderOf (toAffine spend) = jubjubR :=
  SubgroupPoint.order ⟨group.spendBase, spend_subgroup⟩ (by decide)

/-- The order follows from checked witnesses and elementary group theory;
there is no point-count oracle or full-group axiom. -/
theorem card_affine : Nat.card Affine = 8 * jubjubR := by
  let t := toAffine torsion
  let b := toAffine spend
  let p := t + b
  have orderP : addOrderOf p = 8 * jubjubR := by
    have cop : Nat.Coprime (addOrderOf t) (addOrderOf b) := by
      rw [show addOrderOf t = 8 from torsion_order, show addOrderOf b = jubjubR from spend_order]; decide
    exact ((AddCommute.all t b).addOrderOf_add_eq_mul_addOrderOf_of_coprime cop).trans
      (congrArg₂ Nat.mul torsion_order spend_order)
  let H := AddSubgroup.zmultiples p
  have hcard : Nat.card H = 8 * jubjubR := (Nat.card_zmultiples p).trans orderP
  have ht : t ∈ H := by
    have ht8 : (8:Nat) • t = 0 := by rw [← torsion_order]; exact addOrderOf_nsmul_eq_zero t
    have hbR : jubjubR • b = 0 := by rw [← spend_order]; exact addOrderOf_nsmul_eq_zero b
    have hrt : (jubjubR : Int) • t = -t := by
      rw [natCast_zsmul]
      apply eq_neg_of_add_eq_zero_left
      rw [← succ_nsmul, show jubjubR + 1 = (jubjubR/8+1)*8 by decide, ← smul_smul, ht8, smul_zero]
    have eq : -((jubjubR : Int) • p) = t := by
      rw [show p = t + b from rfl, smul_add, hrt, natCast_zsmul, hbR, add_zero, neg_neg]
    exact eq ▸ H.neg_mem (AddSubgroup.zsmul_mem_zmultiples p (jubjubR : Int))
  have hkernel (a : Affine) (ha : (2 : Nat) • a = 0) : a ∈ H := by
    rcases eq_zero_or_orderTwo a ha with hz | hz
    · simp [hz]
    · rw [hz, ← show (4 : Nat) • t = twoTorsion from torsion_four]
      exact H.nsmul_mem ht _
  have card_eq := H.card_eq_card_quotient_mul_card_addSubgroup
  rw [hcard] at card_eq
  have card_pos : 0 < Nat.card (Affine ⧸ H) := Nat.card_pos
  have ub : Nat.card (Affine ⧸ H) < 3 := by
    by_contra! h
    have c := Nat.mul_le_mul_right (8 * jubjubR) h
    rw [← card_eq] at c
    exact (not_le_of_gt (by decide : 2 * jubjubQ < 3 * (8 * jubjubR))) (le_trans c card_bound)
  have qOne : Nat.card (Affine ⧸ H) = 1 := by
    by_contra h
    have qTwo : Nat.card (Affine ⧸ H) = 2 := by omega
    have allMem (a : Affine) : a ∈ H := by
      let mk := QuotientAddGroup.mk' H
      have ha2 : (2 : Nat) • a ∈ H := by
        have hmk : mk ((2:Nat) • a) = 0 := by rw [map_nsmul, ← qTwo]; exact killed_by_card (mk a)
        have hker : (2:Nat) • a ∈ mk.ker := hmk
        rwa [show mk.ker = H from QuotientAddGroup.ker_mk' H] at hker
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ha2
      obtain ⟨l, hl⟩ := AddSubgroup.mem_zmultiples_iff.mp ht
      have even : k % 2 = 0 := by
        by_contra odd
        have evenl : l % 2 = 0 ∨ l % 2 = 1 := by omega
        rcases evenl with hl0 | hl1
        · apply torsion_not_double ((l/2) • p)
          change _ = t
          rw [← two_nsmul, ← hl, ← natCast_zsmul, smul_smul]; congr 1; omega
        · apply torsion_not_double (a + ((l-k)/2) • p)
          change _ = t
          rw [← two_nsmul, nsmul_add, ← hk, ← natCast_zsmul, smul_smul, ← add_zsmul, ← hl]
          congr 1; omega
      have hzero : (2 : Nat) • (a - (k/2) • p) = 0 := by
        rw [nsmul_sub, ← hk, ← natCast_zsmul, smul_smul, sub_eq_zero]
        congr 1; omega
      have diff := hkernel _ hzero
      simpa using H.add_mem diff (AddSubgroup.zsmul_mem_zmultiples p (k/2))
    have allZero (x : Affine ⧸ H) : x = 0 := by
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective H x
      change a ∈ (QuotientAddGroup.mk' H).ker
      rw [QuotientAddGroup.ker_mk']
      exact allMem a
    have : Subsingleton (Affine ⧸ H) := ⟨fun x y => (allZero x).trans (allZero y).symm⟩
    exact h Nat.card_unique
  rw [card_eq, qOne, one_mul]

/-- Full group laws for the existing coordinate implementation, not just for
its prime subgroup. All raw record inputs are explicitly domain-checked. -/
theorem laws : GroupLaws group where
  identityWellFormed := by rw [id_eq]; exact (ofAffine 0).property
  identityU := by decide
  identityV := by decide
  addClosed a b ha hb := addClosed ⟨a, ha⟩ ⟨b, hb⟩
  negClosed a ha := negClosed ⟨a, ha⟩
  scaleClosed n a ha := scaleClosed n ⟨a, ha⟩
  addCoordinates a b ha hb := coords ⟨a, ha⟩ ⟨b, hb⟩
  addAssoc a b c ha hb hc := by
    change (ap (ap ⟨a,ha⟩ ⟨b,hb⟩) ⟨c,hc⟩).val = (ap ⟨a,ha⟩ (ap ⟨b,hb⟩ ⟨c,hc⟩)).val
    exact congrArg Subtype.val (inj (by simp [add_assoc]))
  addComm a b ha hb := by
    change (ap ⟨a,ha⟩ ⟨b,hb⟩).val = (ap ⟨b,hb⟩ ⟨a,ha⟩).val
    exact congrArg Subtype.val (inj (by simp [add_comm]))
  addIdentity a ha := by
    rw [id_eq]
    change (ap ⟨a,ha⟩ (ofAffine 0)).val = (⟨a,ha⟩ : Represented).val
    exact congrArg Subtype.val (inj (by simp))
  addNeg a ha := by
    rw [id_eq]
    change (ap ⟨a,ha⟩ (np ⟨a,ha⟩)).val = (ofAffine 0).val
    exact congrArg Subtype.val (inj (by simp))
  scaleZero a ha := by
    rw [id_eq]
    change (sp 0 ⟨a,ha⟩).val = (ofAffine 0).val
    exact congrArg Subtype.val (inj (by simp))
  scaleOne a ha := by
    change (sp 1 ⟨a,ha⟩).val = (⟨a,ha⟩ : Represented).val
    exact congrArg Subtype.val (inj (by simp))
  scaleAdd x y a ha := by
    change (sp (x+y) ⟨a,ha⟩).val = (ap (sp x ⟨a,ha⟩) (sp y ⟨a,ha⟩)).val
    exact congrArg Subtype.val (inj (by simp [add_zsmul]))
  scaleMul x y a ha := by
    change (sp (x*y) ⟨a,ha⟩).val = (sp x (sp y ⟨a,ha⟩)).val
    exact congrArg Subtype.val (inj (by simp [mul_zsmul]))
  fullGroupOrder a ha := by
    rw [id_eq]
    change (sp ((8*jubjubR:Nat) : Int) ⟨a,ha⟩).val = (ofAffine 0).val
    apply congrArg Subtype.val
    apply inj
    rw [affine_scale, toAffine_ofAffine, natCast_zsmul, ← card_affine]
    exact killed_by_card _
  subgroupScaleMod n a ha := by
    change (sp (n % Int.ofNat jubjubR) ⟨a,ha.1⟩).val = (sp n ⟨a,ha.1⟩).val
    have h : sp (Int.ofNat jubjubR) ⟨a,ha.1⟩ = ofAffine 0 := Subtype.ext (ha.2.trans identity_refines)
    have hz := congrArg toAffine h
    simp only [affine_scale, toAffine_ofAffine] at hz
    apply congrArg Subtype.val
    apply inj
    simp only [affine_scale]
    conv_rhs => rw [← Int.emod_add_mul_ediv n (Int.ofNat jubjubR)]
    rw [add_zsmul, mul_comm, mul_zsmul, hz, smul_zero, add_zero]
  valueBaseSubgroup := value_subgroup
  randomnessBaseSubgroup := randomness_subgroup
  spendBaseSubgroup := spend_subgroup
  provingBaseSubgroup := proving_subgroup
  valueBaseNonzero := by decide
  randomnessBaseNonzero := by decide
  spendBaseNonzero := by decide
  provingBaseNonzero := by decide

/-- Clearing the cofactor is an explicit conversion, never part of decoding. -/
def clear (p : Represented) : SubgroupPoint := ⟨group.scale 8 p.val,
  laws.scaleClosed _ _ p.property, by
    rw [← laws.scaleMul _ _ _ p.property,
      show Int.ofNat jubjubR * 8 = Int.ofNat (8 * jubjubR) by decide]
    exact laws.fullGroupOrder _ p.property⟩

theorem SubgroupPoint.reduce (p : SubgroupPoint) (k : Int) :
    group.scale (k % Int.ofNat jubjubR) p.val = group.scale k p.val :=
  laws.subgroupScaleMod _ _ p.property

end Zcash.Pools.Sapling.Statement.Jubjub
