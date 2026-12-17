module

public import Zcash.Pools.Sapling.Statement.Spec
public import Zcash.Pools.Orchard.Statement.Balance

@[expose] public section

namespace Zcash.Pools.Sapling.Statement

open Zcash.Types

def GroupOps.commitInt (g : GroupOps) (v r : Int) : Point :=
  g.add (g.scale v g.valueBase) (g.scale r g.randomnessBase)

def spendValues (S : List SpendWitness) : Int := (S.map fun w => (w.value.toNat : Int)).sum
def outputValues (O : List OutputWitness) : Int := (O.map fun w => (w.value.toNat : Int)).sum
def spendRandomness (S : List SpendWitness) : Int := (S.map fun w => (w.valueRandomness.val : Int)).sum
def outputRandomness (O : List OutputWitness) : Int := (O.map fun w => (w.valueRandomness.val : Int)).sum
def totalNet (S : List SpendWitness) (O : List OutputWitness) : Int := spendValues S - outputValues O
def totalRandomness (S : List SpendWitness) (O : List OutputWitness) : Int := spendRandomness S - outputRandomness O
def residual (S : List SpendWitness) (O : List OutputWitness) (b : Int) : Int := totalNet S O - b

def noteMax : Int := 2^64 - 1
def SignedBalance (b : Int) : Prop := -(2^63) ≤ b ∧ b ≤ 2^63 - 1

theorem SignedBalance.ofInt64 (b : Int64) : SignedBalance b.toInt :=
  ⟨b.le_toInt, Int.le_trans b.toInt_le (by decide)⟩

private theorem values_bounds {α : Type} (f : α → UInt64) (xs : List α) :
    0 ≤ (xs.map fun w => ((f w).toNat : Int)).sum ∧
    ((xs.map fun w => ((f w).toNat : Int)).sum) ≤ (xs.length : Int) * noteMax := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have bound := (f x).toNat_lt
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add, Int.natCast_one,
      Int.add_mul, Int.one_mul] at *
    constructor
    · omega
    · unfold noteMax at *
      omega

theorem residual_bounds (S : List SpendWitness) (O : List OutputWitness) (b : Int)
    (signed : SignedBalance b) :
    -((O.length : Int) * noteMax) - 2^63 + 1 ≤ residual S O b ∧
      residual S O b ≤ (S.length : Int) * noteMax + 2^63 := by
  have sb := values_bounds SpendWitness.value S
  have ob := values_bounds OutputWitness.value O
  unfold residual totalNet SignedBalance spendValues outputValues at *
  omega

theorem residual_no_wrap (S : List SpendWitness) (O : List OutputWitness) (b : Int)
    (ns : S.length < 2^64) (no : O.length < 2^64) (signed : SignedBalance b) :
    -(jubjubR : Int) < residual S O b ∧ residual S O b < jubjubR := by
  have bounds := residual_bounds S O b signed
  have ns' : (S.length : Int) ≤ 2^64 - 1 := by omega
  have no' : (O.length : Int) ≤ 2^64 - 1 := by omega
  have sm := Int.mul_le_mul_of_nonneg_right ns' (by decide : 0 ≤ noteMax)
  have om := Int.mul_le_mul_of_nonneg_right no' (by decide : 0 ≤ noteMax)
  have low : -(jubjubR : Int) < -((2^64 - 1 : Int) * noteMax) - 2^63 + 1 := by decide
  have high : ((2^64 - 1 : Int) * noteMax) + 2^63 < jubjubR := by decide
  omega

theorem residual_eq_zero_of_mod (S : List SpendWitness) (O : List OutputWitness) (b : Int)
    (ns : S.length < 2^64) (no : O.length < 2^64) (signed : SignedBalance b)
    (h : residual S O b % (jubjubR : Int) = 0) : residual S O b = 0 := by
  have range := residual_no_wrap S O b ns no signed
  exact Zcash.Pools.Orchard.Statement.int_eq_zero_of_emod_of_no_wrap range.1 range.2 h

private theorem GroupLaws.leftIdentity {g : GroupOps} (h : GroupLaws g) (a : Point) (ha : a.WellFormed) :
    g.add g.identity a = a := by rw [h.addComm _ _ h.identityWellFormed ha, h.addIdentity _ ha]

private theorem GroupLaws.interchange {g : GroupOps} (h : GroupLaws g) (a b c d : Point)
    (ha : a.WellFormed) (hb : b.WellFormed) (hc : c.WellFormed) (hd : d.WellFormed) :
    g.add (g.add a b) (g.add c d) = g.add (g.add a c) (g.add b d) := by
  rw [h.addAssoc _ _ _ ha hb (h.addClosed _ _ hc hd),
    ← h.addAssoc _ _ _ hb hc hd, h.addComm _ _ hb hc,
    h.addAssoc _ _ _ hc hb hd, ← h.addAssoc _ _ _ ha hc (h.addClosed _ _ hb hd)]

private theorem GroupLaws.commitAdd {g : GroupOps} (h : GroupLaws g) (v₁ v₂ r₁ r₂ : Int) :
    g.commitInt (v₁ + v₂) (r₁ + r₂) = g.add (g.commitInt v₁ r₁) (g.commitInt v₂ r₂) := by
  unfold GroupOps.commitInt
  rw [h.scaleAdd _ _ _ h.valueBaseSubgroup.1, h.scaleAdd _ _ _ h.randomnessBaseSubgroup.1]
  exact h.interchange _ _ _ _ (h.scaleClosed _ _ h.valueBaseSubgroup.1)
    (h.scaleClosed _ _ h.valueBaseSubgroup.1) (h.scaleClosed _ _ h.randomnessBaseSubgroup.1)
    (h.scaleClosed _ _ h.randomnessBaseSubgroup.1)

private theorem GroupLaws.commitWF {g : GroupOps} (h : GroupLaws g) (v r : Int) :
    (g.commitInt v r).WellFormed :=
  h.addClosed _ _ (h.scaleClosed _ _ h.valueBaseSubgroup.1) (h.scaleClosed _ _ h.randomnessBaseSubgroup.1)

private theorem GroupLaws.commitZero {g : GroupOps} (h : GroupLaws g) : g.commitInt 0 0 = g.identity := by
  simp only [GroupOps.commitInt, h.scaleZero _ h.valueBaseSubgroup.1,
    h.scaleZero _ h.randomnessBaseSubgroup.1, h.addIdentity _ h.identityWellFormed]

private theorem GroupLaws.commitNeg {g : GroupOps} (h : GroupLaws g) (v r : Int) :
    g.commitInt (-v) (-r) = g.neg (g.commitInt v r) := by
  have eq := h.commitAdd v (-v) r (-r)
  have vz : v + -v = 0 := by omega
  have rz : r + -r = 0 := by omega
  rw [vz, rz, h.commitZero] at eq
  have assoc := h.addAssoc (g.neg (g.commitInt v r)) (g.commitInt v r) (g.commitInt (-v) (-r))
    (h.negClosed _ (h.commitWF v r)) (h.commitWF v r) (h.commitWF (-v) (-r))
  have negleft : g.add (g.neg (g.commitInt v r)) (g.commitInt v r) = g.identity := by
    rw [h.addComm _ _ (h.negClosed _ (h.commitWF v r)) (h.commitWF v r), h.addNeg _ (h.commitWF v r)]
  rw [negleft, h.leftIdentity _ (h.commitWF (-v) (-r)), ← eq,
    h.addIdentity _ (h.negClosed _ (h.commitWF v r))] at assoc
  exact assoc

private theorem spendSum {g : GroupOps} (h : GroupLaws g) (S : List SpendWitness) :
    g.sum (S.map fun w => g.valueCommit w.value w.valueRandomness) =
      g.commitInt (spendValues S) (spendRandomness S) := by
  induction S with
  | nil => exact h.commitZero.symm
  | cons w ws ih =>
    change g.add (g.commitInt (Int.ofNat w.value.toNat) (Int.ofNat w.valueRandomness.val))
      (g.sum (ws.map fun w => g.valueCommit w.value w.valueRandomness)) =
      g.commitInt ((Int.ofNat w.value.toNat) + spendValues ws) ((Int.ofNat w.valueRandomness.val) + spendRandomness ws)
    rw [ih, h.commitAdd]

private theorem outputSum {g : GroupOps} (h : GroupLaws g) (O : List OutputWitness) :
    g.sum (O.map fun w => g.valueCommit w.value w.valueRandomness) =
      g.commitInt (outputValues O) (outputRandomness O) := by
  induction O with
  | nil => exact h.commitZero.symm
  | cons w ws ih =>
    change g.add (g.commitInt (Int.ofNat w.value.toNat) (Int.ofNat w.valueRandomness.val))
      (g.sum (ws.map fun w => g.valueCommit w.value w.valueRandomness)) =
      g.commitInt ((Int.ofNat w.value.toNat) + outputValues ws) ((Int.ofNat w.valueRandomness.val) + outputRandomness ws)
    rw [ih, h.commitAdd]

theorem bindingKey_residual {g : GroupOps} (laws : GroupLaws g) (S : List SpendWitness)
    (O : List OutputWitness) (b : Int) :
    g.bindingKey (S.map fun w => g.valueCommit w.value w.valueRandomness)
      (O.map fun w => g.valueCommit w.value w.valueRandomness) b =
      g.commitInt (residual S O b) (totalRandomness S O) := by
  have balance : g.scale b g.valueBase = g.commitInt b 0 := by
    simp only [GroupOps.commitInt, laws.scaleZero _ laws.randomnessBaseSubgroup.1,
      laws.addIdentity _ (laws.scaleClosed _ _ laws.valueBaseSubgroup.1)]
  rw [GroupOps.bindingKey, spendSum laws, outputSum laws, balance,
    ← laws.commitNeg, ← laws.commitNeg, ← laws.commitAdd, ← laws.commitAdd]
  simp [residual, totalNet, totalRandomness, Int.sub_eq_add_neg]

private theorem GroupLaws.scaleNatAdd {g : GroupOps} (h : GroupLaws g) (n : Nat)
    (a b : Point) (ha : a.WellFormed) (hb : b.WellFormed) :
    g.scale (Int.ofNat n) (g.add a b) = g.add (g.scale (Int.ofNat n) a) (g.scale (Int.ofNat n) b) := by
  induction n with
  | zero =>
    change g.scale 0 (g.add a b) = g.add (g.scale 0 a) (g.scale 0 b)
    rw [h.scaleZero _ (h.addClosed _ _ ha hb),
      h.scaleZero _ ha, h.scaleZero _ hb, h.addIdentity _ h.identityWellFormed]
  | succ n ih =>
    change g.scale (n : Int) (g.add a b) =
      g.add (g.scale (n : Int) a) (g.scale (n : Int) b) at ih
    change g.scale ((n : Int) + 1) (g.add a b) =
      g.add (g.scale ((n : Int) + 1) a) (g.scale ((n : Int) + 1) b)
    rw [h.scaleAdd _ _ _ (h.addClosed _ _ ha hb), ih,
      h.scaleOne _ (h.addClosed _ _ ha hb), h.scaleAdd _ _ _ ha, h.scaleAdd _ _ _ hb,
      h.scaleOne _ ha, h.scaleOne _ hb]
    exact h.interchange _ _ _ _ (h.scaleClosed _ _ ha) (h.scaleClosed _ _ hb) ha hb

theorem GroupLaws.commitSubgroup {g : GroupOps} (laws : GroupLaws g) (v r : Int) :
    g.InSubgroup (g.commitInt v r) := by
  refine ⟨laws.commitWF v r, ?_⟩
  unfold GroupOps.commitInt
  rw [laws.scaleNatAdd jubjubR _ _ (laws.scaleClosed _ _ laws.valueBaseSubgroup.1)
    (laws.scaleClosed _ _ laws.randomnessBaseSubgroup.1)]
  have scaleSub (n : Int) (p : Point) (hp : g.InSubgroup p) :
      g.scale (Int.ofNat jubjubR) (g.scale n p) = g.identity := by
    rw [← laws.scaleMul _ _ _ hp.1, Int.mul_comm,
      laws.scaleMul _ _ _ hp.1, hp.2]
    have same := laws.scaleMul n 0 p hp.1
    rw [Int.mul_zero, laws.scaleZero _ hp.1] at same
    exact same.symm
  rw [scaleSub v _ laws.valueBaseSubgroup, scaleSub r _ laws.randomnessBaseSubgroup,
    laws.addIdentity _ laws.identityWellFormed]

/-- Multiplication by the cofactor is cancellable only on the prime subgroup. -/
theorem GroupLaws.cofactorCancel {g : GroupOps} (laws : GroupLaws g) {a b : Point}
    (ha : g.InSubgroup a) (hb : g.InSubgroup b)
    (eq : g.scale 8 a = g.scale 8 b) : a = b := by
  let inv : Int := (Int.ofNat jubjubR + 1) / 8
  have inverse : inv * 8 = Int.ofNat jubjubR + 1 := by decide
  have recover (p : Point) (hp : g.InSubgroup p) : g.scale inv (g.scale 8 p) = p := by
    rw [← laws.scaleMul _ _ _ hp.1, inverse, laws.scaleAdd _ _ _ hp.1,
      hp.2, laws.scaleOne _ hp.1, laws.leftIdentity _ hp.1]
  calc
    a = g.scale inv (g.scale 8 a) := (recover a ha).symm
    _ = g.scale inv (g.scale 8 b) := congrArg (g.scale inv) eq
    _ = b := recover b hb

/-- Two concrete openings of the same key have distinct values modulo r. -/
structure DistinctValueOpenings (g : GroupOps) (key : Point) (v r : Int) (k : Fin jubjubR) : Prop where
  residualOpening : key = g.commitInt v r
  zeroOpening : key = g.commitInt 0 (Int.ofNat k.val)
  different : v % (jubjubR : Int) ≠ 0

theorem distinctOpenings_of_nonzero {g : GroupOps} (laws : GroupLaws g)
    (S : List SpendWitness) (O : List OutputWitness) (b : Int) (K : Point)
    (key : K = g.commitInt (residual S O b) (totalRandomness S O))
    (k : Fin jubjubR)
    (cleared : g.scale 8 K = g.scale 8 (g.scale (Int.ofNat k.val) g.randomnessBase))
    (different : residual S O b % (jubjubR : Int) ≠ 0) :
    DistinctValueOpenings g K (residual S O b) (totalRandomness S O) k := by
  have zero : g.commitInt 0 (Int.ofNat k.val) = g.scale (Int.ofNat k.val) g.randomnessBase := by
    simp only [GroupOps.commitInt, laws.scaleZero _ laws.valueBaseSubgroup.1,
      laws.leftIdentity _ (laws.scaleClosed _ _ laws.randomnessBaseSubgroup.1)]
  refine ⟨key, ?_, different⟩
  apply laws.cofactorCancel (key ▸ laws.commitSubgroup _ _) (laws.commitSubgroup _ _)
  simpa only [zero] using cleared

end Zcash.Pools.Sapling.Statement
