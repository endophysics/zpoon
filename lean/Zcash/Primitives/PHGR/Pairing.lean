module

public import Zcash.Primitives.PHGR.Curve
public import Zcash.Primitives.PHGR.TargetField

/-! Historical optimal ate, with the BN loop parameter and the two Frobenius
correction lines from the pinned alt_bn128 implementation. -/

@[expose] public section

namespace Zcash.Primitives.PHGR

open EthLib.Cryptography

/-- The positive BN parameter used by the historical pairing. -/
def bnParameter : Nat := 4965661367192848881

/-- The optimal-ate Miller chain is for `6u + 2`, not `r` or the BLS seed. -/
def loopCount : Nat := 29793968203157093288

theorem loopCount_eq : loopCount = 6 * bnParameter + 2 := by decide +kernel

/-- Precompute the integer reduction exponent. Keeping the numeral avoids
symbolic reduction of large natural divisions while checking pairing laws. -/
def finalExponent : Nat :=
  552484233613224096312617126783173147097382103762957654188882734314196910839907541213974502761540629817009608548654680343627701153829446747810907373256841551006201639677726139946029199968412598804882391702273019083653272047566316584365559776493027495458238373902875937659943504873220554161550525926302303331747463515644711876653177129578303191095900909191624817826566688241804408081892785725967931714097716709526092261278071952560171111444072049229123565057483750161460024353346284167282452756217662335528813519139808291170539072125381230815729071544861602750936964829313608137325426383735122175229541155376346436093930287402089517426973178917569713384748081827255472576937471496195752727188261435633271238710131736096299798168852925540549342330775279877006784354801422249722573783561685179618816480037695005515426162362431072245638324744480

theorem finalExponent_eq : finalExponent = (q ^ 12 - 1) / r := by decide +kernel

-- These are ξ^((q−1)/3) and ξ^((q−1)/2). Since w^6=ξ, conjugating
-- the twist coordinates and multiplying by them gives the ambient q-power.
def frobeniusX : Fq2 :=
  Fq2.ofNats 21575463638280843010398324269430826099269044274347216827212613867836435027261
    10307601595873709700152284273816112264069230130616436755625194854815875713954

def frobeniusY : Fq2 :=
  Fq2.ofNats 2821565182194536844548159561693502659359617185244120367078079554186484126554
    3505843767911556378687030309984248845540243509899259641013678093033130930403

/-- Ambient Frobenius, transported through `(x,y) ↦ (xw²,yw³)`. -/
def G2.frobenius : G2 → G2
  | .infinity => .infinity
  | .point x y => .point (x.conjugate * frobeniusX) (y.conjugate * frobeniusY)

abbrev EvaluationPoint := Fq × Fq

/-- Evaluate the normalized nonvertical line at `P` after untwisting its
anchor and slope. This is `yp − (m w) xp + (m x − y) w³`. Denominators
from vertical lines lie in `Fq6`, so final exponentiation eliminates them. -/
def nonvertical (p : EvaluationPoint) (x y m : Fq2) : Fq12 :=
  ⟨⟨Fq2.ofFq p.2, 0, 0⟩, ⟨-m.mulFp p.1, m * x - y, 0⟩⟩

/-- A Miller factor, retaining only terms outside the eliminated subfield.
Vertical lines themselves lie in that subfield, so their factor is one. -/
def lineValue (p : EvaluationPoint) (a b : G2) : Fq12 :=
  match a, b with
  | .point x y, .point x' y' =>
    match Affine.slope x y x' y' with
    | none => 1
    | some m => nonvertical p x y m
  | _, _ => 1

/-- Fuse the line and group step so that the slope is inverted only once. -/
def chord (p : EvaluationPoint) (a b : G2) : G2 × Fq12 :=
  match a, b with
  | .infinity, b => (b, 1)
  | a, .infinity => (a, 1)
  | .point x y, .point x' y' =>
    match Affine.slope x y x' y' with
    | none => (.infinity, 1)
    | some m => (Affine.addAtSlope x y x' m, nonvertical p x y m)

private theorem chord_eq (p : EvaluationPoint) (a b : G2) :
    chord p a b = (G2.add a b, lineValue p a b) := by
  cases a <;> cases b <;> simp only [chord, G2.add, Affine.add, lineValue]
  split <;> rename_i h <;> simp [h]

def millerSteps (p : EvaluationPoint) (s : G2) : Nat → G2 → Fq12 → G2 × Fq12
  | 0, t, f => (t, f)
  | n + 1, t, f =>
    let (a, d) := chord p t t
    let g := f * f * d
    if loopCount.testBit n then
      let (b, e) := chord p a s
      millerSteps p s n b (g * e)
    else millerSteps p s n a g

/-- The denominator-eliminated Miller value, before final exponentiation. -/
def miller : G1 → G2 → Fq12
  | .point x y, s@(.point _ _) =>
    let p := (x, y)
    let (t, f) := millerSteps p s loopCount.log2 s 1
    let s₁ := G2.frobenius s
    let s₂ := G2.neg (G2.frobenius s₁)
    let (t₁, f₁) := chord p t s₁
    f * f₁ * lineValue p t₁ s₂
  | _, _ => 1

/-- Optimal-ate pairing with the standard reduction exponent. -/
def pairing (p : G1) (s : G2) : Fq12 := (miller p s).pow finalExponent

@[inline] private def testReduced (reduce : Fq12 → Fq12) (pairs : List (G1 × G2)) : Bool :=
  let product := pairs.foldl (fun f (p, s) => f * miller p s) 1
  decide (reduce product = 1)

private def reduceReference (a : Fq12) : Fq12 := a.pow finalExponent

private theorem reduce_eq : Fq12.finalPower = reduceReference := by
  funext a
  exact (Fq12.finalPower_eq a).trans (congrArg a.pow finalExponent_eq.symm)

/-- Reference product check using binary exponentiation on the entire
reduction exponent. -/
@[no_expose] def pairingProductReference := testReduced reduceReference

/-- Check the signed product with one final exponentiation. Supply a negated
source point for each inverse pairing. Infinity contributes the identity. -/
@[no_expose] def pairingProductCheck := testReduced Fq12.finalPower

theorem pairingProductCheck_eq_reference : pairingProductCheck = pairingProductReference :=
  congrArg testReduced reduce_eq

namespace Represented

/-- The mathematical Miller chain: group addition and line evaluation are
separate operations. At bit `n`, double and then add the base if that bit is
set; exponent two is accumulated by squaring the previous value. -/
def binaryChain (p : EvaluationPoint) (s : G2) : Nat → G2 → Fq12 → G2 × Fq12
  | 0, t, f => (t, f)
  | n + 1, t, f =>
    let a := G2.add t t
    let g := f * f * lineValue p t t
    if loopCount.testBit n then
      binaryChain p s n (G2.add a s) (g * lineValue p a s)
    else binaryChain p s n a g

/-- The optimal-ate line product includes the `π(Q)` and `−π²(Q)` chords. -/
def optimalAteLines : G1 → G2 → Fq12
  | .point x y, s@(.point _ _) =>
    let p := (x, y)
    let (t, f) := binaryChain p s loopCount.log2 s 1
    let s₁ := G2.frobenius s
    let s₂ := G2.neg (G2.frobenius s₁)
    f * lineValue p t s₁ * lineValue p (G2.add t s₁) s₂
  | _, _ => 1

end Represented

private theorem millerSteps_eq (p : EvaluationPoint) (s : G2) (n : Nat) (t : G2) (f : Fq12) :
    millerSteps p s n t f = Represented.binaryChain p s n t f := by
  induction n generalizing t f with
  | zero => rfl
  | succ n ih => simp only [millerSteps, Represented.binaryChain, chord_eq, ih]

theorem miller_eq_optimalAteLines (p : G1) (s : G2) : miller p s = Represented.optimalAteLines p s := by
  cases p <;> cases s <;> simp only [miller, Represented.optimalAteLines, millerSteps_eq, chord_eq]

/-- Denominator-eliminated optimal ate, reduced on the product of signed lines. -/
def PairingProductOne (pairs : List (G1 × G2)) : Prop :=
  let lines := pairs.foldl (fun f (p, s) => f * Represented.optimalAteLines p s) 1
  lines.pow finalExponent = 1

theorem pairingProductCheck_eq_true (pairs : List (G1 × G2)) :
    pairingProductCheck pairs = true ↔ PairingProductOne pairs := by
  rw [pairingProductCheck_eq_reference, pairingProductReference, testReduced,
    decide_eq_true_eq, reduceReference, PairingProductOne]
  simp only [miller_eq_optimalAteLines]

end Zcash.Primitives.PHGR
