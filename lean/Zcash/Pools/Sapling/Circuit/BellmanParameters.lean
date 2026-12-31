module

public import Zcash.Pools.Sapling.Circuit.BellmanQAP
public import Zcash.Primitives.Groth16.ParameterWire
public import Zcash.Primitives.Groth16.Verifier.AccumulatorProofs
public import Zcash.Primitives.Groth16.Verifier.Exec
import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.G2Group
import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.G1SubgroupSpan

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.BellmanParameters

open R1CS
open Zcash.Primitives.Groth16
open EthLib.Cryptography.Bls (G1 G2)
open scoped EthLib.Cryptography.Bls.Fr

/-- Algebraic witnesses only: no executable computes historical setup
    scalars, and neither knowledge of them nor their erasure is asserted. -/
structure Scalars where
  tau : Fr
  alpha : Fr
  beta : Fr
  gamma : Fr
  delta : Fr

/-- Nondegeneracy and finite H/L/IC are separate from ceremony secrecy.
    `tau ≠ 0` keeps the positive-degree H slots finite. -/
def Scalars.NonDegenerate (s : Scalars) (system : System) : Prop :=
  s.alpha ≠ 0 ∧ s.beta ≠ 0 ∧ s.gamma ≠ 0 ∧ s.delta ≠ 0 ∧ s.tau ≠ 0 ∧
    (BellmanQAP.vanishing system).eval s.tau ≠ 0

/-- These are commitments with the standard BLS12-381 subgroup generators,
    as used by the selected Sapling setup (not arbitrary generator choices
    of the generic randomized key generator). -/
def commitG1 (s : Fr) : G1 := G1.mulNat G1.generator s.val

def commitG2 (s : Fr) : G2 := G1.mulNat G2.generator s.val

private def toBls : Fr ≃+* EthLib.Cryptography.Bls.Fr := EthLib.Cryptography.Bls.Fr.toZMod.symm

private theorem toBls_val (s : Fr) : (toBls s).val = s.val := by
  rw [EthLib.Cryptography.Bls.Fr.val_eq]
  exact congrArg ZMod.val (EthLib.Cryptography.Bls.Fr.toZMod.apply_symm_apply s)

private theorem commitPoint (s : Fr) :
    G1.toPoint (commitG1 s) = G1.ofFr (toBls s) := by
  rw [commitG1, G1.toPoint_mulNat G1.valid_generator, G1.ofFr, toBls_val]

private noncomputable def commitment : Fr →+ G1.curve.toAffine.Point where
  toFun s := G1.ofFr (toBls s)
  map_zero' := by rw [map_zero, G1.ofFr_zero]
  map_add' x y := by rw [map_add, G1.ofFr_add]

/-- A changed coefficient commitment is an actual change in the prime-order
    group; distinct field scalars cannot map to the same point. -/
theorem commitG1_injective : Function.Injective (G1.toPoint ∘ commitG1) := by
  intro x y heq
  have he : commitment (x - y) = 0 := by
    rw [map_sub, sub_eq_zero]
    simpa only [Function.comp_apply, commitPoint, commitment, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using heq
  have inf := (G1.isInfinity_eq_true_iff_toPoint_eq_zero
    (G1.valid_mul G1.valid_generator (toBls (x - y)))).mpr
      ((G1.toPoint_mul_generator _).trans he)
  have hz := (G1.mul_generator_isInfinity_iff _).mp inf
  apply sub_eq_zero.mp
  apply toBls.injective
  simpa only [map_zero] using hz

private theorem sum_commitments (xs coeffs : List Fr) :
    (List.zipWith (fun (x coeff : Fr) => x.val • G1.toPoint (commitG1 coeff)) xs coeffs).sum =
      G1.toPoint (commitG1 ((List.zipWith (· * ·) xs coeffs).sum)) := by
  induction xs generalizing coeffs with
  | nil => simp [commitPoint, G1.ofFr_zero]
  | cons x xs ih =>
    cases coeffs with
    | nil => simp [commitPoint, G1.ofFr_zero]
    | cons c cs =>
      simp only [List.zipWith_cons_cons, List.sum_cons]
      rw [ih]
      simp only [commitPoint, map_add, map_mul, G1.ofFr_add, G1.ofFr_mul, toBls_val]

noncomputable def aValue (system : System) (s : Scalars) (v : Var) : Fr :=
  (BellmanQAP.columns system v).1.eval s.tau

noncomputable def bValue (system : System) (s : Scalars) (v : Var) : Fr :=
  (BellmanQAP.columns system v).2.1.eval s.tau

noncomputable def combined (system : System) (s : Scalars) (v : Var) : Fr :=
  let (a, b, c) := BellmanQAP.columns system v
  s.beta * a.eval s.tau + s.alpha * b.eval s.tau + c.eval s.tau

noncomputable def icScalar (system : System) (s : Scalars) (i : Nat) : Fr :=
  combined system s (.primary i) / s.gamma

/-- Public wire 0, the constant, is first. The aux namespace never
    contributes directly to IC. -/
noncomputable def icScalars (system : System) (s : Scalars) : List Fr :=
  (List.range system.primaryCount).map (icScalar system s)

noncomputable def lScalars (system : System) (s : Scalars) : List Fr :=
  (List.range system.auxCount).map fun i => combined system s (.aux i) / s.delta

noncomputable def hScalars (system : System) (s : Scalars) : List Fr :=
  (List.range (BellmanQAP.domainSize system - 1)).map fun i =>
    s.tau ^ i * (BellmanQAP.vanishing system).eval s.tau / s.delta

/-- Bellman lays out primary then auxiliary wires. A and both B queries
    omit identity points without reordering; H, L and IC are dense. -/
def wires (system : System) : List Var :=
  (List.range system.primaryCount).map Var.primary ++ (List.range system.auxCount).map Var.aux

noncomputable def aScalars (system : System) (s : Scalars) : List Fr :=
  ((wires system).map (aValue system s)).filter (· != 0)

noncomputable def bScalars (system : System) (s : Scalars) : List Fr :=
  ((wires system).map (bValue system s)).filter (· != 0)

/-- Equality in the curve groups, not equality of Jacobian coordinates.
    Include beta(G1) and delta(G1) even though verification does not read them. -/
structure KeyMatches (system : System) (s : Scalars) (key : VerifyingKey) : Prop where
  valid : key.Valid
  alpha : G1.toPoint key.alpha = G1.toPoint (commitG1 s.alpha)
  betaG1 : G1.toPoint key.betaG1 = G1.toPoint (commitG1 s.beta)
  betaG2 : G2.toPoint key.beta = G2.toPoint (commitG2 s.beta)
  gamma : G2.toPoint key.gamma = G2.toPoint (commitG2 s.gamma)
  deltaG1 : G1.toPoint key.deltaG1 = G1.toPoint (commitG1 s.delta)
  deltaG2 : G2.toPoint key.delta = G2.toPoint (commitG2 s.delta)
  ic : key.ic.map G1.toPoint = (icScalars system s).map (G1.toPoint ∘ commitG1)

namespace KeyMatches

variable {system : System} {s : Scalars} {key : VerifyingKey}

theorem ic_length (h : KeyMatches system s key) : key.ic.length = system.primaryCount := by
  simpa [icScalars] using congrArg List.length h.ic

/-- This includes the coefficient at index zero; it is not an implicit,
    additional commitment unrelated to the captured constant wire. -/
theorem ic_at (h : KeyMatches system s key) (i : Nat) (hi : i < key.ic.length) :
    G1.toPoint (key.ic[i]) = G1.toPoint (commitG1 (icScalar system s i)) := by
  have atSlot := congrArg (fun ps : List G1.curve.toAffine.Point => ps[i]?) h.ic
  have hp : i < system.primaryCount := h.ic_length ▸ hi
  simpa [icScalars, List.getElem?_eq_getElem, hi, hp] using atSlot

private theorem zip_map_right (f : α → γ → δ) (g : β → γ) (xs : List α) (ys : List β) :
    List.zipWith f xs (ys.map g) = List.zipWith (fun x y => f x (g y)) xs ys := by
  induction xs generalizing ys <;> cases ys <;> simp [*]

/-- The generic ordered Groth16 accumulator uses the R1CS scalar field
    and prepends the constant wire once. Arity is separate, as in
    `Groth16Equation`. -/
theorem icCombination_inputs_commitment (h : KeyMatches system s key) (inputs : List Fr) :
    icCombination key.ic inputs =
      G1.toPoint (commitG1 ((List.zipWith (· * ·) (1 :: inputs) (icScalars system s)).sum)) := by
  unfold icCombination
  rw [← zip_map_right _ G1.toPoint, h.ic, zip_map_right]
  exact sum_commitments _ _

/-- The selected verifier's conventional `icCombination` adds exactly one
    leading one, then pairs each explicit input with the corresponding
    QAP commitment. -/
theorem icCombination_eq {k : SaplingCircuitKind} (i : k.Inputs) (h : KeyMatches system s key) :
    icCombination key.ic (saplingExplicitInputs k i) =
      (List.zipWith (fun (x coeff : Fr) => x.val • G1.toPoint (commitG1 coeff))
        (k.primary i) (icScalars system s)).sum := by
  unfold icCombination SaplingCircuitKind.primary saplingExplicitInputs
  rw [← zip_map_right _ G1.toPoint, h.ic, zip_map_right]
  rfl

/-- The ordered public accumulator is the commitment to the weighted IC
    scalars in the same Fr used by the R1CS. -/
theorem icCombination_commitment {k : SaplingCircuitKind} (i : k.Inputs) (h : KeyMatches system s key) :
    icCombination key.ic (saplingExplicitInputs k i) =
      G1.toPoint (commitG1 ((List.zipWith (· * ·) (k.primary i) (icScalars system s)).sum)) :=
  (h.icCombination_eq i).trans (sum_commitments _ _)

end KeyMatches

/-- The complete algebraic association with a serialized parameter core.
    The historical specialization below this interface fixes which bytes are
    eligible for `raw`, rather than merely asserting existence of some CRS. -/
structure Matches (system : System) (s : Scalars) (key : VerifyingKey)
    (raw : ByteArray) (counts : ParameterWire.Counts) : Prop where
  domain : BellmanQAP.Supported system
  nondegenerate : s.NonDegenerate system
  keyMatches : KeyMatches system s key
  keyPrefix : raw.extract 0 (keySize key.ic.length) = key.encode
  headers : (ParameterWire.layout key.ic.length counts).HasHeaders raw
  lDense : ∀ x ∈ lScalars system s, x ≠ 0
  h : (ParameterWire.layout key.ic.length counts).h.Binds raw
    ((hScalars system s).map (KeyWire.encodeG1 ∘ commitG1))
  l : (ParameterWire.layout key.ic.length counts).l.Binds raw
    ((lScalars system s).map (KeyWire.encodeG1 ∘ commitG1))
  a : (ParameterWire.layout key.ic.length counts).a.Binds raw
    ((aScalars system s).map (KeyWire.encodeG1 ∘ commitG1))
  bG1 : (ParameterWire.layout key.ic.length counts).bG1.Binds raw
    ((bScalars system s).map (KeyWire.encodeG1 ∘ commitG1))
  bG2 : (ParameterWire.layout key.ic.length counts).bG2.Binds raw
    ((bScalars system s).map (KeyWire.encodeG2 ∘ commitG2))

end Zcash.Pools.Sapling.Circuit.BellmanParameters
