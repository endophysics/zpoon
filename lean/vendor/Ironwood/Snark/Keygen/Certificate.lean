import Ironwood.Snark.Keygen.CertificateStructure
import Ironwood.Snark.Keygen.CertificateLagrangeHead
import Ironwood.Snark.Keygen.CertificateArithmetic
import Ironwood.Snark.Keygen.CertificateFixedRows
import Ironwood.Snark.Keygen.CertificatePermutationRows
import Mathlib.Util.AssertNoSorry

/-!
# Concrete certificate for the derived Action verifying key

`CertificateStructure` checks the scalars and all constraint-system fields in the
kernel. `CertificateLagrangeHead` checks the first Lagrange generator in the kernel
by reducing its constant-coefficient MSM to a group sum and a scalar multiplication.

`CertificateArithmetic` checks every remaining Lagrange generator and every fixed
and permutation commitment. The compiler row bindings, inverse scalar transforms,
projective windows, and final affine points are checked separately in the kernel.
Ordinary clients need only the generic keygen pipeline.
-/

namespace Zcash.Snark.Keygen

open Zcash.Arithmetic (commitInvDftNatWith commitInvDftNatWith_eq commitNatPre commitNatPre_eq
  deltaFp derivedUrsGLagrange lagrangeRow lagrangeRow_length omegaOf take_derivedUrsGLagrange_natPre)

open Zcash.Snark
open Zcash.Snark.Fixture
open Halo2
open Zcash.Circuits.Action (actionCircuit actionCircuit_shape_eq)
open CompElliptic.Curves.Pasta

/-- The Action circuit's proof-shape parameters at an arbitrary bundle size.  The proof count is
the number of Actions carried by the Halo 2 proof; the five multiopen point sets are protocol
constant. -/
def actionProofParamsFor (numProofs : ℕ) : ProofParams :=
  { numProofs, numPointSets := 5 }

/-- The captured fixture's one-Action proof-shape parameters. Consensus-sized capstones
transport the circuit-owned fields of the same certificate rather than re-running key generation. -/
def actionProofParams : ProofParams := actionProofParamsFor 1

@[simp] theorem actionProofParamsFor_numProofs (numProofs : ℕ) :
    (actionProofParamsFor numProofs).numProofs = numProofs := rfl

@[simp] theorem actionProofParamsFor_numPointSets (numProofs : ℕ) :
    (actionProofParamsFor numProofs).numPointSets = 5 := rfl

@[simp] theorem actionProofParamsFor_one : actionProofParamsFor 1 = actionProofParams := rfl

/-- The per-column committer: the scalar inverse DFT and a monomial MSM. -/
private def commitProj : List Fp → G :=
  commitInvDftNatWith Fast.Msm.defaultWindow capturedURS.k capturedURS.w actionMonomialBasis

/-- The derived Lagrange URS prefix the bundle cross-checks: one monomial MSM per generator
of the closed coefficient row `n⁻¹·ω^(−j·t)`. -/
private def lagrangeBasis : List G :=
  List.ofFn fun j : Fin capturedUrsGLagrange.length =>
    commitNatPre Fast.Msm.defaultWindow 0 actionMonomialBasis
      (lagrangeRow capturedURS.k (j : ℕ))

private def lagrangeTail : List G :=
  List.ofFn fun j : Fin (capturedUrsGLagrange.length - 1) =>
    commitNatPre Fast.Msm.defaultWindow 0 actionMonomialBasis
      (lagrangeRow capturedURS.k (j.val + 1))

set_option maxRecDepth 10000 in
private theorem lagrangeBasis_eq_cons :
    lagrangeBasis = capturedPoint 2050 :: lagrangeTail := by
  change (List.ofFn fun j : Fin (9 + 1) =>
    commitNatPre Fast.Msm.defaultWindow 0 actionMonomialBasis (lagrangeRow capturedURS.k j.val)) = _
  rw [List.ofFn_succ]
  refine congrArg₂ List.cons ?_ rfl
  change commitNatPre Fast.Msm.defaultWindow 0 actionMonomialBasis (lagrangeRow capturedURS.k 0) = _
  rw [actionMonomialBasis, commitNatPre_eq _ (by decide) _ _ _
    (by rw [lagrangeRow_length, List.length_ofFn])]
  exact actionLagrangeHead_eq

/-- The pinned constraint-system projection used by the original certificate statement. -/
private def actionPinned : PinnedConstraintSystem Fp :=
  actionCircuit.pinnedCS

/--
The certificate's evaluation-shared spelling of the Action permutation chunks.
The theorem immediately below identifies it with the public verifier-CS view.
-/
private def actionPermutationChunks :
    List (List (ColumnRef × ℕ)) :=
  let reference : AnyColumn → ColumnRef := fun column =>
    match column.kind with
    | .advice =>
        .advice (actionPinned.adviceQueryLayout.findIdx
          (· = (column.index, 0)))
    | .fixed =>
        .fixed (actionPinned.fixedQueryLayout.findIdx
          (· = (column.index, 0)))
    | .instance =>
        .instance (actionPinned.instanceQueryLayout.findIdx
          (· = (column.index, 0)))
  ((actionCircuit.constraintSystem.permutationColumns.map
    reference).zipIdx).toChunks actionCircuit.constraintSystem.chunkLen

/-- The evaluation-shared certificate computation is the circuit-owned
verifier permutation layout. -/
private theorem actionPermutationChunks_eq_verifierCS :
    actionPermutationChunks =
      actionCircuit.verifierCS.permutationChunks := by
  simp only [actionPermutationChunks, TopLevelCircuit.verifierCS,
    actionPinned, TopLevelCircuit.chunkLen,
    TopLevelCircuit.permutationColumns]
  apply congrArg (fun references : List ColumnRef =>
    references.zipIdx.toChunks
      actionCircuit.constraintSystem.chunkLen)
  apply List.map_congr_left
  intro column _
  cases column.kind <;> rfl


/-- A fieldwise equality across a `CircuitShape` transport reconstructs equality of
the dependent verifying-key records. -/
private theorem verifyingKey_eq_cast_of_fields
    {s₁ s₂ : CircuitShape} {F G : Type*}
    (hshape : s₁ = s₂)
    (left : VerifyingKey s₁ F G)
    (right : VerifyingKey s₂ F G)
    (omega : left.omega = right.omega)
    (n : left.n = right.n)
    (blindingFactors : left.blindingFactors = right.blindingFactors)
    (delta : left.delta = right.delta)
    (chunkLen : left.chunkLen = right.chunkLen)
    (gates : left.gates = right.gates)
    (instanceQueryLayout :
      left.instanceQueryLayout = right.instanceQueryLayout)
    (adviceQueryLayout :
      left.adviceQueryLayout = right.adviceQueryLayout)
    (fixedQueryLayout :
      left.fixedQueryLayout = right.fixedQueryLayout)
    (fixedCommitment :
      left.fixedCommitment = right.fixedCommitment)
    (permutationCommonCommitment :
      ∀ column,
        left.permutationCommonCommitment column =
          right.permutationCommonCommitment
            (Fin.cast
              (congrArg CircuitShape.numPermutationColumns hshape)
              column))
    (permutationChunks :
      left.permutationChunks = right.permutationChunks)
    (lookupInputExprs :
      ∀ lookup,
        left.lookupInputExprs lookup =
          right.lookupInputExprs
            (Fin.cast (congrArg CircuitShape.numLookups hshape) lookup))
    (lookupTableExprs :
      ∀ lookup,
        left.lookupTableExprs lookup =
          right.lookupTableExprs
            (Fin.cast (congrArg CircuitShape.numLookups hshape) lookup)) :
    hshape ▸ left = right := by
  cases hshape
  have permutationCommonCommitment' :
      left.permutationCommonCommitment =
        right.permutationCommonCommitment :=
    funext fun column => by
      simpa using permutationCommonCommitment column
  have lookupInputExprs' :
      left.lookupInputExprs = right.lookupInputExprs :=
    funext fun lookup => by
      simpa using lookupInputExprs lookup
  have lookupTableExprs' :
      left.lookupTableExprs = right.lookupTableExprs :=
    funext fun lookup => by
      simpa using lookupTableExprs lookup
  have hkey : left = right := by
    cases left
    cases right
    simp_all
  simpa only using hkey

set_option maxRecDepth 10000 in
/-- The original field-by-field deployment equality, assembled from the independent
structure, Lagrange basis, and commitment checks. -/
theorem certificate :
    (lagrangeBasis.take capturedUrsGLagrange.length,
      fixedCommitmentsSeqWith commitProj
        actionCircuit.fixedRows,
      permutationCommitmentsSeqWith commitProj
        actionCircuit.domainExponent
        actionCircuit.constraintSystem
        (actionCircuit.operations),
      (omegaOf actionCircuit.domainExponent,
        2 ^ actionCircuit.domainExponent,
        actionCircuit.constraintSystem.blindingFactors, deltaFp,
        actionCircuit.constraintSystem.chunkLen),
      actionPinned.gates.map RichExpression.toExpr,
      (actionPinned.instanceQueryLayout,
        actionPinned.adviceQueryLayout,
        actionPinned.fixedQueryLayout),
      actionPermutationChunks,
      (List.ofFn fun lookup : Fin shape.numLookups =>
          (actionPinned.lookupInputExprs.getD lookup.val []).map
            RichExpression.toExpr,
       List.ofFn fun lookup : Fin shape.numLookups =>
          (actionPinned.lookupTableExprs.getD lookup.val []).map
            RichExpression.toExpr))
    = (capturedUrsGLagrange,
       capturedFixedCommitments,
       capturedPermutationCommonCommitments,
       (vk.omega, vk.n, vk.blindingFactors, vk.delta, vk.chunkLen),
       vk.gates,
       (vk.instanceQueryLayout, vk.adviceQueryLayout, vk.fixedQueryLayout),
       vk.permutationChunks,
       (List.ofFn vk.lookupInputExprs, List.ofFn vk.lookupTableExprs)) := by
  have hprefix : lagrangeBasis.take capturedUrsGLagrange.length = capturedUrsGLagrange := by
    have hlen : lagrangeBasis.length = capturedUrsGLagrange.length := List.length_ofFn
    rw [List.take_of_length_le hlen.le, lagrangeBasis_eq_cons,
      show lagrangeTail = capturedUrsGLagrange.drop 1 from actionLagrangeTailChecked]
    rfl
  have hfixed : fixedCommitmentsSeqWith commitProj actionCircuit.fixedRows =
      capturedFixedCommitments := by
    rw [fixedCommitmentsSeqWith, actionFixedRows_eq_witness]
    exact actionFixedCommitmentsChecked
  have hpermutation : permutationCommitmentsSeqWith commitProj actionCircuit.domainExponent
      actionCircuit.constraintSystem actionCircuit.operations = capturedPermutationCommonCommitments := by
    rw [permutationCommitmentsSeqWith, actionPermutationRows_eq_witness]
    exact actionPermutationCommitmentsChecked
  exact Prod.ext hprefix <| Prod.ext hfixed <|
    Prod.ext hpermutation <| Prod.ext actionKeyScalars_eq <|
    Prod.ext actionKeyGates_eq <| Prod.ext actionKeyQueryLayouts_eq <|
    Prod.ext (actionPermutationChunks_eq_verifierCS.trans actionKeyPermutationChunks_eq)
      actionKeyLookupExprs_eq

/-- The fixture's full proof shape is the Action circuit shape combined with the captured
proof parameters. -/
theorem actionShape_eq_fixtureShape :
    actionCircuit.shape.withProofParams actionProofParams = shape := by
  rw [actionCircuit_shape_eq]
  rfl

/-- Changing the bundle size changes only the `numProofs` field of the captured Action shape.
This follows definitionally from the reduced circuit shape and proof parameters. -/
theorem actionShapeFor_eq_fixtureShape (numProofs : ℕ) :
    actionCircuit.shape.withProofParams (actionProofParamsFor numProofs) =
      { Zcash.Snark.Fixture.shape with numProofs := numProofs } := by
  rw [← actionShape_eq_fixtureShape]
  simp only [Halo2.CircuitShape.withProofParams, actionProofParamsFor, actionProofParams]

/-- The circuit-owned portion of the captured fixture shape is exactly the Action circuit's
derived shape. -/
theorem actionCircuitShape_eq_fixtureCircuitShape :
    actionCircuit.shape = shape.toCircuitShape := by
  rw [actionCircuit_shape_eq]
  rfl

/-- The keygen domain exponent the columns are built at is the captured URS's `k`, so the
column length the commitment families produce is the domain the committer's inverse DFT runs
over. The circuit side comes from the proved planner trace; the capture merely records `k = 11`. -/
private theorem domainExponent_eq :
    actionCircuit.domainExponent = capturedURS.k := by
  rw [TopLevelCircuit.domainExponent, actionCircuit_shape_eq]
  rfl

set_option maxRecDepth 1000000 in
/-- **The bundle's per-column committer IS the pipeline's affine default at the derived
Lagrange basis**, on every full-domain column: `commitInvDftNatWith_eq` is the
bilinearity theorem with the kernel MSM on the group half. -/
private theorem committer_eq (l : List Fp)
    (hl : l.length = actionCircuit.n) :
    commitProj l = Fast.Msm.commitLagrangeFastWith Fast.Msm.defaultWindow capturedURS.w
      (derivedUrsGLagrange capturedURS) l := by
  rw [Fast.Msm.commitLagrangeFastWith_eq _ (by decide)]
  simp only [commitProj, actionMonomialBasis]
  rw [commitInvDftNatWith_eq Fast.Msm.defaultWindow (by decide)
    capturedURS (by decide) l
      (by
        rw [hl, actionCircuit.n_eq_two_pow_domainExponent,
          domainExponent_eq])]

/-- Every Clean-compiled Action fixed row spans the full evaluation domain. -/
private theorem fixedRowLength (row : List Fp)
    (hrow : row ∈ actionCircuit.fixedRows) :
    row.length = actionCircuit.n := by
  obtain ⟨column, hcolumn, rfl⟩ := List.mem_iff_getElem.mp hrow
  have hcolumn' :
      column < actionCircuit.fixedColumnCount := by
    simpa only [actionCircuit.fixedRows_length] using hcolumn
  have hlength :=
    actionCircuit.fixedRows_getD_length column hcolumn'
  rwa [List.getD_eq_getElem _ _ hcolumn] at hlength

set_option maxRecDepth 1000000 in
/-- The derived Lagrange URS reproduces the captured 10-generator prefix. -/
theorem derivedUrsGLagrange_prefix_eq :
    (derivedUrsGLagrange capturedURS).take capturedUrsGLagrange.length
      = capturedUrsGLagrange := by
  have h := certificate
  simp only [Prod.mk.injEq] at h
  have h1 := h.1
  simp only [lagrangeBasis, actionMonomialBasis] at h1
  rw [List.take_of_length_le (by simp)] at h1
  rw [take_derivedUrsGLagrange_natPre Fast.Msm.defaultWindow (by decide) capturedURS
    (by decide) capturedUrsGLagrange.length (by decide)]
  exact h1

set_option maxRecDepth 1000000 in
/-- The derived fixed-column commitments are the captured ones. -/
theorem derivedFixedCommitments_eq :
    actionCircuit.fixedCommitments capturedURS =
      capturedFixedCommitments := by
  have h := certificate
  simp only [Prod.mk.injEq] at h
  have hfc := h.2.1
  rw [fixedCommitmentsSeqWith_congr
      actionCircuit.fixedRows
      (fun row hrow => committer_eq row (fixedRowLength row hrow)),
    fixedCommitmentsSeqWith_eq] at hfc
  simp only [fixedCommitmentsWith] at hfc
  simp only [Halo2.TopLevelCircuit.fixedCommitments]
  exact hfc

set_option maxRecDepth 1000000 in
/-- The derived permutation common commitments are the captured ones. -/
theorem derivedPermutationCommonCommitments_eq :
    actionCircuit.permutationCommitments capturedURS
      = capturedPermutationCommonCommitments := by
  have h := certificate
  simp only [Prod.mk.injEq] at h
  have hpc := h.2.2.1
  rw [permutationCommitmentsSeqWith_congr _ _ _ committer_eq,
    permutationCommitmentsSeqWith_eq] at hpc
  simp only [Halo2.TopLevelCircuit.permutationCommitments,
    permutationCommitmentsOf]
  exact hpc

set_option maxRecDepth 1000000 in
/-- **`vk = actionCircuit.toVerifierKey capturedURS`**
— the captured Orchard Action verifying key is the closed circuit's derived verifying
key, transported only along the equality of their circuit-owned shapes. -/
theorem vk_eq_toVerifierKey :
    vk = actionCircuitShape_eq_fixtureCircuitShape
      ▸ actionCircuit.toVerifierKey capturedURS := by
  have h := certificate
  simp only [Prod.mk.injEq] at h
  obtain ⟨-, -, -, ⟨ho, hn, hb, hd, hc⟩, hg,
    ⟨hiq, haq, hfq⟩, hpch, ⟨hli, hlt⟩⟩ := h
  symm
  apply verifyingKey_eq_cast_of_fields actionCircuitShape_eq_fixtureCircuitShape
  · simpa only [actionCircuit.toVerifierKey_omega, TopLevelCircuit.omega,
      Zcash.Arithmetic.pastaDomain_omega_eq] using ho
  · simpa only [actionCircuit.toVerifierKey_n,
      actionCircuit.n_eq_two_pow_domainExponent] using hn
  · simpa only [actionCircuit.toVerifierKey_blindingFactors,
      TopLevelCircuit.blindingFactors] using hb
  · simpa only [actionCircuit.toVerifierKey_delta] using hd
  · simpa only [actionCircuit.toVerifierKey_chunkLen,
      TopLevelCircuit.chunkLen] using hc
  · simpa only [actionCircuit.toVerifierKey_gates,
      actionCircuit.verifierCS_gates, actionPinned] using hg
  · simpa only [actionCircuit.toVerifierKey_instanceQueryLayout,
      TopLevelCircuit.instanceQueryLayout, actionPinned] using hiq
  · simpa only [actionCircuit.toVerifierKey_adviceQueryLayout,
      TopLevelCircuit.adviceQueryLayout, actionPinned] using haq
  · simpa only [actionCircuit.toVerifierKey_fixedQueryLayout,
      TopLevelCircuit.fixedQueryLayout, actionPinned] using hfq
  · funext column
    rw [actionCircuit.toVerifierKey_fixedCommitment,
      derivedFixedCommitments_eq]
    simp only [Fixture.vk]
  · intro column
    refine (actionCircuit.toVerifierKey_permutationCommonCommitment capturedURS column).trans ?_
    rw [derivedPermutationCommonCommitments_eq]
    simp only [Fixture.vk, Fin.val_cast]
  · rw [actionCircuit.toVerifierKey_permutationChunks,
      ← actionPermutationChunks_eq_verifierCS]
    exact hpch
  · intro lookup
    refine (actionCircuit.toVerifierKey_lookupInputExprs capturedURS lookup).trans
      ((actionCircuit.verifierCS_lookupInputExprs lookup).trans ?_)
    have hlookup := congrFun (List.ofFn_inj.mp hli)
      (Fin.cast
        (congrArg CircuitShape.numLookups actionCircuitShape_eq_fixtureCircuitShape)
        lookup)
    simpa only [actionPinned, Fin.val_cast] using hlookup
  · intro lookup
    refine (actionCircuit.toVerifierKey_lookupTableExprs capturedURS lookup).trans
      ((actionCircuit.verifierCS_lookupTableExprs lookup).trans ?_)
    have hlookup := congrFun (List.ofFn_inj.mp hlt)
      (Fin.cast
        (congrArg CircuitShape.numLookups actionCircuitShape_eq_fixtureCircuitShape)
        lookup)
    simpa only [actionPinned, Fin.val_cast] using hlookup

assert_no_sorry certificate
assert_no_sorry vk_eq_toVerifierKey

end Zcash.Snark.Keygen
