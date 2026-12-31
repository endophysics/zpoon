module

public import Zcash.Pools.Sprout.Circuit.Artifact
public import Zcash.Pools.Sapling.Circuit.BellmanParameters
public import Zcash.Primitives.Groth16.SaplingCeremonyWire
public import Zcash.Primitives.Groth16.Sprout
public import Zcash.Primitives.Sha256.Proofs

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.HistoricalSetup

open Zcash.Primitives Zcash.Primitives.Groth16 EthLib.Base
open Zcash.Pools.Sapling (Fr)
open Zcash.Pools.Sapling.Circuit
open EthLib.Cryptography.Bls (G1)

/-- The selected tag-2 capture from the pinned generating verifier's
    ordered JoinSplit synthesis, not a phase-2 transcript digest. -/
def matrixDigest : ByteArray :=
  bytesOfVector (ByteOrder.toBE 32 0x0471baa2cd78a4fbc7c8b135f779e1b2e310b9a12d168ad693b38552b3154bd1)

def matrixSize : Nat := 491661641

/-- The selected Sprout file from the original three-circuit phase 2.
    This SHA-256 covers the entire publication, including the suffix. -/
def parameterDigest : ByteArray :=
  bytesOfVector (ByteOrder.toBE 32 0xb685d700c60328498fbde589c8c7c484c722b788b265b72af448a5bf0ee55b50)

def parameterSize : Nat := 725523612

def contributionCount : Nat := 97

def radixExponent : Nat := 21

def radixDigest : ByteArray :=
  bytesOfVector (ByteOrder.toBE 32 0x90bf83253252120d8162c3c68687ef4c7da94127e2d67683c94a61ac4b471182)

def radixOneDigest : ByteArray :=
  bytesOfVector (ByteOrder.toBE 32 0x0cd121e4f5656b3ba00a1f6d997a4f8b0ebb4876d5671c4db77d37cba7afb2e0)

def transcriptRoot : ByteArray :=
  bytesOfVector (ByteOrder.toBE 64 0x239ca50e59d973a997d6350cb0199803a845fd12587aaeb4cf29249f9d3bcbdd220f90b66a700e277cc752e689b24742dd64dbb8756345ead4cd373c68d10543)

/-- The physical H, L, A, B(G1) and B(G2) header counts, respectively.
    Sparse populations are additionally recomputed from all ordered wires. -/
def counts : ParameterWire.Counts := ⟨2097151, 1956940, 1956950, 515309, 515309⟩

theorem coreEnd_eq : SaplingCeremonyWire.coreEnd (sproutArity + 1) counts = 725470776 := by decide

theorem parameterEnd_eq :
    SaplingCeremonyWire.coreEnd (sproutArity + 1) counts + 68 + 544 * contributionCount =
      parameterSize := by decide

def synthesisRows : Nat := 1989085

def recordedRows : Nat := synthesisRows + (sproutArity + 1)

/-- Drop exactly one density row per primary wire; QAP adds those same rows
    once, followed by its implicit zero padding. -/
def sourceSystem (artifact : Artifact.Validated) : R1CS.System := BellmanQAP.stripDensity artifact.system

structure Dimensions (artifact : Artifact.Validated) : Prop where
  rows : artifact.system.rows.length = recordedRows
  aux : artifact.system.auxCount = counts.l
  density : BellmanQAP.HasDensitySuffix artifact.system

def checkDimensions (artifact : Artifact.Validated) : Bool :=
  artifact.system.rows.length == recordedRows && artifact.system.auxCount == counts.l &&
    BellmanQAP.checkDensitySuffix artifact.system

@[simp] theorem checkDimensions_iff {artifact : Artifact.Validated} :
    checkDimensions artifact = true ↔ Dimensions artifact := by
  simp only [checkDimensions, Bool.and_eq_true, beq_iff_eq, BellmanQAP.checkDensitySuffix_eq_true]
  exact ⟨fun ⟨⟨rows, aux⟩, density⟩ => ⟨rows, aux, density⟩, fun h => ⟨⟨h.rows, h.aux⟩, h.density⟩⟩

theorem Dimensions.sourceRows {artifact : Artifact.Validated} (d : Dimensions artifact) :
    (sourceSystem artifact).rows.length = synthesisRows := by
  simp [sourceSystem, BellmanQAP.stripDensity, List.length_take, d.rows, artifact.primaryCount,
    recordedRows, synthesisRows, sproutArity]

theorem Dimensions.domainExponent {artifact : Artifact.Validated} (d : Dimensions artifact) :
    BellmanQAP.domainExponent (sourceSystem artifact) = radixExponent := by
  change Nat.clog 2 ((sourceSystem artifact).rows.length + artifact.system.primaryCount) = radixExponent
  rw [d.sourceRows, artifact.primaryCount]
  decide

theorem Dimensions.supported {artifact : Artifact.Validated} (d : Dimensions artifact) :
    BellmanQAP.Supported (sourceSystem artifact) := by
  rw [BellmanQAP.Supported, d.domainExponent]
  decide

theorem Dimensions.hCount {artifact : Artifact.Validated} (d : Dimensions artifact) :
    counts.h = BellmanQAP.domainSize (sourceSystem artifact) - 1 := by
  rw [BellmanQAP.domainSize, d.domainExponent]
  decide

theorem Dimensions.padding {artifact : Artifact.Validated} (d : Dimensions artifact) :
    BellmanQAP.domainSize (sourceSystem artifact) - artifact.system.rows.length = 108057 := by
  rw [BellmanQAP.domainSize, d.domainExponent, d.rows]
  decide

/-- Independent satisfaction/QAP equivalence on the *recorded* matrix. In
    particular, the constant-one convention is part of `assignment.Fits`. -/
theorem Dimensions.satisfied_iff_dvd {artifact : Artifact.Validated} (d : Dimensions artifact)
    (assignment : R1CS.Assignment) :
    R1CS.Satisfied artifact.system assignment ↔ assignment.Fits artifact.system ∧
      BellmanQAP.vanishing (sourceSystem artifact) ∣ BellmanQAP.residual (sourceSystem artifact) assignment := by
  simpa [sourceSystem, artifact.wellFormed] using
    BellmanQAP.recorded_satisfied_iff_dvd artifact.system assignment d.density d.supported

/-- The original public wire admission, not a setup-algebra conclusion. The
    complete phase-2 parse admits every point, including subgroup and finite
    checks, and consumes the original serialized contribution suffix. -/
structure PublicCertificate (key : SelectedSproutKey) (artifact : Artifact.Validated) (raw : ByteArray) : Prop where
  matrixHash : (Sha256.Model.hash artifact.bytes).val = matrixDigest
  matrixSize : artifact.bytes.size = HistoricalSetup.matrixSize
  parameterHash : (Sha256.Model.hash raw).val = parameterDigest
  fullSize : raw.size = parameterSize
  keyPrefix : raw.extract 0 (keySize (sproutArity + 1)) = key.key.encode
  dimensions : Dimensions artifact
  phase2 : ∃ final : SaplingCeremonyWire.Phase2 raw (sproutArity + 1) counts,
    SaplingCeremonyWire.readPhase2 (sproutArity + 1) counts raw = .ok final ∧
      final.key = key.key ∧ final.contributionCount = contributionCount

theorem PublicCertificate.readKey {key : SelectedSproutKey} {artifact : Artifact.Validated} {raw : ByteArray}
    (h : PublicCertificate key artifact raw) : KeyWire.read (sproutArity + 1) raw = .ok key.key :=
  KeyWire.read_iff.mpr ⟨key.valid, key.arity, h.keyPrefix.symm⟩

/-- The original parameter key prefix consumes exactly the deployed
    standalone key's length and consumes none of the proving parameters. -/
theorem PublicCertificate.decodeKeyPrefix {key : SelectedSproutKey}
    {artifact : Artifact.Validated} {raw : ByteArray} (h : PublicCertificate key artifact raw) :
    Groth16.decodeKeyPrefix (sproutArity + 1) raw = .ok (key.key, sproutKeyBytes.size) := by
  have within : keySize (sproutArity + 1) ≤ raw.size := by rw [h.fullSize]; decide
  refine decodeKeyPrefix_iff.mpr ⟨key.valid, key.arity, sproutKeyBytes_size,
    raw.extract (keySize (sproutArity + 1)) raw.size, ?_⟩
  exact ((Wire.join h.keyPrefix.symm rfl (Nat.zero_le _) within).trans ByteArray.extract_zero_size).symm

/-- The independently specified algebraic content: one joint set of
    nondegenerate scalars for all six fixed key fields, the dense IC, H and L,
    and ordered sparse A, B(G1) and B(G2) of this exact matrix and file.
    The generating phase 2 starts with the G2 generator as gamma and only
    rescales delta and H/L. The checker verifies unit gamma explicitly. -/
def Algebraic (key : SelectedSproutKey) (artifact : Artifact.Validated) (raw : ByteArray) : Prop :=
  ∃ scalars : BellmanParameters.Scalars, scalars.gamma = 1 ∧
    BellmanParameters.Matches (sourceSystem artifact) scalars key.key raw counts

/-- A setup association on the immutable deployed key and a particular
    validated circuit, through the identified complete historical file.
    No ceremony erasure, capture fidelity or knowledge extraction is implied. -/
def Association (key : SelectedSproutKey) (artifact : Artifact.Validated) : Prop :=
  ∃ raw, PublicCertificate key artifact raw ∧ Algebraic key artifact raw

/-- The algebraic witness used for the proving queries also accounts for the
    exact accumulator of the original-proof verifier. The list passed to that
    verifier is unmodified: only the verifier's own leading one is added. -/
theorem Algebraic.icCombination_commitment {key : SelectedSproutKey} {artifact : Artifact.Validated}
    {raw : ByteArray} (h : Algebraic key artifact raw) (inputs : List Fr) :
    ∃ scalars : BellmanParameters.Scalars, scalars.gamma = 1 ∧
      BellmanParameters.Matches (sourceSystem artifact) scalars key.key raw counts ∧
      icCombination key.key.ic inputs = G1.toPoint (BellmanParameters.commitG1
        ((List.zipWith (· * ·) (1 :: inputs) (BellmanParameters.icScalars (sourceSystem artifact) scalars)).sum)) := by
  obtain ⟨s, gamma, core⟩ := h
  exact ⟨s, gamma, core, core.keyMatches.icCombination_inputs_commitment inputs⟩

end Zcash.Pools.Sprout.Circuit.HistoricalSetup
