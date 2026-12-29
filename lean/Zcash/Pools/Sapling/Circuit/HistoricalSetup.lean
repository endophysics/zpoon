module

public import Zcash.Pools.Sapling.Circuit.Artifact
public import Zcash.Pools.Sapling.Circuit.BellmanParameters
public import Zcash.Primitives.Groth16.SetupKeyChecks
public import Zcash.Primitives.Sha256.Proofs

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.HistoricalSetup

open Zcash.Primitives Zcash.Primitives.Groth16 EthLib.Base

/-- Pinned Linux recorder outputs, not the historical ceremony's transcript. -/
def matrixDigest : SaplingCircuitKind → ByteArray
  | .spend => bytesOfVector (ByteOrder.toBE 32 0x40df6ee9d33970dd05acdeb817715e910c806c751a4110dbad45f26c33938c6b)
  | .output => bytesOfVector (ByteOrder.toBE 32 0x007721a9218fbe9fc4108a9bcc1838cdeab1fbd75e03168fd1d54c1523f267a4)

/-- The selected historical profile's SHA256 of the entire parameter file,
    including its ceremony suffix. The prefix is also compared directly. -/
def parameterDigest : SaplingCircuitKind → ByteArray
  | .spend => bytesOfVector (ByteOrder.toBE 32 0x8e48ffd23abb3a5fd9c5589204f32d9c31285a04b78096ba40a79b75677efc13)
  | .output => bytesOfVector (ByteOrder.toBE 32 0x2f0ebbcbb9bb0bcffe95a397e7eba89c29eb4dde6191c339db88570e3f3fb0e4)

def parameterSize : SaplingCircuitKind → Nat
  | .spend => 47958396
  | .output => 3592860

/-- Counts read from the selected files (not a derivation of A/B sparsity).
    H/L are independently cross-checked against the matrix dimensions. -/
def counts : SaplingCircuitKind → ParameterWire.Counts
  | .spend => ⟨131071, 98638, 85390, 61300, 61300⟩
  | .output => ⟨8191, 7821, 6298, 4850, 4850⟩

/-- Offline public admission, separate from individual proof verification.
    Hash equality means digest binding, not a proof of hash injectivity,
    historical compiler fidelity, or correctness of the ceremony. -/
structure PublicCertificate {k : SaplingCircuitKind} (key : SelectedKey k)
    (artifact : Artifact.Validated k) (raw : ByteArray) : Prop where
  matrixHash : (Sha256.Model.hash artifact.bytes).val = matrixDigest k
  parameterHash : (Sha256.Model.hash raw).val = parameterDigest k
  fullSize : raw.size = parameterSize k
  keyPrefix : raw.extract 0 (keySize (k.arity + 1)) = key.key.encode
  headers : (ParameterWire.layout (k.arity + 1) (counts k)).HasHeaders raw
  density : BellmanQAP.HasDensitySuffix artifact.system
  hCount : (counts k).h = BellmanQAP.domainSize (BellmanQAP.stripDensity artifact.system) - 1
  lCount : (counts k).l = artifact.system.auxCount
  fixedKey : SetupKeyChecks.Holds key.key

def check {k : SaplingCircuitKind} (key : SelectedKey k)
    (artifact : Artifact.Validated k) (raw : ByteArray) : Bool :=
  raw.size == parameterSize k &&
    raw.extract 0 (keySize (k.arity + 1)) == selectedBytes k &&
    (ParameterWire.layout (k.arity + 1) (counts k)).checkHeaders raw &&
    BellmanQAP.checkDensitySuffix artifact.system &&
    (counts k).h == BellmanQAP.domainSize (BellmanQAP.stripDensity artifact.system) - 1 &&
    (counts k).l == artifact.system.auxCount &&
    (Sha256.hash artifact.bytes).val == matrixDigest k &&
    (Sha256.hash raw).val == parameterDigest k &&
    SetupKeyChecks.check key.key

@[simp] theorem check_iff {k : SaplingCircuitKind} {key : SelectedKey k}
    {artifact : Artifact.Validated k} {raw : ByteArray} :
    check key artifact raw = true ↔ PublicCertificate key artifact raw := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, ParameterWire.Layout.checkHeaders_eq_true,
    BellmanQAP.checkDensitySuffix_eq_true, Sha256.hash_eq_model, ← key.exactBytes, SetupKeyChecks.check_iff key.valid]
  exact ⟨fun ⟨⟨⟨⟨⟨⟨⟨⟨sz, keyBytes⟩, headers⟩, density⟩, hc⟩, lc⟩, matrix⟩, params⟩, fixed⟩ =>
      ⟨matrix, params, sz, keyBytes, headers, density, hc, lc, fixed⟩,
    fun h => ⟨⟨⟨⟨⟨⟨⟨⟨h.fullSize, h.keyPrefix⟩, h.headers⟩, h.density⟩, h.hCount⟩, h.lCount⟩,
      h.matrixHash⟩, h.parameterHash⟩, h.fixedKey⟩⟩

/-- The exact algebraic residual for publicly admitted bytes. Historical
    phase 2 leaves gamma equal to the standard G2 generator (unit gamma).
    No scalar witness is constructed by admission. -/
def Algebraic {k : SaplingCircuitKind} (key : SelectedKey k)
    (artifact : Artifact.Validated k) (raw : ByteArray) : Prop :=
  ∃ scalars : BellmanParameters.Scalars, scalars.gamma = 1 ∧
    BellmanParameters.Matches (BellmanQAP.stripDensity artifact.system) scalars key.key raw (counts k)

/-- Fixed production association. In particular its existential parameter
    core is pinned to the historical file, not to an arbitrary CRS chosen
    after seeing an accepted proof. -/
def Association {k : SaplingCircuitKind} (key : SelectedKey k)
    (artifact : Artifact.Validated k) : Prop :=
  ∃ raw, PublicCertificate key artifact raw ∧ Algebraic key artifact raw

theorem PublicCertificate.associate {k : SaplingCircuitKind} {key : SelectedKey k}
    {artifact : Artifact.Validated k} {raw : ByteArray} (publicFacts : PublicCertificate key artifact raw)
    (algebraic : Algebraic key artifact raw) : Association key artifact :=
  ⟨raw, publicFacts, algebraic⟩

theorem PublicCertificate.supported {k : SaplingCircuitKind} {key : SelectedKey k}
    {artifact : Artifact.Validated k} {raw : ByteArray} (publicFacts : PublicCertificate key artifact raw) :
    BellmanQAP.Supported (BellmanQAP.stripDensity artifact.system) := by
  have hc := publicFacts.hCount
  have hcount : (counts k).h < 2 ^ 31 := by cases k <;> decide
  have hsize : BellmanQAP.domainSize (BellmanQAP.stripDensity artifact.system) ≤ 2 ^ 31 := by omega
  have hexp : BellmanQAP.domainExponent (BellmanQAP.stripDensity artifact.system) ≤ 31 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hsize
  exact Nat.lt_succ_of_le hexp

/-- Apply the reduction to exactly the selected recorder matrix. This
    theorem does not assume the algebraic association of the key: the
    recorder already emitted density rows and the padded sizes are checked. -/
theorem PublicCertificate.satisfied_iff_dvd {k : SaplingCircuitKind} {key : SelectedKey k}
    {artifact : Artifact.Validated k} {raw : ByteArray} (publicFacts : PublicCertificate key artifact raw)
    (assignment : R1CS.Assignment) :
    R1CS.Satisfied artifact.system assignment ↔ assignment.Fits artifact.system ∧
      BellmanQAP.vanishing (BellmanQAP.stripDensity artifact.system) ∣
        BellmanQAP.residual (BellmanQAP.stripDensity artifact.system) assignment := by
  simpa [artifact.wellFormed] using
    BellmanQAP.recorded_satisfied_iff_dvd artifact.system assignment publicFacts.density publicFacts.supported

end Zcash.Pools.Sapling.Circuit.HistoricalSetup
