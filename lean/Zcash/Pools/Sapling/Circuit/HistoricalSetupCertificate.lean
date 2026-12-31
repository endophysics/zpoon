module

public import Zcash.Pools.Sapling.Circuit.HistoricalSetupCertified
public import Zcash.Pools.Sapling.Circuit.BellmanSetupPhase2
public import Zcash.Primitives.Groth16.SaplingCeremonyChallenge

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.HistoricalSetup

open Zcash.Primitives Zcash.Primitives.Groth16 EthLib.Base
open SaplingCeremonyWire BellmanSetupPairing BellmanSetupPhase2

/-- The coordinator's archived radices for the two selected circuits. -/
def radixExponent : SaplingCircuitKind → Nat
  | .spend => 17
  | .output => 13

def radixDigest : SaplingCircuitKind → ByteArray
  | .spend => bytesOfVector (ByteOrder.toBE 32 0x1bb2de121836af52ab572d16a4310f2d6ef7bf1015398266786dd123ef1ca1e2)
  | .output => bytesOfVector (ByteOrder.toBE 32 0xa20e6c6a9934dc43f7d77121ee6214c7ee564789d1b9736174d881091da11387)

def radixOneDigest : ByteArray :=
  bytesOfVector (ByteOrder.toBE 32 0x0cd121e4f5656b3ba00a1f6d997a4f8b0ebb4876d5671c4db77d37cba7afb2e0)

inductive Error where
  | key (cause : DecodeError)
  | matrix (cause : Artifact.Error)
  | publicAdmission
  | radixIdentity
  | radixOneIdentity
  | radixWire (cause : SaplingCeremonyWire.Error)
  | radixOneWire (cause : SaplingCeremonyWire.Error)
  | parameterWire (cause : SaplingCeremonyWire.Error)
  | radixCoherence
  | queryAssociation
  | initialCoreHash
  | contributionCount
  | contribution (cause : BellmanSetupTranscript.Error)
  | finalDelta
  deriving Repr

/-- Offline certification over the complete original bytes. No scalar,
    randomized check result, or caller-supplied algebraic premise enters this
    function. An optional exact evaluator uses the same logical equations. -/
@[no_expose] def certify {k : SaplingCircuitKind} (key : SelectedKey k) (artifact : Artifact.Validated k)
    (raw radix radixOne : ByteArray) (eval : Evaluator := .lean) :
    Except Error (PLift (Certified key artifact raw)) := do
  if admitted : HistoricalSetup.check key artifact raw = true then
    let facts := check_iff.mp admitted
    if (Sha256.hash radix).val != radixDigest k then throw .radixIdentity
    if (Sha256.hash radixOne).val != radixOneDigest then throw .radixOneIdentity
    let b ← (readPhase1 (radixExponent k) radix).mapError .radixWire
    let m1 ← (readPhase1 1 radixOne).mapError .radixOneWire
    let final ← (readPhase2 (k.arity + 1) (counts k) raw).mapError .parameterWire
    if final.contributionCount != 97 then throw .contributionCount
    let p := points b m1
    let f := finalPoints final
    let sys := BellmanQAP.stripDensity artifact.system
    if radixOK : BellmanSetupBasis.check p sys eval = true then
      let q := BellmanSetupQueries.compute sys p.l1 p.l2 p.alpha1 p.beta1
      if coreOK : BellmanSetupCore.check p q f raw (counts k) eval = true then
        if final.csHash != BellmanSetupTranscript.digest
            (initialCore p.alpha p.betaG1 p.betaG2 p.h q) then throw .initialCoreHash
        let rs := records final
        let step ← (BellmanSetupTranscript.fromUnit SaplingCeremonyChallenge.hashToG2
          (fun h => let ok := SaplingCeremonyChallenge.hashToG2_sound h; ⟨ok.1, ok.2.1⟩)
          final.csHash rs eval).mapError .contribution
        if !step.last.projectiveEq final.key.deltaG1 then throw .finalDelta
        have hs : Algebraic key artifact raw := by
          have eq : final.key = key.key := by
            apply Except.ok.inj (α := VerifyingKey)
            exact (KeyWire.read_iff.mpr ⟨final.keyValid, final.keyCount, final.keyPrefix⟩).symm.trans
              (KeyWire.read_iff.mpr ⟨key.valid, key.arity, facts.keyPrefix.symm⟩)
          change ∃ s : BellmanParameters.Scalars, s.gamma = 1 ∧
            BellmanParameters.Matches sys s key.key raw (counts k)
          rw [← eq]
          exact core_sound facts.supported radixOK coreOK
        return ⟨⟨facts, hs⟩⟩
      else throw .queryAssociation
    else throw .radixCoherence
  else throw .publicAdmission

/-- The returned result carries both substantive facts on the same bytes;
    it is not a runtime log, Boolean-to-proof axiom or digest-only receipt. -/
theorem certify_sound {k : SaplingCircuitKind} {key : SelectedKey k} {artifact : Artifact.Validated k}
    {raw radix radixOne : ByteArray} {eval : Evaluator} {checked : PLift (Certified key artifact raw)}
    (_ : certify key artifact raw radix radixOne eval = .ok checked) :
    PublicCertificate key artifact raw ∧ Algebraic key artifact raw :=
  ⟨checked.down.publicFacts, checked.down.algebraic⟩

structure FileCertificate (k : SaplingCircuitKind) where
  key : SelectedKey k
  artifact : Artifact.Validated k
  raw : ByteArray
  cert : Certified key artifact raw

theorem FileCertificate.association {k : SaplingCircuitKind} (f : FileCertificate k) :
    Association f.key f.artifact := f.cert.association

/-- IO exceptions, including inaccessible files and resource failure, are not
    invalid-certificate verdicts. The selected key is pinned in the library. -/
@[no_expose] def certifyFiles (k : SaplingCircuitKind) (matrix params radix radixOne : System.FilePath)
    (eval : Evaluator := .lean) : IO (Except Error (FileCertificate k)) := do
  let matrixBytes ← IO.FS.readBinFile matrix
  let raw ← IO.FS.readBinFile params
  let radixBytes ← IO.FS.readBinFile radix
  let radixOneBytes ← IO.FS.readBinFile radixOne
  return do
    let artifact ← (Artifact.validate k matrixBytes).mapError .matrix
    let key ← (selectedKey k).mapError .key
    let checked ← certify key artifact raw radixBytes radixOneBytes eval
    return ⟨key, artifact, raw, checked.down⟩

end Zcash.Pools.Sapling.Circuit.HistoricalSetup
