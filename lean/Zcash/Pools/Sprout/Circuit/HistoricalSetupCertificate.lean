module

public import Zcash.Pools.Sprout.Circuit.HistoricalSetup
public import Zcash.Pools.Sapling.Circuit.BellmanSetupPhase2
public import Zcash.Primitives.Groth16.SaplingCeremonyChallenge

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit.HistoricalSetup

open Zcash.Primitives Zcash.Primitives.Groth16
open Zcash.Pools.Sapling.Circuit
open EthLib.Cryptography.Bls (G1)
open SaplingCeremonyWire BellmanSetupPairing BellmanSetupPhase2 BellmanSetupTranscript

/-- Every slot of the circuit radix is coherent with the public τ point
    obtained from the two G2 Lagrange slots of the pinned radix-two file.
    The exact phase-2 chain reaches the deployed delta from the reconstructed
    unit-delta core. This does not replay the earlier Powers of Tau ceremony
    or establish participant knowledge or erasure in either ceremony. -/
structure ReplayPostcondition (key : SelectedSproutKey) (artifact : Artifact.Validated)
    (raw radix radixOne : ByteArray) (b : Phase1 radix radixExponent) (m1 : Phase1 radixOne 1)
    (final : Phase2 raw (sproutArity + 1) counts) : Prop where
  radixHash : (Sha256.Model.hash radix).val = radixDigest
  radixOneHash : (Sha256.Model.hash radixOne).val = radixOneDigest
  radixParse : readPhase1 radixExponent radix = .ok b
  radixOneParse : readPhase1 1 radixOne = .ok m1
  parameterParse : readPhase2 (sproutArity + 1) counts raw = .ok final
  selectedKey : final.key = key.key
  recordCount : final.contributionCount = contributionCount
  basisCoherence : ∃ tau alpha beta,
    BellmanSetupBasis.Consistent (points b m1) (sourceSystem artifact) tau alpha beta
  pinnedRoot : final.csHash = transcriptRoot
  initialCoreHash : final.csHash = (Blake2b512.Model.hash Blake2b512.zeroPersonalization
    (reconstructedInitialCore (sourceSystem artifact) b)).val
  reachesSelectedDelta : ∃ last,
    Linked SaplingCeremonyChallenge.hashToG2 final.csHash G1.generator (records final) last ∧
      last.toPoint = key.key.deltaG1.toPoint

/-- Produced by `certify`, indexed by the exact key, recorder output and full
    original parameter bytes. Reuse this proof offline; verifier initialization
    or transaction validation need not read the file again. -/
structure Certified (key : SelectedSproutKey) (artifact : Artifact.Validated) (raw : ByteArray) : Prop where
  private mk ::
  publicFacts : PublicCertificate key artifact raw
  algebraic : Algebraic key artifact raw
  replay : ∃ radix radixOne b m1 final, ReplayPostcondition key artifact raw radix radixOne b m1 final

theorem Certified.association {key : SelectedSproutKey} {artifact : Artifact.Validated} {raw : ByteArray}
    (cert : Certified key artifact raw) : Association key artifact :=
  ⟨raw, cert.publicFacts, cert.algebraic⟩

inductive Error where
  | key (cause : DecodeError)
  | matrix (cause : Sapling.Circuit.Artifact.Error)
  | dimensions
  | matrixSize
  | matrixIdentity
  | parameterSize
  | keyPrefix
  | parameterIdentity
  | radixIdentity
  | radixOneIdentity
  | radixWire (cause : SaplingCeremonyWire.Error)
  | radixOneWire (cause : SaplingCeremonyWire.Error)
  | parameterWire (cause : SaplingCeremonyWire.Error)
  | contributionCount
  | pinnedRoot
  | radixCoherence
  | queryAssociation
  | initialCoreHash
  | contribution (cause : BellmanSetupTranscript.Error)
  | finalDelta
  deriving Repr

private def require (condition : Prop) [Decidable condition] (err : Error) : Except Error (PLift condition) :=
  if h : condition then .ok ⟨h⟩ else .error err

private def parsed {ε α : Type} (result : Except ε α) (onError : ε → Error) :
    Except Error { value : α // result = .ok value } :=
  match result with
  | .error e => .error (onError e)
  | .ok value => .ok ⟨value, rfl⟩

/-- Deterministic coordinate checks, followed by ordered contribution replay.
    Hashes designate the selected public files; they are not substitutes for
    comparing all of the actual basis, key and proving-query coordinates.
    `Evaluator` can change execution only under its exact pairing contract. -/
@[no_expose] def certifyWithReplay (key : SelectedSproutKey) (artifact : Artifact.Validated)
    (raw radix radixOne : ByteArray) (eval : Evaluator := .lean) :
    Except Error (PLift (Certified key artifact raw ∧
      ∃ b m1 final, ReplayPostcondition key artifact raw radix radixOne b m1 final)) := do
  dbg_trace "sprout setup: checking sizes, dimensions and file identities"
  let ms ← require (artifact.bytes.size = matrixSize) .matrixSize
  let sz ← require (raw.size = parameterSize) .parameterSize
  let kp ← require (raw.extract 0 (keySize (sproutArity + 1)) = sproutKeyBytes) .keyPrefix
  let ds ← require (checkDimensions artifact = true) .dimensions
  let mh ← require ((Sha256.hash artifact.bytes).val = matrixDigest) .matrixIdentity
  let ph ← require ((Sha256.hash raw).val = parameterDigest) .parameterIdentity
  let rh ← require ((Sha256.hash radix).val = radixDigest) .radixIdentity
  let r1h ← require ((Sha256.hash radixOne).val = radixOneDigest) .radixOneIdentity
  dbg_trace "sprout setup: admitting all phase-1 points"
  let ⟨b, hradix⟩ ← parsed (readPhase1 radixExponent radix) .radixWire
  let ⟨m1, hradixOne⟩ ← parsed (readPhase1 1 radixOne) .radixOneWire
  dbg_trace "sprout setup: admitting all phase-2 points and original records"
  let ⟨final, hfinal⟩ ← parsed (readPhase2 (sproutArity + 1) counts raw) .parameterWire
  let nc ← require (final.contributionCount = contributionCount) .contributionCount
  let rt ← require (final.csHash = transcriptRoot) .pinnedRoot
  let sys := sourceSystem artifact
  let p := points b m1
  dbg_trace "sprout setup: checking exact radix coherence equations"
  let hb ← require (BellmanSetupBasis.check p sys eval = true) .radixCoherence
  dbg_trace "sprout setup: evaluating the recorded matrix and density rows"
  let q := BellmanSetupQueries.compute sys p.l1 p.l2 p.alpha1 p.beta1
  dbg_trace "sprout setup: checking exact ordered query association"
  let hc ← require (BellmanSetupCore.check p q (finalPoints final) raw counts eval = true) .queryAssociation
  dbg_trace "sprout setup: checking reconstructed initial-core digest"
  let hi ← require (final.csHash = digest (initialCore p.alpha p.betaG1 p.betaG2 p.h q)) .initialCoreHash
  dbg_trace "sprout setup: replaying every ordered contribution with the historical challenge map"
  let step ← (fromUnit SaplingCeremonyChallenge.hashToG2
    (fun h => let ok := SaplingCeremonyChallenge.hashToG2_sound h; ⟨ok.1, ok.2.1⟩)
    final.csHash (records final) eval).mapError .contribution
  let hd ← require (step.last.projectiveEq final.key.deltaG1 = true) .finalDelta
  have dims := checkDimensions_iff.mp ds.down
  have keyBytes := kp.down.trans key.exactBytes.symm
  have keyEq : final.key = key.key := by
    apply Except.ok.inj (α := VerifyingKey)
    exact (KeyWire.read_iff.mpr ⟨final.keyValid, final.keyCount, final.keyPrefix⟩).symm.trans
      (KeyWire.read_iff.mpr ⟨key.valid, key.arity, keyBytes.symm⟩)
  have facts : PublicCertificate key artifact raw :=
    ⟨by simpa only [Sha256.hash_eq_model] using mh.down, ms.down,
      by simpa only [Sha256.hash_eq_model] using ph.down, sz.down, keyBytes, dims,
      final, hfinal, keyEq, nc.down⟩
  have association : Algebraic key artifact raw := by
    change ∃ s : BellmanParameters.Scalars, s.gamma = 1 ∧ BellmanParameters.Matches sys s key.key raw counts
    rw [← keyEq]
    exact core_sound dims.supported hb.down hc.down
  have delta : step.last.toPoint = key.key.deltaG1.toPoint := by
    obtain ⟨_, _, rep⟩ := step.lastFinite
    rw [← keyEq]
    exact (G1.projectiveEq_eq_true_iff_toPoint_eq rep.1 final.keyValid.deltaG1.1).mp hd.down
  have replay : ReplayPostcondition key artifact raw radix radixOne b m1 final :=
    ⟨by simpa only [Sha256.hash_eq_model] using rh.down,
      by simpa only [Sha256.hash_eq_model] using r1h.down, hradix, hradixOne, hfinal, keyEq, nc.down,
      BellmanSetupBasis.check_sound dims.supported (points_admitted b m1) hb.down,
      rt.down, hi.down.trans (digest_eq_model _), step.last, step.linked, delta⟩
  return ⟨⟨⟨facts, association, radix, radixOne, b, m1, final, replay⟩, b, m1, final, replay⟩⟩

/-- Consumer-facing projection when the exact radix arguments need not appear
    in the type. The certificate still retains pinned public replay evidence. -/
@[no_expose] def certify (key : SelectedSproutKey) (artifact : Artifact.Validated)
    (raw radix radixOne : ByteArray) (eval : Evaluator := .lean) :
    Except Error (PLift (Certified key artifact raw)) :=
  (certifyWithReplay key artifact raw radix radixOne eval).map fun checked => ⟨checked.down.1⟩

/-- Success carries an independently specified association; this theorem does
    not import a file execution log or assume extractor correctness. -/
theorem certify_sound {key : SelectedSproutKey} {artifact : Artifact.Validated} {raw radix radixOne}
    {eval : Evaluator} {checked : PLift (Certified key artifact raw)}
    (_ : certify key artifact raw radix radixOne eval = .ok checked) :
    PublicCertificate key artifact raw ∧ Algebraic key artifact raw :=
  ⟨checked.down.publicFacts, checked.down.algebraic⟩

structure FileCertificate where
  key : SelectedSproutKey
  artifact : Artifact.Validated
  raw : ByteArray
  cert : Certified key artifact raw

theorem FileCertificate.association (f : FileCertificate) : Association f.key f.artifact := f.cert.association

/-- IO exceptions (e.g. unavailable files) are separate from a negative
    certificate verdict. This entry point is not called by consensus workers. -/
@[no_expose] def certifyFiles (matrix params radix radixOne : System.FilePath) (eval : Evaluator := .lean) :
    IO (Except Error FileCertificate) := do
  IO.eprintln "sprout setup: reading and validating the ordered matrix"
  let matrixBytes ← IO.FS.readBinFile matrix
  match Artifact.validate matrixBytes, selectedSproutKey with
  | .error e, _ => return .error (.matrix e)
  | _, .error e => return .error (.key e)
  | .ok artifact, .ok key =>
    IO.eprintln "sprout setup: reading original parameters and both phase-1 radices"
    let raw ← IO.FS.readBinFile params
    let b ← IO.FS.readBinFile radix
    let m1 ← IO.FS.readBinFile radixOne
    return (certify key artifact raw b m1 eval).map fun checked => ⟨key, artifact, raw, checked.down⟩

end Zcash.Pools.Sprout.Circuit.HistoricalSetup
