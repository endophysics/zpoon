module

public import Zcash.Pools.Sapling.Circuit.HistoricalSetupCertificate
import all Zcash.Pools.Sapling.Circuit.HistoricalSetupCertificate
import Zcash.Primitives.EthLib.Base.Proofs.Except
import Zcash.Primitives.EthLib.Cryptography.Proofs.Bls.G1Endomorphism

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.HistoricalSetup

open Zcash.Primitives Zcash.Primitives.Groth16
open EthLib.Cryptography.Bls (G1 G2)
open SaplingCeremonyWire BellmanSetupPairing BellmanSetupTranscript

/-- The pre-contribution Bellman key (unit gamma and both unit deltas),
    followed by the dense H/L and ordered sparse A/B query tables. The H
    table comes from the selected radix; the other tables and IC come from
    reconstructing the queries on the density-stripped admitted matrix. -/
def reconstructedInitialCore {k : SaplingCircuitKind} {radix : ByteArray}
    (artifact : Artifact.Validated k) (b : Phase1 radix (radixExponent k)) : ByteArray :=
  let q := BellmanSetupQueries.compute (BellmanQAP.stripDensity artifact.system)
    b.l1.values b.l2.values b.alpha1.values b.beta1.values
  let key : VerifyingKey := ⟨b.alpha.point, b.betaG1.point, b.betaG2.point,
    G2.generator, G1.generator, G2.generator, q.ic.toList⟩
  let append {P : Type} (encode : P → ByteArray) (out : ByteArray) (ps : Array P) :=
    ps.foldl (fun out p => out ++ encode p) (out ++ KeyWire.countBytes ps.size)
  let out := append KeyWire.encodeG1 key.encode b.h.values
  let out := append KeyWire.encodeG1 out q.l
  let out := append KeyWire.encodeG1 out q.a
  let out := append KeyWire.encodeG1 out q.b1
  append KeyWire.encodeG2 out q.b2

/-- One record per physical slot of the parsed suffix, in file order. Each
    `bytes` field is the full original 544-byte slice, not a re-encoding;
    each `transcript` field is its original trailing 64 bytes. -/
def replayRecords {raw : ByteArray} {icCount : Nat} {cs : ParameterWire.Counts}
    (final : Phase2 raw icCount cs) : List Record :=
  List.ofFn fun i : Fin final.contributionCount =>
    let c := final.contributions.get i
    ⟨c.deltaAfter.point, c.s.point, c.sDelta.point, c.rDelta.point, c.transcript, c.bytes,
      c.deltaAfter.canonical.affine.valid, c.s.canonical.affine.valid,
      c.sDelta.canonical.affine.valid, c.rDelta.canonical.affine.valid⟩

/-- Ceremony provenance retained by a successful certificate check, on the
    exact inputs to that check. `Linked` uses the full original record at
    each step to extend the BLAKE2b prefix; its transitions use the actual
    Sapling challenge and the preceding cumulative delta. -/
structure ReplayPostcondition {k : SaplingCircuitKind} (key : SelectedKey k)
    (artifact : Artifact.Validated k) (raw radix radixOne : ByteArray)
    (b : Phase1 radix (radixExponent k)) (m1 : Phase1 radixOne 1)
    (final : Phase2 raw (k.arity + 1) (counts k)) : Prop where
  admission : PublicCertificate key artifact raw
  radixHash : (Sha256.Model.hash radix).val = radixDigest k
  radixOneHash : (Sha256.Model.hash radixOne).val = radixOneDigest
  radixParse : readPhase1 (radixExponent k) radix = .ok b
  radixOneParse : readPhase1 1 radixOne = .ok m1
  parameterParse : readPhase2 (k.arity + 1) (counts k) raw = .ok final
  selectedKey : final.key = key.key
  contributionCount : final.contributionCount = 97
  initialCoreHash : final.csHash =
    (Blake2b512.Model.hash Blake2b512.zeroPersonalization (reconstructedInitialCore artifact b)).val
  reachesSelectedDelta : ∃ last,
    Linked SaplingCeremonyChallenge.hashToG2 final.csHash G1.generator (replayRecords final) last ∧
      last.toPoint = key.key.deltaG1.toPoint

private theorem mapError_bind_ok {ε ε' α β : Type} {source : Except ε α}
    {onError : ε → ε'} {next : α → Except ε' β} {result : β}
    (success : (source.mapError onError >>= next) = .ok result) :
    ∃ a, source = .ok a ∧ next a = .ok result := by
  cases source with
  | error _ => cases success
  | ok a => exact ⟨a, rfl, success⟩

private theorem guard_ok {ε α : Type} {c : Prop} [Decidable c] {err : ε}
    {next : Except ε α} {result : α}
    (success : (if c then .error err else next) = .ok result) :
    ¬c ∧ next = .ok result := by
  by_cases h : c
  · rw [ite_eq_left h] at success
    cases success
  · exact ⟨h, (ite_eq_right h).symm.trans success⟩

private theorem checked_ok {ε α : Type} {c : Prop} [Decidable c] {err : ε}
    {next : c → Except ε α} {result : α}
    (success : (if h : c then next h else .error err) = .ok result) :
    ∃ h : c, next h = .ok result := by
  by_cases h : c
  · exact ⟨h, (dite_eq_left h).symm.trans success⟩
  · rw [dite_eq_right h] at success
    cases success

/-- Successful certification establishes an ordered replay from the actual
    reconstructed unit-delta core to the selected final key. This conclusion
    is separate from the circuit/parameter algebraic association. -/
theorem certify_replay {k : SaplingCircuitKind} {key : SelectedKey k}
    {artifact : Artifact.Validated k} {raw radix radixOne : ByteArray} {eval : Evaluator}
    {checked : PLift (Certified key artifact raw)}
    (success : certify key artifact raw radix radixOne eval = .ok checked) :
    ∃ b m1 final, ReplayPostcondition key artifact raw radix radixOne b m1 final := by
  simp only [certify, EthLib.Base.throw_eq_error, EthLib.Base.error_bind] at success
  obtain ⟨_, success⟩ := checked_ok success
  obtain ⟨hr, success⟩ := guard_ok success
  obtain ⟨hm, success⟩ := guard_ok success
  obtain ⟨b, hb, success⟩ := mapError_bind_ok success
  obtain ⟨m1, h1, success⟩ := mapError_bind_ok success
  obtain ⟨final, hf, success⟩ := mapError_bind_ok success
  obtain ⟨hn, success⟩ := guard_ok success
  obtain ⟨_, success⟩ := checked_ok success
  obtain ⟨_, success⟩ := checked_ok success
  obtain ⟨hcore, success⟩ := guard_ok success
  obtain ⟨step, _, success⟩ := mapError_bind_ok success
  obtain ⟨hd, _⟩ := guard_ok success
  have admission := checked.down.publicFacts
  have keyEq : final.key = key.key := by
    apply Except.ok.inj (α := VerifyingKey)
    exact (KeyWire.read_iff.mpr ⟨final.keyValid, final.keyCount, final.keyPrefix⟩).symm.trans
      (KeyWire.read_iff.mpr ⟨key.valid, key.arity, admission.keyPrefix.symm⟩)
  obtain ⟨_, _, rep⟩ := step.lastFinite
  have delta := (G1.projectiveEq_eq_true_iff_toPoint_eq rep.1 final.keyValid.deltaG1.1).mp
    (by simpa using hd)
  refine ⟨b, m1, final, admission, ?_, ?_, hb, h1, hf, keyEq, ?_, ?_,
    step.last, step.linked, keyEq ▸ delta⟩
  · simpa only [bne_iff_ne, not_not, Sha256.hash_eq_model] using hr
  · simpa only [bne_iff_ne, not_not, Sha256.hash_eq_model] using hm
  · simpa only [bne_iff_ne, not_not] using hn
  · simpa only [reconstructedInitialCore, initialCore, appendPoints, points, digest_eq_model,
      bne_iff_ne, not_not] using hcore

private theorem linked_last {challenge historyBytes prev rs last}
    (linked : Linked challenge historyBytes prev rs last) :
    (rs.getLast?.map (·.deltaAfter)).getD prev = last := by
  induction linked with
  | nil => rfl
  | @cons r _ _ rs _ _ _ _ _ _ ih =>
    cases rs with
    | nil => simpa using ih
    | cons hd tl =>
      simp only [List.getLast?_cons_cons,
        List.getLast?_eq_some_getLast (by simp : hd :: tl ≠ []), Option.map_some, Option.getD_some] at ih ⊢
      exact ih

/-- The selected key's G1 delta encodes to the very first point of the last
    original contribution (slot 96). It is not merely some point in the
    final-core parse with a matching digest. -/
theorem ReplayPostcondition.finalDeltaBytes {k : SaplingCircuitKind} {key : SelectedKey k}
    {artifact : Artifact.Validated k} {raw radix radixOne : ByteArray}
    {b : Phase1 radix (radixExponent k)} {m1 : Phase1 radixOne 1}
    {final : Phase2 raw (k.arity + 1) (counts k)}
    (replay : ReplayPostcondition key artifact raw radix radixOne b m1 final) :
    let off := coreEnd (k.arity + 1) (counts k) + 68 + 544 * 96
    KeyWire.encodeG1 key.key.deltaG1 = raw.extract off (off + 96) := by
  let i : Fin final.contributionCount := ⟨96, by rw [replay.contributionCount]; decide⟩
  let c := final.contributions.get i
  obtain ⟨last, linked, reaches⟩ := replay.reachesSelectedDelta
  have lastSlot : (replayRecords final).getLast? = some (record c) := by
    rw [List.getLast?_eq_getElem?]
    simp only [replayRecords, List.length_ofFn, replay.contributionCount, List.getElem?_ofFn]
    rfl
  have eq : c.deltaAfter.point = last := by
    simpa only [lastSlot, Option.map_some, Option.getD_some, record] using linked_last linked
  exact (encode1_congr key.valid.deltaG1.1 c.deltaAfter.canonical.affine.valid.1
    (reaches.symm.trans (congrArg G1.toPoint eq.symm))).trans c.deltaAfter.canonical.encoded

end Zcash.Pools.Sapling.Circuit.HistoricalSetup
