module

public import Zcash.Pools.Sapling.Circuit.WitnessOutputBuild
public import Zcash.Pools.Sapling.Circuit.WitnessPathSound
public import Zcash.Pools.Sapling.Circuit.WitnessSpendFinish
public import Zcash.Pools.Sapling.Circuit.WitnessSpendPrefix
public import Zcash.Pools.Sapling.Circuit.WitnessSpendTail

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessConstruction

open R1CS GadgetRows Statement Statement.Jubjub WitnessPatch Tape WitnessInputs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem spendTape_complete (artifact : Artifact.Validated .spend) (i : SpendInputs) (w : SpendWitness)
    (currents : WitnessFill.Currents) (hc : check artifact = true) (h : WitnessFill.SpendDomain i w currents) :
    let a := spendTape i w currents (toAffine ⟨w.authorizationKey,h.1.2.1.2.2.2⟩)
      (toAffine ⟨w.diversifiedBase,h.1.2.1.1⟩)
    a.publicInputs = SaplingCircuitKind.spend.primary i ∧ spendWitness a.get = w ∧
      spendLayout.merkle.map (·.readCurrent a.get) = currents ∧ Satisfied artifact.system a := by
  let ak := toAffine ⟨w.authorizationKey,h.1.2.1.2.2.2⟩
  let gd := toAffine ⟨w.diversifiedBase,h.1.2.1.1⟩
  let s0 := spendPrefix i w ak gd
  let s2 := spendNoteLane s0 w
  let s3 := spendTail s2 i w currents
  change s3.publicInputs = _ ∧ spendWitness s3.get = w ∧ _ ∧ Satisfied artifact.system s3
  have ar : (ofAffine ak).val = w.authorizationKey := congrArg Subtype.val (ofAffine_toAffine _)
  have gr : (ofAffine gd).val = w.diversifiedBase := congrArg Subtype.val (ofAffine_toAffine _)
  have hcheck := check_spend_sound_gate hc
  have hcommon := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcheck).1).1
  have pre := spendPrefix_complete artifact i w ak gd hcheck h.1 ar gr
  have cm := spendNoteLane_complete artifact s0 i w hcommon pre.next pre.primary pre.value
    pre.gd pre.pk pre.gdRepr pre.pkRepr h.1.2.2.noteCommitment
  have e02 := cm.extension
  obtain ⟨root, trace, guard⟩ := h.2
  have nk2 (j : Fin 256) : Blake.Spend.nkPorts[j].read s2.get = (w.nullifierKey group).getLsbD j.val := by
    have hp : Blake.Spend.nkPorts[j].var ∈ System.reprPorts Blake.Spend.nkPorts := by
      exact List.mem_map.mpr ⟨Blake.Spend.nkPorts[j], by simp, rfl⟩
    unfold Blake.Wire.read
    rw [e02.get_eq _ (pre.nkBits.before _ hp)]
    exact pre.nkRead j
  have tail := spendTail_complete artifact s2 i w currents root hcheck h.1.2.2 cm.next cm.primary cm.commitment
    (pre.value.extend e02) (pre.nkBits.extend e02) nk2 trace guard (merkleProducer hcommon)
  exact spend_finish artifact i w currents hc cm tail.extension tail.primary tail.next pre.fragments tail.fragments
    pre.gd pre.gdBefore pre.pk pre.pkBefore pre.ak pre.akBefore pre.value pre.valueRandomness pre.randomizer
    pre.provingKey tail.path tail.currents

/-- General Spend completeness for every represented semantic witness and
    every supplied valid path-label trace, including zero-value waivers. -/
theorem spend_complete (artifact : Artifact.Validated .spend) (i : SpendInputs) (w : SpendWitness)
    (currents : WitnessFill.Currents) (hc : check artifact = true) (h : WitnessFill.SpendDomain i w currents) :
    ∃ a : Assignment, spend artifact i w currents = .ok a ∧
      a.publicInputs = SaplingCircuitKind.spend.primary i ∧ spendWitness a.get = w ∧
      spendLayout.merkle.map (·.readCurrent a.get) = currents ∧ Satisfied artifact.system a := by
  refine ⟨spendTape i w currents (toAffine ⟨w.authorizationKey,h.1.2.1.2.2.2⟩)
    (toAffine ⟨w.diversifiedBase,h.1.2.1.1⟩), ?_, spendTape_complete artifact i w currents hc h⟩
  simp [spend, hc, affine?_of_wellFormed w.authorizationKey h.1.2.1.2.2.2,
    affine?_of_wellFormed w.diversifiedBase h.1.2.1.1]
  rfl

theorem spend_check_of_ok {artifact : Artifact.Validated .spend} {i : SpendInputs} {w : SpendWitness}
    {r : WitnessFill.Currents} {a : Assignment} (h : spend artifact i w r = .ok a) : check artifact = true := by
  by_cases hc : check artifact = true
  · exact hc
  · have hm : check artifact = false := Bool.eq_false_iff.mpr hc
    have refusal : spend artifact i w r = .error .system := by
      simp only [spend, hm, Bool.not_false, ↓reduceIte]
      rfl
    rw [refusal] at h
    contradiction

/-- This equivalence retains the very same running-node representatives, not
    merely the existence of some path decompositions. -/
theorem spend_domain_iff_assignment (artifact : Artifact.Validated .spend) (i : SpendInputs)
    (w : SpendWitness) (currents : WitnessFill.Currents) (hc : check artifact = true) (hd : i.Domain) :
    WitnessFill.SpendDomain i w currents ↔ ∃ a : Assignment,
      a.publicInputs = SaplingCircuitKind.spend.primary i ∧ spendWitness a.get = w ∧
        spendLayout.merkle.map (·.readCurrent a.get) = currents ∧ Satisfied artifact.system a := by
  constructor
  · intro h
    obtain ⟨a,_,hp,hw,hr,hholds⟩ := spend_complete artifact i w currents hc h
    exact ⟨a,hp,hw,hr,hholds⟩
  · rintro ⟨a,hp,hw,hr,hs⟩
    rw [← hw, ← hr]
    exact spend_domain_of_checked (check_spend_sound_gate hc) hs hd hp

/-- Semantic existence does not require the caller to choose canonical path
    labels. The bridge obtains a legitimate trace from the meaning, and the
    old arbitrary-assignment theorem supplies the reverse direction. -/
theorem spend_iff_assignment (artifact : Artifact.Validated .spend) (i : SpendInputs) (w : SpendWitness)
    (hc : check artifact = true) (hd : i.Domain) :
    SpendMeaning group Concrete.primitives i w ↔ ∃ a : Assignment,
      a.publicInputs = SaplingCircuitKind.spend.primary i ∧ spendWitness a.get = w ∧
        Satisfied artifact.system a := by
  constructor
  · intro h
    obtain ⟨currents,hs⟩ := WitnessFill.spendDomain_exists i w h
    obtain ⟨a,_,hp,hw,_,hholds⟩ := spend_complete artifact i w currents hc hs
    exact ⟨a,hp,hw,hholds⟩
  · rintro ⟨a,hp,hw,hs⟩
    rw [← hw]
    exact spend_of_checked (check_spend_sound_gate hc) hs hd hp

end Zcash.Pools.Sapling.Circuit.WitnessConstruction
