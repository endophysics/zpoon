module

import Tests.SaplingSemanticFixtures
import Zcash.Pools.Sapling.Circuit.WitnessConstruction

open Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement Zcash.Pools.Sapling.Statement.Jubjub
open Zcash.Pools.Sapling.Circuit Zcash.Pools.Sapling.Circuit.R1CS
open Tests.SaplingSemanticFixtures

/-- Use the builder's general theorem on independently assembled semantic
    inputs, then carry arbitrary-assignment soundness on that same result. -/
private theorem outputClient (m : Artifact.Validated .output) (w : OutputWitness)
    (layout : WitnessConstruction.check m = true) (base : w.diversifiedBase.WellFormed)
    (nonSmall : group.nonSmall w.diversifiedBase = true) :
    ∃ a : Assignment, WitnessConstruction.output m (outputInput w) w = .ok a ∧
      a.publicInputs = SaplingCircuitKind.output.primary (outputInput w) ∧ outputWitness a.get = w ∧
      Satisfied m.system a ∧
      OutputMeaning group Concrete.primitives (projectedOutput a.get) (outputWitness a.get) := by
  obtain ⟨a, built, primary, readback, sat⟩ :=
    WitnessConstruction.output_complete m (outputInput w) w layout (outputDomain w base nonSmall)
  exact ⟨a, built, primary, readback, sat,
    (output_sound (WitnessConstruction.check_output_sound_gate layout) sat).2⟩

private theorem spendClient (m : Artifact.Validated .spend) (s : SpendSeed) (raw : Bool)
    (layout : WitnessConstruction.check m = true)
    (base : s.diversifiedBase.WellFormed) (ak : s.authorizationKey.WellFormed)
    (baseNonSmall : group.nonSmall s.diversifiedBase = true)
    (akNonSmall : group.nonSmall s.authorizationKey = true) :
    let f := spendFixture s raw
    ∃ a : Assignment, WitnessConstruction.spend m f.input f.witness f.currents = .ok a ∧
      a.publicInputs = SaplingCircuitKind.spend.primary f.input ∧ spendWitness a.get = f.witness ∧
      spendLayout.merkle.map (·.readCurrent a.get) = f.currents ∧ Satisfied m.system a ∧
      SpendMeaning group Concrete.primitives (projectedSpend a.get) (spendWitness a.get) := by
  let f := spendFixture s raw
  obtain ⟨a, built, primary, readback, currents, sat⟩ :=
    WitnessConstruction.spend_complete m f.input f.witness f.currents layout
      (spendDomain s raw base ak baseNonSmall akNonSmall)
  exact ⟨a, built, primary, readback, currents, sat,
    (spend_sound (WitnessConstruction.check_spend_sound_gate layout) sat).2⟩

#print axioms WitnessConstruction.output_complete
#print axioms WitnessConstruction.spend_complete
#print axioms outputClient
#print axioms spendClient
