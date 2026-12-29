module

public import Zcash.Pools.Sapling.Circuit.WitnessConstruction

open Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement Zcash.Pools.Sapling.Statement.Jubjub
open Zcash.Pools.Sapling.Circuit Zcash.Pools.Sapling.Circuit.R1CS

-- Use the very assignment returned by the builder in arbitrary-assignment soundness.
example (m : Artifact.Validated .output) (input : OutputInputs) (w : OutputWitness)
    (layout : WitnessConstruction.check m = true) (semantic : WitnessFill.OutputDomain input w) :
    ∃ a : Assignment, WitnessConstruction.output m input w = .ok a ∧
      a.publicInputs = SaplingCircuitKind.output.primary input ∧ outputWitness a.get = w ∧
      Satisfied m.system a ∧
      OutputMeaning group Concrete.primitives (projectedOutput a.get) (outputWitness a.get) := by
  obtain ⟨a, built, primary, readback, sat⟩ :=
    WitnessConstruction.output_complete m input w layout semantic
  exact ⟨a, built, primary, readback, sat,
    (output_sound (WitnessConstruction.check_output_sound_gate layout) sat).2⟩

-- Do not normalize the supplied representatives between construction and readback.
example (m : Artifact.Validated .spend) (input : SpendInputs) (w : SpendWitness)
    (currents : WitnessFill.Currents) (layout : WitnessConstruction.check m = true)
    (semantic : WitnessFill.SpendDomain input w currents) :
    ∃ a : Assignment, WitnessConstruction.spend m input w currents = .ok a ∧
      a.publicInputs = SaplingCircuitKind.spend.primary input ∧ spendWitness a.get = w ∧
      spendLayout.merkle.map (·.readCurrent a.get) = currents ∧ Satisfied m.system a ∧
      SpendMeaning group Concrete.primitives (projectedSpend a.get) (spendWitness a.get) := by
  obtain ⟨a, built, primary, readback, path, sat⟩ :=
    WitnessConstruction.spend_complete m input w currents layout semantic
  exact ⟨a, built, primary, readback, path, sat,
    (spend_sound (WitnessConstruction.check_spend_sound_gate layout) sat).2⟩
