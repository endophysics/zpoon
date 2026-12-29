module

public import Zcash.Pools.Sapling.Circuit.GadgetNoteRows

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit

open Statement Statement.Jubjub R1CS GadgetRows
open Zcash.Primitives.Pedersen (pointSpec)
open Zcash.Primitives.Pedersen.Protocol (noteBits segmentMeaning)

/-- Port-match check for the parts of Output outside the note-content hash
    and strict diversified-base representation. -/
def outputPortMatches (s : System) : Bool :=
  outputEpkMatches s && outputValueRegion.matches s && outputNoteMatches s

/-- The outstanding Output hash connection is precisely the content point at
    the two matrix wires consumed by the proven commitment randomization.
    It must be obtained by lifting the registered Pedersen and representation
    blocks, not by using `OutputMeaning` as a premise. -/
def OutputContentRead (a : Assignment) : Prop :=
  let w := outputWitness a.get
  Reads a.get outputNoteRegion.content
    (pointSpec (noteBits w.diversifiedBase.representation w.transmissionKey w.value) segmentMeaning)

theorem output_meaning_of_matched_ports {s : System} {a : Assignment} {i : OutputInputs}
    (hs : Satisfied s a) (hm : outputPortMatches s = true)
    (hi : i.Domain) (hp : a.publicInputs = SaplingCircuitKind.output.primary i)
    (hh : OutputContentRead a) : OutputMeaning group Concrete.primitives i (outputWitness a.get) := by
  simp only [outputPortMatches, Bool.and_eq_true] at hm
  obtain ⟨cv, epk, cmu⟩ := output_public_readback hi hp
  obtain ⟨gd, nonSmall, eph⟩ := output_ephemeral_of_rows hs hm.1.1
  exact ⟨hi, gd, ⟨cmu.symm.trans (output_cmu_of_rows hs hm.2 hh),
    cv.symm.trans (output_value_of_rows hs hm.1.2), nonSmall, epk.symm.trans eph⟩⟩

end Zcash.Pools.Sapling.Circuit
