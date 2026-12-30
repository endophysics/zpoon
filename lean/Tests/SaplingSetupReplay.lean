module

import Zcash.Pools.Sapling.Circuit.HistoricalSetupReplay

open Zcash.Pools.Sapling Zcash.Pools.Sapling.Circuit Zcash.Primitives.Groth16
open HistoricalSetup SaplingCeremonyWire

/-- An offline consumer checks the original Output suffix's last delta slot
    against the selected verifying key, without replaying or re-encoding
    the suffix itself. -/
example {key : SelectedKey .output} {artifact : Artifact.Validated .output}
    {raw radix radixOne : ByteArray} {checked : PLift (Certified key artifact raw)}
    (ok : certify key artifact raw radix radixOne = .ok checked) :
    let off := coreEnd (SaplingCircuitKind.output.arity + 1) (counts .output) + 68 + 544 * 96
    raw.extract off (off + 96) = KeyWire.encodeG1 key.key.deltaG1 := by
  obtain ⟨_, _, _, replay⟩ := certify_replay ok
  exact replay.finalDeltaBytes.symm

#print axioms Zcash.Pools.Sapling.Circuit.HistoricalSetup.certify_replay
#print axioms Zcash.Pools.Sapling.Circuit.HistoricalSetup.ReplayPostcondition.finalDeltaBytes
