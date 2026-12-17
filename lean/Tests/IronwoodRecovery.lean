module

import Lean
import Lean.Util.CollectAxioms
import Tests.IronwoodRecoveryWitness
import Zcash.Chain.Historical.IronwoodRecoveryProofs
meta import Tests.IronwoodRecoveryWitness
meta import Zcash.Chain.Historical.IronwoodRecoveryProofs

-- BEGIN generated private audit imports (tools/module_audits.py)
import all Tests.HistoricalGenesisFixtures
import all Tests.IronwoodRecoveryWitness
import all Tests.PrivateHistory
import all Zcash.Accounting.PoolEffects.Spec
import all Zcash.Chain.Historical.Domain
import all Zcash.Chain.Historical.IronwoodRecoveryProofs
import all Zcash.Chain.Historical.LedgerProofs
import all Zcash.Chain.Historical.PoolCompositionProofs
import all Zcash.Chain.Historical.PoolLedgerSpec
import all Zcash.Pools.Orchard.Recovery.Proofs
import all Zcash.Pools.Orchard.Recovery.ReplayProofs
import all Zcash.Validation.Historical.ActionAuthorizationOwnership
import all Zcash.Validation.Historical.IronwoodRecoveryOwnership
import all Zcash.Validation.Historical.IronwoodRecoveryProofs
import all Zcash.Validation.Historical.PoolEffectsProofs
import all Zcash.Validation.Historical.PoolEffectsSpec
import all Zcash.Validation.Historical.PoolReceiptOwnership
import all Zcash.Validation.Historical.PoolStateEffectsProofs
import all Zcash.Validation.Historical.V5PreparedContextProofs
-- END generated private audit imports

namespace Tests.IronwoodRecovery

open Lean Elab Command Zcash.Validation.Historical Zcash.Primitives.Historical Zcash.Pools.Orchard

#guard IronwoodRecoveryWitness.outcomes == ["ok", "authenticationFailure", "transcript", "outgoingScalar",
  "outgoingScalar", "outgoingPoint", "outgoingPoint", "outgoingPoint", "authenticationFailure", "transcript",
  "plaintextVersion", "plaintextVersion", "eskMismatch", "exceptional", "commitmentMismatch", "ephemeralKeyMismatch"]

/- Representation only, not canonical points or field elements. Exercise
both ends of each block, including the unaligned start of psi. Toggles
of either excluded bit must leave the entire message unchanged. -/
private def ends (n : Nat) (first last : UInt8) : ByteArray :=
  ⟨#[first] ++ Array.replicate (n - 2) 0 ++ #[last]⟩

private def boundaryBits (r s : UInt8) : List Bool :=
  Recovery.commitBits (ends 32 0x81 0x80) (ends 32 0x06 0x81) (ends 8 0x82 0x80)
    (ends 32 0x21 r) (ends 32 0x09 s)

private def expectedBoundary := (List.range 1086).map fun i =>
  [0, 7, 255, 257, 258, 504, 511, 513, 519, 575, 576, 581, 830, 831, 834, 1085].contains i

#guard boundaryBits 0x40 0x40 == expectedBoundary
#guard boundaryBits 0xc0 0x40 == expectedBoundary
#guard boundaryBits 0x40 0xc0 == expectedBoundary

/- Audit the actual dependency graph, including theorem types and proof terms.
The legacy provider contract is intentionally not an input to this consumer. -/
run_cmd do
  let env ← getEnv
  let root := ``Zcash.Validation.Historical.IronwoodRecovery.accepted
  let mut seen := ({} : NameSet).insert root
  let mut todo := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if let some info := env.find? n then
      for dep in info.getUsedConstantsAsSet do
        if !seen.contains dep then
          seen := seen.insert dep
          todo := todo.push dep
  for n in [``HistoricalPrimitives.ironwoodCoinbaseRecovery, ``ExactNativeMeanings, ``SourceNativeJob,
      ``HistoricalProviderContract, ``CheckedHistory.ExactRemainingNativeMeanings] do
    if seen.contains n then throwError "whole native premise reached: {n}"
  for n in [``Recovery.Related, ``Recovery.Truthful, ``Recovery.Plan.replay_sound, ``Recovery.run_sound,
      ``MixedBlockValidation.finish_recovery, ``MixedBlockValidation.finishM_success_truthful,
      ``Zcash.Validation.Historical.IronwoodRecovery.checkRows, ``IronwoodRecoveryOwnership.selected_receipt_at,
      ``IronwoodRecoveryOwnership.source_from_view, ``UtxoProvenance.MixedStepObservation.poolComposition] do
    unless seen.contains n do throwError "missing actual recovery dependency: {n}"
  for assumption in ← collectAxioms root do
    unless [``Classical.choice, ``propext, ``Quot.sound].contains assumption do
      throwError "unexpected recovery axiom {assumption}"

end Tests.IronwoodRecovery
