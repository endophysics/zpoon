module

import Lean
import Lean.Util.CollectAxioms
meta import Zcash.Meta.CompilerLowering
import Zcash.Chain.Historical.SeedBranchProofs
import Zcash.Runtime.Historical.BranchProbe

-- BEGIN generated private audit imports (tools/module_audits.py)
import all Tests.PrivateHistory
import all Zcash.Accounting.PoolEffects.Spec
import all Zcash.Chain.Historical.ActionCompositionProofs
import all Zcash.Chain.Historical.BranchExec
import all Zcash.Chain.Historical.BranchHistoryProofs
import all Zcash.Chain.Historical.BranchJournal
import all Zcash.Chain.Historical.BranchLedgerProofs
import all Zcash.Chain.Historical.BranchProofs
import all Zcash.Chain.Historical.BranchSourceProofs
import all Zcash.Chain.Historical.BranchSpec
import all Zcash.Chain.Historical.Domain
import all Zcash.Chain.Historical.LedgerProofs
import all Zcash.Chain.Historical.NoteTreeActionProofs
import all Zcash.Chain.Historical.NoteTreeProofs
import all Zcash.Chain.Historical.NoteTreeSpec
import all Zcash.Chain.Historical.PoolCompositionProofs
import all Zcash.Chain.Historical.PoolLedgerSpec
import all Zcash.Chain.Historical.PreferenceExec
import all Zcash.Chain.Historical.PreferenceSpec
import all Zcash.Chain.Historical.SaplingBalanceProofs
import all Zcash.Chain.Historical.SaplingCompositionProofs
import all Zcash.Chain.Historical.SaplingFixedProofs
import all Zcash.Chain.Historical.SaplingHistoryProofs
import all Zcash.Chain.Historical.SaplingHistorySpec
import all Zcash.Chain.Historical.SaplingProvenanceProofs
import all Zcash.Chain.Historical.SaplingReadbackProofs
import all Zcash.Chain.Historical.SaplingTreeProofs
import all Zcash.Chain.Historical.SaplingTreeSpec
import all Zcash.Chain.Historical.SeedBranchProofs
import all Zcash.Chain.Historical.SeedCheckpointSpec
import all Zcash.Chain.Historical.SeedExec
import all Zcash.Chain.Historical.SeedIssuanceSpec
import all Zcash.Chain.Historical.SeedProofs
import all Zcash.Chain.Historical.SeedSpec
import all Zcash.Chain.Historical.SeedTraceProofs
import all Zcash.Chain.Historical.SelectionExec
import all Zcash.Chain.Historical.SelectionSpec
import all Zcash.Chain.Historical.ShieldedCheckedTreeProofs
import all Zcash.Chain.Historical.ShieldedHistoryProofs
import all Zcash.Chain.Historical.ShieldedHistorySpec
import all Zcash.Chain.Historical.ShieldedMixedProofs
import all Zcash.Chain.Historical.Witness.Exec
import all Zcash.Chain.Historical.Witness.IntervalExec
import all Zcash.Chain.Historical.Witness.IntervalSpec
import all Zcash.Chain.Historical.Witness.ObserverExec
import all Zcash.Chain.Historical.Witness.ObserverSpec
import all Zcash.Chain.Historical.Witness.Retained
import all Zcash.Chain.Historical.Witness.Spec
import all Zcash.Chain.Historical.WorkSpec
import all Zcash.Chain.Retained
import all Zcash.Pools.Orchard.NoteTree.Witness.Exec
import all Zcash.Pools.Orchard.NoteTree.Witness.Spec
import all Zcash.Pools.Sapling.NoteTree.CodecProofs
import all Zcash.Pools.Sapling.NoteTree.Compression
import all Zcash.Pools.Sapling.NoteTree.CompressionProofs
import all Zcash.Pools.Sapling.Statement.Balance
import all Zcash.Pools.Sapling.Statement.Proofs
import all Zcash.Primitives.Blake2b.CompressionProofs
import all Zcash.Primitives.Blake2b.Proofs
import all Zcash.Primitives.Blake2b256.Compression.Proofs
import all Zcash.Primitives.Blake2b256.Proofs
import all Zcash.Primitives.Sha256.Exec
import all Zcash.Primitives.Sha256.Fips.Fast
import all Zcash.Primitives.Sha256.Fips.Impl
import all Zcash.Primitives.Sha256.Fips.Lengths
import all Zcash.Primitives.Sha256.Fips.Spec
import all Zcash.Primitives.Sha256.Fips.Vec
import all Zcash.Runtime.Historical.BranchProbe
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Runtime.Historical.Frames
import all Zcash.Runtime.Historical.History
import all Zcash.Runtime.Historical.NoteTree
import all Zcash.Runtime.Historical.Protocol
import all Zcash.Runtime.Historical.SaplingTree
import all Zcash.Runtime.Historical.ScriptBackend
import all Zcash.Runtime.Historical.ScriptTrace
import all Zcash.Runtime.Historical.SelectionProbe
import all Zcash.Runtime.Historical.WitnessProbe
import all Zcash.Runtime.LegacyIdentity.Sha256
import all Zcash.Runtime.SignatureDigest.Blake2b
import all Zcash.Validation.Historical.ActionAuthorizationExec
import all Zcash.Validation.Historical.ActionAuthorizationOwnership
import all Zcash.Validation.Historical.ActionAuthorizationProofs
import all Zcash.Validation.Historical.ConcreteBlakeExec
import all Zcash.Validation.Historical.ConcreteBlakeProofs
import all Zcash.Validation.Historical.NoteTreeNativeSpec
import all Zcash.Validation.Historical.NoteTreeOccurrenceProofs
import all Zcash.Validation.Historical.PoolEffectsProofs
import all Zcash.Validation.Historical.PoolEffectsSpec
import all Zcash.Validation.Historical.PoolReceiptOwnership
import all Zcash.Validation.Historical.PoolStateEffectsProofs
import all Zcash.Validation.Historical.SaplingAuthorizationProofs
import all Zcash.Validation.Historical.SaplingBalanceProofs
import all Zcash.Validation.Historical.SaplingBalanceSpec
import all Zcash.Validation.Historical.SaplingConstructionProofs
import all Zcash.Validation.Historical.SaplingOwnership
import all Zcash.Validation.Historical.SaplingTreeOccurrenceProofs
import all Zcash.Validation.Historical.SaplingTreePreparationProofs
import all Zcash.Validation.Historical.SaplingTreeValidationProofs
import all Zcash.Validation.Historical.ScriptShaExec
import all Zcash.Validation.Historical.ShieldedEvents
import all Zcash.Validation.Historical.ShieldedInventory
import all Zcash.Validation.Historical.V5PreparedContextProofs
-- END generated private audit imports

namespace Tests.SeedDependencies

open Lean Elab Command Meta
open Zcash.Network.Historical Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Chain.Historical Seed Branch PoolLedger

-- A small schedule illustrates that normalization retains every positive height.
example (c : Consensus) :
    inclusiveSchedule (modeledIssuance c) 2 =
      sourceBlockSubsidy c 1 + sourceBlockSubsidy c 2 := by
  rw [modeled_inclusive_schedule]
  simp [scheduledTotal, List.range_succ]

-- This synthetic slow-start-zero consensus is an arithmetic example, not a
-- validated deployment or a claim about a public history.
private def zeroSlowStartConsensus : Consensus := {
  genesis := ⟨0, 0, "", 0, ByteArray.empty, 0, ByteArray.empty⟩
  activations := {
    overwinter := some 1, sapling := some 2, blossom := some 3,
    heartwood := some 4, canopy := some 5, nu5 := some 6,
    nu6 := some 7, nu6_1 := some 8, nu6_2 := some 9,
    nu6_3 := some 10, nu7 := some 113
  }
  pow := ⟨200, 9, 262_144, 17, 16, 32, 150, 75, false, none⟩
  subsidy := {
    maxMoney := 2_100_000_000_000_000, maxSubsidy := 1_250_000_000,
    slowStartInterval := 0, preBlossomHalvingInterval := 840_000,
    postBlossomHalvingInterval := 1_680_000, coinbaseMaturity := 100,
    coinbaseMustBeShielded := false, founders := #[⟨"founder", ⟨#[1]⟩⟩],
    fundingPeriodLength := 1, fundingStreams := #[], lockboxDisbursements := #[]
  }
  exceptions := ⟨0, none, 0, false, none⟩
  nu7 := some ⟨1, 114⟩
}

example : sourceBlockSubsidy zeroSlowStartConsensus 0 = 1_250_000_000 := by decide

example (height : Nat) :
    inclusiveSchedule (sourceBlockSubsidy zeroSlowStartConsensus) height ≠
      scheduledTotal (sourceBlockSubsidy zeroSlowStartConsensus) height := by
  intro same
  have zero := (literal_inclusive_schedule_iff _ height).mp same
  have nonzero : sourceBlockSubsidy zeroSlowStartConsensus 0 = 1_250_000_000 := by decide
  omega

private def fromSource : Prop := ∀ {g s : Zcash.Validation.Historical.State} {xs ys : List Entry} {primitives},
  SourceTrace primitives g (xs ++ ys) s → Window s.profile.consensus xs.length →
  seed s.profile.consensus ≤ (losses xs).sum →
  SourceAcceptedHistory primitives s ∧ Certificate g (xs ++ ys) s xs.length ∧
  SourceSeedToUnclaim s (losses (xs ++ ys)) ∧
  trackedLedgerValue s + s.nsmValueBalance ≤ scheduledTotal (sourceBlockSubsidy s.profile.consensus) s.height

private def fromBranch : Prop := ∀ {p : Interpreters} {k : Nat} {c : Controller},
  Certified p c.active → (audit c k).2.backed = true →
  (∃ g, Certificate g (entries c.active) c.active.state k) ∧
  SourceSeedToUnclaim c.active.state (losses (entries c.active)) ∧
  trackedLedgerValue c.active.state + c.active.state.nsmValueBalance ≤
    scheduledTotal (sourceBlockSubsidy c.active.state.profile.consensus) c.active.state.height

private def checker : Prop := ∀ {g : Zcash.Validation.Historical.State} {k : Nat} {path : Path},
  Trace g (entries path) path.state → Origin g →
  ((inspect path k).backed = true ↔ Certificate g (entries path) path.state k)

/-- The project closure is read through the private module edges above. Runtime
reachability follows calls in bodies rather than mere occurrences in types. -/
private meta def closure (env : Environment) (root : Name) (runtime := false) : CommandElabM NameSet := do
  let mut seen : NameSet := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throwError "missing dependency {n} of {root}"
    if Zcash.Meta.unreviewedRuntime env n info then
      throwError "unreviewed project substitution: {n}"
    let deps := if runtime then
        match info with
        | .defnInfo d => d.value.getUsedConstants
        | _ => #[]
      else info.getUsedConstantsAsSet.toArray
    for dep in deps do
      if (`Zcash).isPrefixOf ((privateToUserName? dep).getD dep) then todo := todo.push dep
  return seen

set_option maxHeartbeats 3000000 in
run_cmd do
  let env ← getEnv
  let checks := [
    (``Entry.loss_unique, [``Entry.claim_unique, ``Entry.checked_claim, ``SourceCheckedCoinbaseStages]),
    (``Trace.occurrence, [``Trace.split, ``SourcePreparedStep]),
    (``genesis_inclusive, [``Origin.genesis_zero, ``Trace.length]),
    (``modeled_inclusive_schedule, [``modeledIssuance, ``inclusiveSchedule, ``scheduledTotal]),
    (``literal_inclusive_schedule_iff, [``literal_inclusive_schedule, ``inclusiveSchedule, ``scheduledTotal]),
    (``literal_inclusive_of_slow_start, [``literal_inclusive_schedule_iff, ``sourceBlockSubsidy]),
    (``Trace.modeled_inclusive_conservation, [``genesis_inclusive, ``modeled_inclusive_schedule, ``Trace.conservation]),
    (``Certificate.modeled_inclusive_supply, [``Trace.modeled_inclusive_conservation, ``Certificate.supply,
      ``sourceScheduledSupplyBound]),
    (``sourceAccepted_iff_sourceTrace, [``SourceAcceptedHistory.sourceTrace, ``SourceTrace.accepted]),
    (``Trace.conservation, [``Entry.ledger, ``SourcePreparedStep.stored_nsm_delta, ``GenesisOrigin.monetary]),
    (``Trace.nu6_constant, [``Trace.sum_zero, ``Entry.ledger]),
    (``inspect_backed, [``Trace.certificate_iff, ``Trace.split, ``eligible_iff]),
    (``inspect_exact, [``inspect_backed, ``Exact]),
    (``Trace.seed_event, [``Trace.schedule, ``SourcePreparedStep.stored_nsm_delta]),
    (``Trace.predecessor, [``Trace.schedule, ``Trace.before_storage, ``Trace.conservation]),
    (``Certificate.logical_supply, [``Trace.predecessor, ``Certificate.funded]),
    (``SourceTrace.supply, [``SourceTrace.accepted, ``SourceTrace.trace, ``Certificate.extend, ``sourceScheduledSupplyBound]),
    (``checkpoint_readback, [``readback, ``Trace.cut, ``Trace.conservation]),
    (``current_bounds, [``Trace.conservation, ``inspect]),
    (``rewind_backing, [``rewind_cut, ``Certificate.retain, ``Certificate.relocate, ``Trace.nu6_constant]),
    (``audit_supply, [``readback, ``Observed.ledgerStep, ``inspect_backed, ``Trace.conservation,
      ``Certificate.credit, ``sourceScheduledSupplyBound]),
    (``switch_audit, [``switch_success, ``retain, ``Seed.extend, ``audit_supply, ``Forward.records]),
    (``failed_switch, [``atomic_failure, ``switch_fresh, ``audit]),
    (``noninterference, [``audit])]
  for (name, needed) in checks do
    let some (.thmInfo info) := env.find? name | throwError "not a theorem: {name}"
    let used ← closure env name
    for dep in needed do
      unless used.contains dep do throwError "missing {dep}: {name}"
    if name != ``SourceTrace.supply && name != ``sourceAccepted_iff_sourceTrace then
      for premise in [``SourceAcceptedHistory, ``ExactNativeMeanings, ``HistoricalProviderContract] do
        if used.contains premise then throwError "unneeded native premise {premise}: {name}"
    let axioms ← collectAxioms name
    for n in axioms do
      unless [``Classical.choice, ``propext, ``Quot.sound].contains n do throwError "unexpected axiom {n}: {name}"
    logInfo m!"SEED_TYPE {name}: {info.type}"
    IO.println s!"SEED_PROOF {name} {info.type.hash} axioms {axioms} needs {needed}"
  for ctor in [``Trace.snoc, ``SourceTrace.genesis, ``SourceTrace.snoc, ``Certificate.mk] do
    let used ← closure env ctor
    for bad in [``SourceSeedToUnclaim, ``sourceScheduledSupplyBound, ``inspect, ``audit] do
      if used.contains bad then throwError "assumed conclusion or execution {bad} in {ctor}"
    logInfo m!"SEED_CONSTRUCTOR {ctor}: {(← getConstInfo ctor).type}"
  liftTermElabM do
    for (name, expected) in [(``SourceTrace.supply, ``fromSource), (``audit_supply, ``fromBranch), (``inspect_backed, ``checker)] do
      let statement := (← getConstInfo name).type
      let contract ← unfoldDefinition (mkConst expected)
      unless ← isDefEq statement contract do throwError "changed headline: {name}"
      if ← isDefEq (← mkArrow (mkConst ``fromSource) statement) contract then throwError "accepted extra premise: {name}"
  let calls ← closure env ``Zcash.Runtime.Historical.BranchProbe.run true
  for required in [``audit, ``inspect, ``entries, ``entry, ``Entry.loss, ``Entry.claim, ``eligible,
      ``seed, ``sourceMinerFees, ``storedNsmSeedCredit, ``Zcash.Validation.Historical.State.logicalNsmValueBalance,
      ``scheduledTotal, ``trackedLedgerValue, ``switchM, ``validateM] do
    unless calls.contains required do throwError "disconnected actor: {required}"
  IO.println "SEED_GUARDS checked"

end Tests.SeedDependencies
