module

import Lean
import Lean.Util.CollectAxioms
meta import Zcash.Meta.CompilerLowering
import Zcash.Chain.Historical.SelectionProofs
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
import all Zcash.Chain.Historical.CutProofs
import all Zcash.Chain.Historical.Domain
import all Zcash.Chain.Historical.LedgerProofs
import all Zcash.Chain.Historical.NoteTreeActionProofs
import all Zcash.Chain.Historical.NoteTreeProofs
import all Zcash.Chain.Historical.NoteTreeSpec
import all Zcash.Chain.Historical.PoolCompositionProofs
import all Zcash.Chain.Historical.PoolLedgerSpec
import all Zcash.Chain.Historical.PreferenceExec
import all Zcash.Chain.Historical.PreferenceProofs
import all Zcash.Chain.Historical.PreferenceSpec
import all Zcash.Chain.Historical.RegistryProofs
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
import all Zcash.Chain.Historical.SelectionProofs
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
import all Zcash.Chain.Historical.WorkProofs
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

namespace Tests.SelectionDependencies

open Lean Elab Command Meta
open Zcash.Chain.Historical Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Header.Compact

-- These independently written contracts prevent weakening a headline by adding
-- a premise or replacing the represented eligible set by a different one.
private def maximalContract : Prop := ∀ {p : Interpreters} {root : Path} {s : Book} {t : Tip},
  Registry p root s → winner s = some t → Greatest s.tips s.limits s.current.active t

private def workContract : Prop := ∀ {p : Interpreters} {path : Path},
  Certified p path → SourceTotal path path.state.chainWork

private def staleContract : Prop := ∀ {s : Book} {key : Ticket} {check : Checker Id},
  plan s ≠ .ok key → publish check s key = ⟨s, .stale, 0⟩

private def publicationContract : Prop :=
  ∀ {p : Interpreters} {root : Path} {s : Book} {key : Ticket} {check : Checker Id},
    Managed p root s → Refines p check → (publish check s key).status = .published →
    let next := (publish check s key).book
    ∃ t base old fresh,
      key = ticket s t ∧ Greatest s.tips s.limits s.current.active t ∧
      Permitted s.limits s.current.active s.current.active ∧
      rewind s.current.generation s.current.active (handles s t) = .ok base ∧
      base.records.length = key.ancestor ∧ Extension p base old s.current.active ∧
      Extension p base fresh next.current.active ∧ fresh.map Edge.source = (replacement s t).map Candidate.source ∧
      next.current = (switchM check s.current (handles s t) (replacement s t)).published ∧
      (switchM check s.current (handles s t) (replacement s t)).failure = none ∧
      Matches next.current.active t.path ∧ Certified p next.current.active ∧
      s.current.generation < next.current.generation

private def auditContract : Prop := ∀ (s : Book) (k : Nat) (check : Checker Id) (key : Ticket),
  winner (audit s k).1 = winner s ∧ publish check (audit s k).1 key = publish check s key

private def receiptContract : Prop := ∀ {s : Book} {rank : Nat} {x : Candidate} {parent candidate},
  checkedAt s rank x = .ok (parent, candidate) →
  (∀ t ∈ s.tips, t.rank ≠ rank) ∧
  ∃ n, (rank, n) ∈ s.notices ∧ ∃ t ∈ s.tips,
    t.rank = n.parent ∧ parent = ⟨t.path, s.current.generation⟩ ∧ candidate = x ∧
    x.source.raw = n.source.raw ∧ n.source.receivedAt ≤ x.source.receivedAt ∧ x.source.receivedAt < 2^64

private def clockContract : Prop := ∀ e : RuleError,
  classify (.prepare (.prepare e)) = .timeDeferred ↔ e = .localFuture

private def ordinalContract : Prop := ∀ {p : Interpreters} {root : Path} {s : Book},
  Registry p root s → ∀ n : Notice, first s n = none →
    (∀ r a, (r, a) ∈ s.notices → r < (register s n).2) ∧
    (∀ t ∈ s.tips, t.rank < (register s n).2)

private def bindingContract : Prop := ∀ {check : Checker Id} {s : Book} {rank : Nat}
    {x : Candidate} {c : Controller} {candidate : Candidate} {ok : Checked c candidate},
  checkedAt s rank x = .ok (c, candidate) → check c candidate = .ok ok →
  ∃ n, (rank, n) ∈ s.notices ∧ ∃ t ∈ s.tips,
    t.rank = n.parent ∧ AttemptFor n x.source ∧
    ∃ checked : Checked ⟨t.path, s.current.generation⟩ x,
      check ⟨t.path, s.current.generation⟩ x = .ok checked ∧
      (completeM check s rank x).1.tips = ⟨rank, (install checked).active⟩ :: s.tips ∧
      (install checked).active.records = recorded checked :: t.path.records ∧
      (recorded checked).source = x.source ∧ (recorded checked).before = t.path.state ∧
      (recorded checked).issued = s.current.generation + 1

/-- Inspect private bodies as well as public declarations. No private name is
an exemption: substitutions, externs and unsafe code are rejected at every
project edge. Runtime reachability follows bodies, not just signatures. -/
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
    if runtime && (match info with | .opaqueInfo _ => true | _ => false) then
      -- These two partial stream readers are the existing framing boundary.
      unless [`Zcash.Runtime.Historical.Frames.readBody, `Zcash.Runtime.Historical.Frames.discardOversizedFrame].contains
          ((privateToUserName? n).getD n) do throwError "opaque project body on runtime path: {n}"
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
    (``work_unique, [``workFor_eq_some_iff]),
    (``genesis_header_work, [``GenesisOrigin, ``workFor_eq_some_iff]),
    (``edge_work, [``Branch.SourceEdge, ``workFor_eq_some_iff]),
    (``stored_total, [``genesis_work, ``edge_work, ``SourceTotal]),
    (``greatest, [``choose_best, ``eligible_iff, ``stored_total, ``total_unique]),
    (``source_greatest, [``greatest, ``Forward.fullSource, ``FullSource.accepted]),
    (``reorder, [``choose_perm, ``eligible_iff]),
    (``checkedAt_info, [``checkedAt, ``findTip, ``AttemptFor]),
    (``register_fresh_rank, [``register, ``Registry]),
    (``register_same_key, [``register, ``Notice.key]),
    (``complete_attempt_binding, [``checkedAt_info, ``complete_success, ``recorded]),
    (``complete_preserves_observation, [``complete_preserves_first, ``register_same_key]),
    (``complete_duplicate, [``checkedAt, ``completeM]),
    (``pure_attempt_receipts, [``validate_steps, ``MixedBlockValidation.finish_success_steps]),
    (``retry_after_deferral, [``attempt_ready, ``completeM, ``AttemptFor]),
    (``attempt_stales_ticket, [``complete_attempt_advances, ``stale_owner]),
    (``clock_status_iff, [``RetryableHeader, ``classify]),
    (``consensus_time_rejected, [``classify]),
    (``localFuture_mono, [``SourceLocalFuture]),
    (``headerChecks_localFuture_iff, [``headerChecks, ``SourceLocalFuture]),
    (``register_idempotent, [``register_rank, ``register]),
    (``managed_start, [``registry_start]),
    (``Managed.afterReceive, [``registry_register, ``receive]),
    (``Managed.afterComplete, [``registry_complete, ``complete_keeps]),
    (``Managed.afterRewind, [``common_cut, ``rewind_cut, ``rewindKnown]),
    (``incumbent, [``permitted_match, ``eligible_iff]),
    (``stale_owner, [``stale, ``ticket]),
    (``common_cut, [``rewind, ``replacement, ``originals]),
    (``stale, [``plan, ``publishM, ``ticket]),
    (``bound, [``plan, ``publishM, ``switchM, ``replacement]),
    (``refused, [``bound, ``switch_fresh, ``stale]),
    (``publication, [``greatest, ``common_cut, ``rebuild_history, ``switch_success]),
    (``replay, [``publication, ``replay_equivalence]),
    (``authorized, [``publication, ``switch_fullSource]),
    (``provenance, [``Managed.afterPublish, ``Certified]),
    (``audit_independent, [``audit, ``winner, ``publish]),
    (``selected_supply, [``Seed.audit_supply, ``Managed.afterPublish])]
  for (name, needed) in checks do
    let some (.thmInfo info) := env.find? name | throwError "not a theorem: {name}"
    let used ← closure env name
    for dep in needed do
      unless used.contains dep do throwError "missing {dep}: {name}"
    let axioms ← collectAxioms name
    for n in axioms do
      unless [``Classical.choice, ``propext, ``Quot.sound].contains n do
        throwError "unexpected axiom {n}: {name}"
    logInfo m!"SELECTION_TYPE {name}: {info.type}"
    IO.println s!"SELECTION_PROOF {name} {info.type.hash} axioms {axioms} needs {needed}"
  liftTermElabM do
    for (name, expected) in [(``greatest, ``maximalContract), (``stored_total, ``workContract),
        (``stale, ``staleContract), (``publication, ``publicationContract),
        (``audit_independent, ``auditContract), (``checkedAt_info, ``receiptContract),
        (``clock_status_iff, ``clockContract), (``register_fresh_rank, ``ordinalContract),
        (``complete_attempt_binding, ``bindingContract)] do
      let statement := (← getConstInfo name).type
      let contract ← unfoldDefinition (mkConst expected)
      unless ← isDefEq statement contract do throwError "changed headline: {name}"
  -- Source predicates and their constructors must not delegate to the
  -- executable score, selector, publisher, or compact work implementation.
  for root in [``SourceCompactTarget, ``SourceCompactWork, ``GenesisWork, ``EdgeWork,
      ``SourceTotal.genesis, ``SourceTotal.step, ``Permitted, ``Greatest,
      ``AttemptFor, ``RetryableHeader, ``SourceLocalFuture] do
    let used ← closure env root true
    let info ← getConstInfo root
    let direct := info.getUsedConstantsAsSet
    for bad in [``Zcash.Header.Compact.workFor, ``decodeCompact, ``score, ``winner, ``eligible, ``choose,
        ``assess, ``publishM, ``switchM, ``Seed.audit, ``checkedAt, ``classify, ``headerChecks] do
      if used.contains bad || direct.contains bad then
        throwError "source predicate {root} depends on executable {bad}"
  -- Reachability starts at the real IO entrypoint and traverses private
  -- dispatch, checker, receipt reuse and the atomic publication path.
  let calls ← closure env ``Zcash.Runtime.Historical.BranchProbe.run true
  for required in [``Zcash.Runtime.Historical.SelectionProbe.operate, ``receive, ``register,
      ``completeM, ``checkedAt, ``plan, ``nominate, ``winner, ``eligible, ``score, ``choose,
      ``publishM, ``ticket, ``handles, ``replacement, ``Edge.result, ``MixedBlockValidation.Accepted.receipts,
      ``switchM, ``rewindKnown, ``validateM, ``classify, ``AttemptFor, ``headerChecks,
      ``Zcash.Runtime.Historical.ScriptTrace.capture, ``MixedBlockValidation.finishM] do
    unless calls.contains required do throwError "disconnected runtime actor: {required}"
  IO.println "SELECTION_GUARDS checked"

#print axioms Zcash.Chain.Historical.Selection.greatest
#print axioms Zcash.Chain.Historical.Selection.stored_total
#print axioms Zcash.Chain.Historical.Selection.publication
#print axioms Zcash.Chain.Historical.Selection.authorized
#print axioms Zcash.Chain.Historical.Selection.provenance
#print axioms Zcash.Chain.Historical.Selection.audit_independent

end Tests.SelectionDependencies
