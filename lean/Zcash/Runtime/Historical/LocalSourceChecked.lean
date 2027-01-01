import Zcash.Runtime.Historical.LocalSourceStartup
import Zcash.Runtime.Historical.WorkerLocalExecution
import Zcash.Runtime.Historical.LocalSource

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open WorkerReplay WorkerAuthorization

private abbrev Concrete := WorkerLocalExecution.interpretations

/-- Readback on a checked candidate, not an installed public edge. The exact
original selected policy, authorization inventories, local state packet and
successor are the ones carried by the check, not by a detached reconstruction. -/
structure CheckedOriginal (providers : Providers) (edge : Edge) : Prop where
  selected : MixedBlockValidation.SourceWith providers.receiptMode Concrete.sha Concrete.blake edge.before
    ⟨edge.source.raw, 0, edge.source.raw.size⟩ edge.source.receivedAt edge.result
  proof : LocalProofObserved Concrete Ironwood.LocalDecision.check .fullLocal providers.localSapling edge
  state : LocalStateObserved Concrete providers.state providers.receiptMode edge

theorem checked_original {sdk providers equihash replay limit controller input} {ok : Checked controller input}
    (selected : StartupSelection sdk providers)
    (ran : Returned (attemptWith providers limit (configured providers equihash replay) controller input) (.ok ok)) :
    CheckedOriginal providers (recorded ok) := by
  obtain ⟨proof, state⟩ := WorkerLocalExecution.configured_attempt (.ofStartup selected.startup) selected.startup.sprout ran
  obtain ⟨out, same, completed⟩ := proof
  refine ⟨?_, ⟨out,same,completed⟩, state⟩
  rw [selected.startup.receiptMode]
  have exactSource := completed.source.selected
  rw [selected.sapling, same] at exactSource
  exact exactSource

/-- Supplemental independent facts not recovered from checked verdicts:
original spend provenance and cache geometry, capability of the selected
SDK, semantic tree construction, and the original authorizer equations.
No accepted-state rules or prepared projection are supplied here; those
are recovered from the actual checked candidate. -/
structure CheckedSourceFacts (sdk : JoinSplitPlan.Ed25519Deployment) (edge : Edge) : Prop where
  fold : SourcePreparedFold edge.before edge.result.checked.scope.commitments.projection.block edge.result.prepared
  vacant : SourceVacantTransactions edge.before.utxos edge.result.checked.scope.commitments.projection.block.transactions
  transactions : ∀ tx ∈ edge.result.checked.scope.commitments.projection.block.transactions,
    SourceTransaction edge.before.profile.consensus edge.result.prepared.era (edge.before.height + 1)
      edge.result.checked.scope.commitments.projection.block.time tx
  parentGeometry : ParentGeometry edge.before edge.result.checked.scope.selected
  era : sdk.supports edge.result.prepared.era = true
  sprout : ∃ tree, SproutConstruction.FrontierSource edge.result.prepared.before.sprout
    (SproutSource.fromOriginal edge.result.checked.scope.commitments.projection) tree ∧
    edge.result.completion.sprout = tree.current ∧ edge.result.completion.trace = tree.trace
  sapling : WorkerCompletion.SaplingSource (treeInterpreters Zcash.Primitives.Sha256.hash Zcash.Primitives.Blake2b256.hash)
    edge.result.prepared edge.result.checked.scope.commitments.projection edge.result.completion
  note : WorkerCompletion.NoteSource (treeInterpreters Zcash.Primitives.Sha256.hash Zcash.Primitives.Blake2b256.hash)
    edge.result.prepared edge.result.checked.scope.commitments.projection edge.result.completion
  inactive : InactiveActionTrees edge.result.checked.scope edge.result.completion
  history : HistorySource edge.result.prepared edge.result.completion edge.after
  counts : edge.result.completion.sigops = (sigopsPlan edge.result.checked.scope).total
  noUnselectedCommitment : edge.result.checked.scope.selected.headerRoot ≠ .historyAndAuthorization →
    edge.result.completion.blockCommitment = none
  recovered : WorkerCompletion.LocalSourceRecovery.OriginalOutputs edge.result.checked.scope
    edge.result.completion.recovered edge.result.completion.orchardRecovered edge.result.completion.ironwoodRecovered
  rows : ∀ (phgr : Zcash.Primitives.PHGR.SelectedKey) (groth : Zcash.Primitives.Groth16.SelectedSproutKey),
    LocalOriginalRows.Source sdk phgr groth edge.result.checked.scope
  authorization : ∀ keys : SaplingGroth16.Keys, LocalOriginalGates.Source keys edge.result.checked.scope

/-- Reconstruct the receipt-free `Allowed` judgment at the exact checked
child. In particular installed consensus rules and the modern commitment
are consequences of actual checked readback, not part of an independent
`Allowed` premise. -/
theorem CheckedOriginal.allowed {providers edge sdk} (readback : CheckedOriginal providers edge)
    (facts : CheckedSourceFacts sdk edge) : Allowed sdk edge.before edge.source edge.after := by
  let scope := edge.result.checked.scope
  obtain ⟨prepared, header, _, agrees, installed⟩ := readback.selected
  obtain ⟨sprout, frontier, root, traces⟩ := facts.sprout
  have combined : edge.result.completion.blockCommitment =
      if scope.selected.headerRoot = .historyAndAuthorization then some scope.prepared.block.commitment else none := by
    by_cases mode : scope.selected.headerRoot = .historyAndAuthorization
    · have sourced := header
      unfold MixedBlockValidation.HeaderSource at sourced
      change scope.selected.headerRoot = .historyAndAuthorization at mode
      change (match scope.selected.headerRoot with | .historyAndAuthorization => _ | _ => _) at sourced
      rw [mode] at sourced
      obtain ⟨parent, digest, present, combined, domain, committed⟩ := sourced
      rw [combined] at agrees
      simpa only [mode, ↓reduceIte, Option.all_some, beq_iff_eq, ← committed] using agrees
    · simpa only [mode, ↓reduceIte] using facts.noUnselectedCommitment mode
  exact ⟨scope,sprout,edge.result.completion,
    ⟨⟨⟨prepared,facts.fold,facts.vacant,facts.transactions,facts.parentGeometry⟩,facts.era,frontier,root,traces,
      facts.sapling,facts.note,facts.inactive,facts.history,facts.counts,combined,installed⟩,
      facts.recovered,facts.rows,facts.authorization⟩⟩

/-- The selected retained tip consists of the exact newly checked record
and the actual parent's unchanged records. This does not publish that tip
or assert that unrelated retained candidates are selected. -/
theorem checked_retained_original {sdk providers equihash replay limit controller input} {ok : Checked controller input}
    (selected : StartupSelection sdk providers)
    (ran : Returned (attemptWith providers limit (configured providers equihash replay) controller input) (.ok ok)) :
    let retained := (install ok).active
    retained.records = recorded ok :: controller.active.records ∧
      retained.state = (recorded ok).after ∧ CheckedOriginal providers (recorded ok) :=
  ⟨rfl,rfl,checked_original selected ran⟩

end Zcash.Runtime.Historical.BranchProbe.LocalSource
