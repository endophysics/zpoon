module

public import Zcash.Experimental.NU8.Monetary.CertifiedFrozenSprout

@[expose] public section

namespace Downstream.NU8FrozenSprout

open Zcash.Experimental.NU8 Monetary Parallel.SpendBatch
open Zcash.Chain.Historical Branch
open Zcash.Validation.Historical JoinSplitPlan
open Zcash.Chain.Historical.Monetary (SproutInventory)

/-- Use the loaded circuit for the historical inventory, not for fresh
extraction over the winner. The inherited signed difference is *added* to
the published deficit, even when that difference is negative. -/
def SelectedDeficit (cert : CertifiedCircuit) : Prop :=
  ∀ {m p b v book key result s t}
    (rules : @SelectionLaws m p b v (publicationInputs book))
    (current : SelectedSpine b book.current.session book.current.active)
    (run : Selection.publishM v book key s = .ok result t)
    (success : result.status = .published)
    (safe : ¬ TranscriptBad ((Selection.LiveBook.entries book result).map OwnedEntry.observation))
    {primitives script native deployment start base initial cutOpenings frozen}
    (history : SproutHistory primitives script b.base)
    (hash : primitives.blake = Zcash.Primitives.Blake2b256.hash)
    (accepted : ∀ {i j}, start ≤ i → ∀ call : SproutProofAt primitives.blake b.base i j,
      LocalSproutGroth16 primitives call.edge ∧ call.row.input.revision = .groth16 ∧
      MixedBlockValidation.LocalJoinSplitAuthorization deployment primitives.blake call.edge.result ∧
      call.row.Knowledge cert.key cert.artifact)
    (past : SproutInventory.History (SproutInventoryContext.fromCertificates (native := native)
      start history cert hash accepted) base initial cutOpenings b.base frozen),
    ∃ out : SelectedReadback b result.book.current.session result.book.current.active,
      PublicationReplay v book key result current out ∧
      let tip := result.book.current.active.image.phase.view
      ledgerValue tip - openedAssets tip out.live frozen =
        ledgerDeficit tip out.live + SproutInventory.discrepancy base.state initial

theorem selectedDeficit (cert : CertifiedCircuit) : SelectedDeficit cert := by
  intro m p b v book key result s t rules current run success safe primitives script native deployment start base initial cutOpenings frozen history hash accepted past
  obtain ⟨out, replay, _, deficit, _⟩ :=
    selectedCertifiedFrozen rules current run success safe cert history hash accepted past
  exact ⟨out, replay, deficit⟩

/-- Produce one dependent result offline. Its proof can be specialized repeatedly
without loading files in an acceptance or publication turn. -/
@[no_expose] def loadFrozen (matrix params radix radixOne : System.FilePath)
    (eval : Zcash.Pools.Sapling.Circuit.BellmanSetupPairing.Evaluator := .lean) :
    IO (Except CertifiedCircuit.LoadError { c : CertifiedCircuit // SelectedDeficit c }) := do
  return (← CertifiedCircuit.load matrix params radix radixOne eval).map fun c => ⟨c, selectedDeficit c⟩

end Downstream.NU8FrozenSprout
