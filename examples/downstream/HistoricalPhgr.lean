module

public import Zcash.Runtime.Historical.SproutPublication
public import Zcash.Runtime.Historical.RedJubjub.CoveredExecution

@[expose] public section

namespace Downstream.HistoricalPhgr

open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Runtime.Historical.BranchProbe Zcash.Runtime.Historical.RedJubjub
open Zcash.Validation.Historical Zcash.Validation.Historical.JoinSplitPlan

/-- Read the original proof and all five selected-key equations from an
installed occurrence. No PHGR provider or statement-opening assumption is
needed. This is verification compatibility, not knowledge soundness. -/
theorem installed_equation {p edge site} (installed : LocalSproutPhgr p edge)
    (original : site ∈ SproutSource.fromOriginal edge.result.commitments.projection)
    (covered : Description.revision site.description = .phgr) (key : PHGR.SelectedKey) :
    ∃ (tx : TransactionCalls) (row : ProofCall), row.site = site ∧
      row.OriginalPhgr tx.authorization edge.result.prepared.era edge.result.commitments.projection edge.source.raw ∧
      PHGR.ProofEquation key (pack .phgr row.input.inputs.packingBytes) (row.proofSpan.extract edge.source.raw) := by
  obtain ⟨tx, row, same, source⟩ := installed.atOccurrence original covered
  exact ⟨tx, row, same, source, source.selectedEquation key⟩

/-- Fresh retained publication obtains the normalized proofs from the actual
selected-state backend on its replacement suffix, not the incumbent rows. -/
theorem retained {p providers limit book key result}
    (selected : providers.sproutPhgr.mode ≠ .native)
    (laws : StateIOExchanges p providers (replayBackend providers (withSelectedState providers)))
    (ran : Returned (publishRetained providers limit (withSelectedState providers) book key) result)
    (success : result.status = .published) :
    ∃ common fresh, Suffix common fresh result.book.current.active ∧
      ∀ edge ∈ fresh, LocalSproutPhgr p edge := by
  have owns : ∀ b, Returned (backend providers) b → PhgrProofAuthorizer providers (withSelectedState providers b) :=
    fun _ issued => worker_phgrAuthorizer selected issued false
  obtain ⟨_, common, fresh, _, _, _, _, suffix, _, verified, _⟩ := publishRetained_phgr laws owns ran success
  exact ⟨common, fresh, suffix, verified⟩

/-- The same original proof relation on the sequential route. The step
computes preparation from the frame, including both digest exchanges. -/
theorem sequential_equation {check keys config before frame step out raw site}
    (ran : Returned (historicalCoveredLocalStep check keys config before frame) step)
    (success : step.finished = some out) (original : frame.original raw)
    (selected : frame.phgrMode ≠ .native)
    (occurrence : site ∈ SproutSource.fromOriginal out.result.commitments.projection)
    (covered : Description.revision site.description = .phgr) (key : PHGR.SelectedKey) :
    step.installed = out.result.after ∧
      ∃ (tx : TransactionCalls) (row : ProofCall), row.site = site ∧
        row.OriginalPhgr tx.authorization out.result.prepared.era out.result.commitments.projection raw ∧
        PHGR.ProofEquation key (pack .phgr row.input.inputs.packingBytes) (row.proofSpan.extract raw) := by
  obtain ⟨published, source, verified⟩ := historicalCoveredLocal_phgr ran success original selected
  obtain ⟨tx, row, same, proof⟩ := verified.atOccurrence source.commitments.projection occurrence covered
  exact ⟨published, tx, row, same, proof, proof.selectedEquation key⟩

end Downstream.HistoricalPhgr
