module

public import Zcash.Primitives.PHGR.VerifierLaws
public import Zcash.Runtime.Historical.WorkerPhgr
public import Zcash.Runtime.Historical.RedJubjub.CoveredExecution

@[expose] public section

namespace Downstream.HistoricalPhgr

open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe Zcash.Runtime.Historical.RedJubjub
open Zcash.Runtime.Historical.BranchProbe.WorkerPhgr
open Zcash.Validation.Historical Zcash.Validation.Historical.JoinSplitPlan

/-- Read the original proof and all five selected-key equations from an
installed occurrence. No PHGR provider or statement-opening assumption is
needed. This is verification compatibility, not knowledge soundness. -/
theorem installed_equation {p edge site} (installed : LocalSproutPhgr p edge)
    (original : site ∈ SproutSource.fromOriginal edge.result.commitments.projection)
    (covered : Description.revision site.description = .phgr) (key : PHGR.SelectedKey) :
    ∃ (tx : TransactionCalls) (row : ProofCall), row.site = site ∧
      row.OriginalPhgr tx.authorization edge.result.prepared.era edge.result.commitments.projection edge.source.raw ∧
      PHGR.HistoricalVerification key (pack .phgr row.input.inputs.packingBytes) (row.proofSpan.extract edge.source.raw) := by
  obtain ⟨tx, row, same, source⟩ := installed.atOccurrence original covered
  exact ⟨tx, row, same, source, (source.selectedEquation key).historical⟩

/-- Given the chronological replacement ordinal and original JoinSplit
ordinal, read the equation over the submitted candidate's actual raw bytes.
The two ordinals do not rely on uniqueness of proof bytes or block hashes. -/
theorem retained_equation {p blocks fresh} (checked : Fresh p blocks fresh)
    {i j : Nat} {input : Candidate} {edge : Edge} {site}
    (entered : blocks[i]? = some input) (atEdge : fresh[i]? = some edge)
    (original : (SproutSource.fromOriginal edge.result.commitments.projection)[j]? = some site)
    (covered : Description.revision site.description = .phgr) (key : PHGR.SelectedKey) :
    edge.source = input.source ∧
      ∃ (tx : TransactionCalls) (row : ProofCall), row.site = site ∧
        row.OriginalPhgr tx.authorization edge.result.prepared.era edge.result.commitments.projection input.source.raw ∧
        PHGR.HistoricalVerification key (pack .phgr row.input.inputs.packingBytes) (row.proofSpan.extract input.source.raw) := by
  obtain ⟨enteredEdge, found, source, verified⟩ := checked.atCandidate entered
  cases Option.some.inj (found.symm.trans atEdge)
  refine ⟨source, ?_⟩
  rw [← source]
  exact installed_equation verified (List.mem_of_getElem? original) covered key

/-- The same original proof relation on the sequential route. The step
computes preparation from the frame, including both digest exchanges. -/
theorem sequential_equation {check keys deployment proofKeys before frame step out raw site}
    (ran : Returned (historicalCoveredLocalStep check keys (.local deployment) proofKeys before frame) step)
    (success : step.finished = some out) (original : frame.original raw)
    (occurrence : site ∈ SproutSource.fromOriginal out.result.commitments.projection)
    (covered : Description.revision site.description = .phgr) (key : PHGR.SelectedKey) :
    step.installed = out.result.after ∧
      ∃ (tx : TransactionCalls) (row : ProofCall), row.site = site ∧
        row.OriginalPhgr tx.authorization out.result.prepared.era out.result.commitments.projection raw ∧
        PHGR.HistoricalVerification key (pack .phgr row.input.inputs.packingBytes) (row.proofSpan.extract raw) := by
  obtain ⟨published, source, verified⟩ := historicalCoveredLocal_phgr ran success original
  obtain ⟨tx, row, same, proof⟩ := verified.atOccurrence source.commitments.projection occurrence covered
  exact ⟨published, tx, row, same, proof, (proof.selectedEquation key).historical⟩

#print axioms Zcash.Primitives.PHGR.checkProof_iff_historical
#print axioms retained_equation
#print axioms sequential_equation

end Downstream.HistoricalPhgr
