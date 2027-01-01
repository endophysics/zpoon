module

public import Zcash.Chain.Historical.SproutJoinSplitGroth16
public import Zcash.Validation.Historical.JoinSplitPlan.ProofSchedule

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Primitives Zcash.Validation.Historical MixedBlockValidation JoinSplitPlan

/-- The locally checked PHGR plan of the exact published edge, with the
original raw block, parent and received time, independently of native
verdicts. This does not certify spend knowledge or historical backing. -/
structure LocalSproutPhgr (p : Interpreters) (edge : Edge) : Prop where
  original : PreparedSource p.sha p.blake edge.before ⟨edge.source.raw, 0, edge.source.raw.size⟩
    edge.source.receivedAt edge.result.checked.scope
  verified : PhgrVerified edge.result.checked.scope

theorem LocalSproutPhgr.checked {p edge tx row}
    (installed : LocalSproutPhgr p edge)
    (checked : CheckedJoinSplit Blake2b256.hash edge.result tx row)
    (covered : row.input.revision = .phgr) :
    row.OriginalPhgr tx.authorization edge.result.prepared.era edge.result.commitments.projection edge.source.raw := by
  obtain ⟨_, done, selected⟩ := checked.inventory
  have planned := JoinSplitPlan.check_success done |>.1
  exact JoinSplitPlan.originalPhgr_of_plan installed.original.commitments.projection planned selected checked.row
    (installed.verified.proof planned selected checked.row covered)

/-- Select the indexed original occurrence, not a byte-based lookup into a
receipt set, even when two occurrences contain the same proof bytes. -/
theorem LocalSproutPhgr.atOccurrence {p edge site}
    (installed : LocalSproutPhgr p edge)
    (source : site ∈ SproutSource.fromOriginal edge.result.commitments.projection)
    (covered : Description.revision site.description = .phgr) :
    ∃ (tx : TransactionCalls) (row : ProofCall), row.site = site ∧
      row.OriginalPhgr tx.authorization edge.result.prepared.era edge.result.commitments.projection edge.source.raw := by
  exact installed.verified.atOccurrence installed.original.commitments.projection source covered

end Zcash.Chain.Historical.Branch
