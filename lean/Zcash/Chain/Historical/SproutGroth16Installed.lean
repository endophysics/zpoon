module

public import Zcash.Chain.Historical.SproutJoinSplitGroth16
public import Zcash.Validation.Historical.JoinSplitPlan.Groth16Schedule

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Primitives Zcash.Validation.Historical MixedBlockValidation JoinSplitPlan

/-- The locally verified original plan of the exact issued edge, with the
parent, received time and returned successor carried by that same edge. -/
structure LocalSproutGroth16 (p : Interpreters) (edge : Edge) : Prop where
  original : PreparedSource p.sha p.blake edge.before ⟨edge.source.raw, 0, edge.source.raw.size⟩
    edge.source.receivedAt edge.result.checked.scope
  verified : Groth16Verified edge.result.checked.scope

theorem LocalSproutGroth16.checkedLocal {p edge tx row}
    (installed : LocalSproutGroth16 p edge)
    (checked : CheckedJoinSplit Blake2b256.hash edge.result tx row)
    (covered : row.input.revision = .groth16) : row.LocalGroth16 := by
  obtain ⟨_, done, selected⟩ := checked.inventory
  exact installed.verified.proof (JoinSplitPlan.check_success done).1 selected checked.row covered

theorem LocalSproutGroth16.checked {p edge tx row}
    (installed : LocalSproutGroth16 p edge)
    (checked : CheckedJoinSplit Blake2b256.hash edge.result tx row)
    (covered : row.input.revision = .groth16) : row.OriginalGroth16 tx.authorization edge.source.raw := by
  obtain ⟨_, done, selected⟩ := checked.inventory
  exact JoinSplitPlan.originalGroth16_of_plan installed.original.commitments.projection
    (JoinSplitPlan.check_success done).1 selected checked.row (installed.checkedLocal checked covered)

/-- Covers the original ordered slots, not a byte-based lookup into a receipt
set. No knowledge extraction or circuit/setup correspondence is inferred. -/
theorem LocalSproutGroth16.atOccurrence {p edge site}
    (installed : LocalSproutGroth16 p edge)
    (source : site ∈ SproutSource.fromOriginal edge.result.commitments.projection)
    (covered : Description.revision site.description = .groth16) :
    ∃ (tx : TransactionCalls) (row : ProofCall), row.site = site ∧ row.OriginalGroth16 tx.authorization edge.source.raw := by
  obtain ⟨inventory, planned, verified⟩ := installed.verified
  have projection := installed.original.commitments.projection
  obtain ⟨tx, selected, row, member, same⟩ := JoinSplitPlan.select_source projection planned source
  have bytes := JoinSplitPlan.proof_bytes_source projection planned selected member
  obtain ⟨_, _, _, _, _, _, revision, _⟩ := bytes
  have revision := revision.trans (same.symm ▸ covered)
  exact ⟨tx, row, same, JoinSplitPlan.originalGroth16_of_plan projection planned selected member
    (Groth16Verified.proof ⟨inventory, planned, verified⟩ planned selected member revision)⟩

end Zcash.Chain.Historical.Branch
