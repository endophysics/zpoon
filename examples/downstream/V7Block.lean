module

public import Zcash.Experimental.NU8.Block.ResolverSource
public import Zcash.Experimental.NU8.Authorization.LegacyProofs
public import Zcash.Experimental.NU8.Authorization.Shielded.CompositionProofs

public section

namespace Downstream.V7Block
open Zcash.Experimental.NU8
open Zcash.Experimental.NU8.Block

/-- The legacy script consumer uses the very same occurrence and resolver row
as the block adapter. This applies to V7 transparent legacy inputs, not V5/V6. -/
theorem legacy_input {c p b ctx parent funding job budget q transcript certificate j tx rr v roots bundle i input}
    (source : Inventory c b) (made : Resolver.request b ctx parent funding job budget = .ok q)
    (accepted : (Authorization.Legacy.check p q transcript).2 = .ok certificate)
    (wireRow : b.view.transactions[j]? = some tx) (row : certificate.proposal.rows[j]? = some rr)
    (modern : rr.frame.body = .modern v roots) (present : v.transparent = some bundle)
    (used : bundle.body.effects.inputs[i]? = some input) :
    ∃ br s record, b.rows[j]? = some br ∧ br.source = tx.source ∧
      certificate.legacy[Authorization.Legacy.offset certificate.proposal j + i]? = some record ∧
      Authorization.Legacy.OriginalJob j i (Resolver.occurrence br) rr s v bundle input record.input ∧
      Authorization.Legacy.Execution record (.ok ()) := by
  obtain ⟨br, blockRow, _, cursor⟩ := source.ordered j tx wireRow
  obtain ⟨s, _, _, _, _, every⟩ := Authorization.Legacy.every_input accepted
    (Resolver.request_index made blockRow).1 row modern present
  obtain ⟨record, here, origin, execution⟩ := every i input used
  exact ⟨br,s,record,blockRow,cursor,here,origin,execution⟩

/-- The shielded scheduler is deliberately V7-only. Its planned bundle uses
that occurrence's resolved coins and full signing inventory. -/
theorem shielded_row {c p b ctx parent funding job budget q plan j tx rr v roots}
    (source : Inventory c b) (made : Resolver.request b ctx parent funding job budget = .ok q)
    (prepared : Authorization.Shielded.prepare p q = .ok plan)
    (wireRow : b.view.transactions[j]? = some tx) (row : plan.proposal.rows[j]? = some rr)
    (modern : rr.frame.body = .modern v roots) :
    ∃ br s bs, b.rows[j]? = some br ∧ br.source = tx.source ∧
      Authorization.Shielded.Planned p q plan j (Resolver.occurrence br) rr v roots s bs := by
  obtain ⟨br, blockRow, _, cursor⟩ := source.ordered j tx wireRow
  obtain ⟨s,bs,planned⟩ := Authorization.Shielded.prepare_modern prepared
    (Resolver.request_index made blockRow).1 row modern
  exact ⟨br,s,bs,blockRow,cursor,planned⟩

end Downstream.V7Block
