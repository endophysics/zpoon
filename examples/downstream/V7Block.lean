module

public import Zcash.Experimental.NU8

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

/-- A finished answer is consumed at its scheduled position on the same
original block row and signing context. Owner-specific verification remains
conditional on the premises exposed by `Block.finished_shielded`. -/
theorem finished_shielded_row {sha input b ctx checked p parent funding q plan answers coverage
    j tx rr v roots}
    (parsed : decodeExact sha Zcash.Primitives.Blake2b256.Model.hash input = .ok b)
    (matched : check Zcash.Primitives.Blake2b256.Model.hash ctx b = .ok checked)
    (made : Resolver.request b ctx parent funding input.job input.budget = .ok q)
    (prepared : Authorization.Shielded.prepare p q = .ok plan)
    (finished : Authorization.Shielded.finish plan answers = .ok coverage)
    (wireRow : b.view.transactions[j]? = some tx)
    (row : plan.proposal.rows[j]? = some rr)
    (modern : rr.frame.body = .modern v roots) :
    Authorization.Shielded.Covered plan answers ∧
    ∃ br s bs, b.rows[j]? = some br ∧ br.ordinal = j ∧ br.source = tx.source ∧
      rr.frame.request = Resolver.occurrence br ∧
      Authorization.Shielded.Planned p q plan j (Resolver.occurrence br) rr v roots s bs ∧
      ∀ (i : Nat) job, plan.rows.flatten[i]? = some job →
        ∃ a : Authorization.Shielded.Answer, answers[i]? = some a ∧ a.job = job ∧ a.checked = true ∧
          ∀ receipt ∈ a.receipts, receipt.accepted = true := by
  obtain ⟨_,_,_,_,_,_,covered,br,s,bs,blockRow,ord,cursor,request,_,_,_,_,planned,atJob,_,_⟩ :=
    Block.finished_shielded parsed matched made prepared finished wireRow row modern
  exact ⟨covered,br,s,bs,blockRow,ord,cursor,request,planned,atJob⟩

end Downstream.V7Block
