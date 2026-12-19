module

public import Zcash.Experimental.NU8.Block.Spec
public import Zcash.Experimental.NU8.Block.ResolverProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Block.Resolver
open Zcash.Experimental.NU8

/-- The complete original wire inventory, not identifier equality, supplies
membership and the original bounded source at every position. -/
theorem original_index {c b ctx parent funding job budget q p out j tx}
    (source : Inventory c b)
    (made : request b ctx parent funding job budget = .ok q)
    (ok : (Authorization.submit p q).2 = .ok out)
    (hit : b.view.transactions[j]? = some tx) :
    ∃ r resolved, b.rows[j]? = some r ∧ out.rows[j]? = some resolved ∧
      r.ordinal = j ∧ r.source = tx.source ∧
      resolved.frame.request = occurrence r ∧ resolved.frame.txid = r.txid ∧
      Coins.Original q.parameters (occurrence r) resolved.frame ∧
      sameRoots r resolved.frame = true ∧ Coins.Aligned resolved.frame.inputs resolved.spent := by
  obtain ⟨r,row,ord,cursor⟩ := source.ordered j tx hit
  obtain ⟨resolved,atRow,req,id,original,_,roots,aligned⟩ := resolved_index made ok row
  exact ⟨r,resolved,row,atRow,ord,cursor,req,id,original,roots,aligned⟩

theorem original_count {c b ctx parent funding job budget q p out}
    (source : Inventory c b)
    (made : request b ctx parent funding job budget = .ok q)
    (ok : (Authorization.submit p q).2 = .ok out) :
    out.rows.length = b.view.transactions.length :=
  (coverage made ok).2.trans source.count

end Zcash.Experimental.NU8.Block.Resolver
