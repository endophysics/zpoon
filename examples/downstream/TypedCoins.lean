import Zcash.Experimental.NU8

namespace Downstream.TypedCoins
open Zcash.Experimental.NU8.Coins Zcash.Transaction.Digest.V7 Zcash.Primitives.Blake2b256

/-- The caller supplies the original batch and retained cut, not signing
amounts or a second transfer. This does not verify any signature. -/
theorem transfer_and_messages {p q out} {j : Nat} {x r v roots}
    (ok : (submit p q).2 = .ok out) (input : q.transactions[j]? = some x)
    (row : out.rows[j]? = some r) (body : r.frame.body = .modern v roots) :
    ∃ e s, out.economics.rows[j]? = some e ∧ out.signatures[j]? = some (some s) ∧
      e.flows.transparent = r.flow ∧ Computation Model.hash (signingQuery q.parameters r) s ∧
      CoinsMatch s.view x.ordinal (signingCoins r) ∧
      Fidelity (signingCoins r) (legacySpent r.spent) (pqSpent r.spent) := by
  obtain ⟨_,_,s,e,sign,amounts,_,_,flow,_,_,_,_,meaning,matched,fidelity,_⟩ :=
    submit_modern ok input row body
  exact ⟨e,s,amounts,sign,flow,meaning,matched,fidelity⟩

/-- No ancestry assertion about the parent is needed for this distinction. -/
theorem no_later_origin {p q out r c creator} (ok : (submit p q).2 = .ok out)
    (used : r ∈ out.rows) (spent : c ∈ r.spent) (site : creator ∈ out.rows)
    (hash : c.point.hash = creator.frame.txid) :
    creator.frame.request.ordinal < r.frame.request.ordinal := by
  obtain ⟨_,_,inventory⟩ := submit_inventory ok
  exact inventory.prior r used c spent creator site hash

end Downstream.TypedCoins
