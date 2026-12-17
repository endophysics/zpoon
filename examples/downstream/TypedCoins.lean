module

public import Zcash.Experimental.NU8

public section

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

open Zcash.Validation.Historical.UtxoProvenance

/-- Construct the exact table before asking whether any transaction succeeds.
Every resulting entry is live at that cut and has original creator bytes. -/
theorem certified_coins {sha hash blocks state} {parent : Parent}
    (history : CertifiedParent sha hash blocks state)
    (selected : Zcash.Experimental.NU8.Fees.Selected state.profile parent.economics.cut)
    (height : parent.economics.cut.parent = state.height)
    (next : parent.economics.cut.height = state.height + 1)
    (tip : parent.economics.cut.parentId = state.tip.toWireBytes)
    (entries : parent.entries = legacyEntries state.utxos)
    (bounds : LegacyRepresentable state.utxos)
    (nonnull : ∀ (k : Zcash.Types.OutPoint) u, state.utxos[k]? = some u → k.isNull = false) :
    ∃ t events, load state.profile.consensus parent.economics.cut parent.entries = .ok t ∧
      HistoryTrace state.profile.consensus blocks events ∧ ∀ k c, t[k]? = some c ↔
        ∃ origin, Live events origin ∧ origin.coin.point = k ∧ embedLegacy origin.coin = c ∧
          OriginalRecordedCreator sha hash blocks state origin := by
  obtain ⟨t,loaded,cert⟩ := load_certified history selected height next tip entries bounds nonnull
  obtain ⟨events,trace,_,coins⟩ := cert.original_inventory
  exact ⟨t,events,loaded,trace,coins⟩

end Downstream.TypedCoins
