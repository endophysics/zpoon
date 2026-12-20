module

public import Zcash.Experimental.NU8

public section
namespace Downstream.V7State
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.ShieldedState

/-- Read a proposed pool directly from the byte consumer. Neither an imported
candidate map nor successful shielded authorization is a premise. -/
theorem candidate {sha pedersen sinsemilla s q c}
    (ok : construct sha pedersen sinsemilla s q = .ok c) (k : Pool) (key value : Zcash.Types.Hash32) :
    (c.pools.get k).valueBalance = (k.parent s).valueBalance -
      (c.prepared.rows.map (fun e => e.balance k)).sum ∧
    ((c.pools.get k).nullifiers[key]? = some value ↔
      (key ∈ Inventory.keys k c.prepared.rows ∧ value = key) ∨
      (key ∉ Inventory.keys k c.prepared.rows ∧ (k.parent s).nullifiers[key]? = some value)) := by
  obtain ⟨_,_,_,_,_,exact⟩ := construct_sound ok
  exact ⟨exact.balances k,exact.nullifiers k key value⟩

/-- The extra authorization strength requires the actual covered, checked
plan at the same occurrence. It is not inferred from a proposed root. -/
theorem verified {sha s q} {c : Candidate} {verify : Verify Id} {coverage j tx r v digests}
    (prepared : prepare sha s q = .ok c.prepared)
    (ok : authorize (m := Id) verify c = .ok (.authorized c coverage))
    (hit : c.prepared.block.view.transactions[j]? = some tx)
    (row : c.prepared.proposal.rows[j]? = some r) (body : r.frame.body = .modern v digests) :
    ∃ (br : Block.Row), ∃ signed bundles, br.source = tx.source ∧
      Authorization.Shielded.Planned s.profile c.prepared.request coverage.plan j
        (Block.Resolver.occurrence br) r v digests signed bundles ∧
      Authorization.Shielded.Covered coverage.plan coverage.answers := by
  obtain ⟨covered,br,signed,bs,_,_,source,planned⟩ := verified_at prepared ok hit row body
  exact ⟨br,signed,bs,source,planned,covered⟩

end Downstream.V7State
