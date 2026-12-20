module

public import Zcash.Experimental.NU8.Policy.Proofs

public section
namespace Downstream.NU8Policy
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Policy

/-- An external consumer can recover the exact selected header and original
resolver inventory before receiving any Script or PQ answers. -/
theorem inventory {sha q p} (ok : prepare q (pureBuilder sha q.input) = .ok p) :
    p.request.transactions = Block.Resolver.manifest p.block ∧
    p.proposal.rows.length = p.flight.transactions.length := by
  obtain ⟨_,_,_,_,_,_,manifest,_,_,count⟩ := (prepare_pure ok).bindings
  exact ⟨manifest,count⟩

theorem budget {sha q b a r} (ok : (submit sha q b a).2 = .ok r) :
    r.charges.total ≤ 20000 ∧ r.charges.dynamic ≤ r.charges.covered / 7812 := by
  obtain ⟨_,checked⟩ := submit_sound ok
  obtain ⟨_,_,_,_,_,_,limit,bytes,_⟩ := checked.resources
  exact ⟨limit,bytes⟩

end Downstream.NU8Policy
