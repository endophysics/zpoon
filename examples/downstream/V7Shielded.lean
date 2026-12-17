module

public import Zcash.Experimental.NU8
meta import Zcash.Experimental.NU8

public section

namespace Downstream.V7Shielded
open Zcash.Encoding.Fields Zcash.Transaction.V7.Shielded

/-- Source locations, not a decoded point, verified proof or signing message. -/
structure SpendInput where
  effect : Zcash.Pools.Sapling.WireV5.Spend.View
  anchor : Span
  proof : Span
  site : UseSite
  physicalDelta : Option (Occurrence Int)
  balance : Int

def spend {c : Cursor} (p : Checked c) (i : Nat) : Option SpendInput := do
  let x ← p.view.sapling
  return ⟨← x.body.effects.spends[i]?, ← x.body.auth.anchor, ← x.body.auth.spendProofs[i]?,
    ← (spendSites x)[i]?, x.owner.delta, x.owner.balance⟩

theorem available {c : Cursor} (p : Checked c) {x i effect} (hit : p.view.sapling = some x)
    (idx : x.body.effects.spends[(i : Nat)]? = some effect) :
    ∃ r, spend p i = some r ∧ r.effect = effect ∧ r.site.owner.Original p.view.envelope 2 ∧
      r.site.role = .spend i effect.span r.proof ∧ r.physicalDelta = x.owner.delta := by
  obtain ⟨owner, _, sites, _⟩ := p.source.saplingSites hit
  obtain ⟨proof, sig, pi, _, si⟩ := sites i effect idx
  have s := p.source.sapling
  rw [hit, SelectionSpec] at s
  obtain ⟨_,_,a,_,_,_,_,_,_,_,_,_,ha,_⟩ := s.2.spend idx
  exact ⟨⟨effect,a,proof,⟨x.owner,.spend i effect.span proof,sig⟩,x.owner.delta,x.owner.balance⟩,
    by simp [spend, hit, idx, ha, pi, si], rfl, owner, rfl, rfl⟩

-- A structurally framed Spend. Dummy field bytes have no cryptographic meaning.
private def bytes (n : Nat) (b : UInt8) : ByteArray := ⟨Array.replicate n b⟩
private def sample : ByteArray :=
  ByteArray.mk #[7,0,0,128, 32,163,135,135, 1,0,0,0, 0,0,0,0,
    0, 1,2,0,98,1] ++ bytes 96 4 ++ ByteArray.mk #[0, 1,2,0,253,100,1] ++
    bytes 32 5 ++ bytes 192 6 ++ ByteArray.mk #[1,0] ++ bytes 64 7 ++ ByteArray.mk #[1,0] ++ bytes 64 8

private def inspect : Bool := Id.run do
  let c : Cursor := ⟨sample,0,sample.size⟩
  let .ok p := project ⟨.forCursor c,1⟩ c | return false
  let some x := spend p 0 | return false
  return decide (x.anchor.extract c.bytes = bytes 32 5 ∧ x.proof.extract c.bytes = bytes 192 6 ∧
    x.site.context = some ⟨#[0,0]⟩ ∧ x.site.record.signature.extract c.bytes = bytes 64 7 ∧
    x.physicalDelta = none ∧ x.balance = 0 ∧ p.reconstruct = some sample)

#guard inspect
end Downstream.V7Shielded
