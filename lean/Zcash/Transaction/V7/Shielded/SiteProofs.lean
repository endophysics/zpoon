module

public import Zcash.Transaction.V7.Shielded.Sites
public import Zcash.Transaction.V7.Shielded.IndexProofs
public import Zcash.Transaction.V7.Shielded.ProjectionProofs

@[expose] public section

namespace Zcash.Transaction.V7.Shielded
open Zcash.Encoding.Fields

theorem context_index {v i b} : context v (some i) = some b ↔
    v = some 0 ∧ i < 65536 ∧ b = appendLE .empty 2 i := by
  by_cases hv : v = some 0 <;> by_cases hi : i < 65536 <;> simp [context, hv, hi, eq_comm]

theorem context_binding {v b} : context v none = some b ↔ v = some 0 ∧ b = .empty := by
  by_cases hv : v = some 0 <;> simp [context, hv, eq_comm]

theorem context_readback {v i b} (h : context v (some i) = some b) :
    b.size = 2 ∧ LESpec 2 ⟨b,0,b.size⟩ i ⟨b,2,b.size⟩ := by
  obtain ⟨_, bound, rfl⟩ := context_index.mp h
  exact ⟨by simp [appendLE_size], by simpa [appendLE_size] using appendLE_spec .empty 2 i bound⟩

private theorem pairLookup {α β} {xs : List α} {ys : List β} {i : Nat} {x y}
    (a : xs[i]? = some x) (b : ys[i]? = some y) : (xs.zip ys)[i]? = some (x,y) := by
  obtain ⟨lx, rfl⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨ly, rfl⟩ := List.getElem?_eq_some_iff.mp b
  exact List.getElem?_eq_some_iff.mpr ⟨by rw [List.length_zip]; omega, by simp⟩

theorem Source.saplingSites {c p} (s : Source c p) {x} (hit : p.sapling = some x) :
    x.owner.Original p.envelope 2 ∧ (spendSites x).length = x.body.effects.spends.length ∧
    (∀ (i : Nat) spend, x.body.effects.spends[i]? = some spend →
      ∃ proof sig, x.body.auth.spendProofs[i]? = some proof ∧ x.body.auth.spendSigs[i]? = some sig ∧
        (spendSites x)[i]? = some ⟨x.owner, .spend i spend.span proof, sig⟩) ∧
    ∃ a b, RecordSpec a (saplingBinding x).record b ∧ Located x.owner.authCursor a b := by
  have src := s.sapling
  rw [hit, SelectionSpec] at src
  obtain ⟨np,ns,_⟩ := src.2.cardinality
  refine ⟨src.1, by simp [spendSites, np, ns], ?_, src.2.binding⟩
  intro i spend idx
  obtain ⟨proof,sig,_,_,_,_,_,_,_,_,pi,si,_⟩ := src.2.spend idx
  exact ⟨proof,sig,pi,si,by simp [spendSites, List.getElem?_zipIdx, pairLookup idx (pairLookup pi si)]⟩

theorem Source.protocolSites {c p} (s : Source c p) (pool : Pool) {x}
    (hit : p.protocol pool = some x) :
    x.owner.Original p.envelope pool.typeId ∧ (actionSites x).length = x.body.effects.actions.length ∧
    (∀ (i : Nat) action, x.body.effects.actions[i]? = some action →
      ∃ sig, x.body.auth.actionSigs[i]? = some sig ∧
        (actionSites x)[i]? = some ⟨x.owner, .action i action.span x.body.auth.proof, sig⟩) ∧
    ∃ a b, RecordSpec a (protocolBinding x).record b ∧ Located x.owner.authCursor a b := by
  have src := s.protocol pool
  rw [hit, SelectionSpec] at src
  have ns := src.2.cardinality.1
  refine ⟨src.1, by simp [actionSites, ns], ?_, src.2.binding⟩
  intro i act idx
  obtain ⟨sig,_,_,_,_,_,_,_,si,_⟩ := src.2.action idx
  exact ⟨sig,si,by simp [actionSites, List.getElem?_zipIdx, pairLookup idx si]⟩

end Zcash.Transaction.V7.Shielded
