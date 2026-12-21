module

public import Zcash.Experimental.NU8.Acceptance.State
public import Zcash.Experimental.NU8.Coins.LegacyProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Chain.Historical Zcash.Types
open Zcash.Validation.Historical (UtxoTable Utxo)

theorem ConsensusEq.complete {a b : State} (h : ConsensusEq a b) :
    Branch.ConsensusEq a.asState b.asState ∧ a.entries = b.entries ∧ a.fdldf = b.fdldf := by
  obtain ⟨p,h,t,w,c,e,s,sa,o,i,m,v,d,f,n,before⟩ := h
  exact ⟨⟨p,h,t,w,c,by simp only [State.asState, ShieldedState.legacyUtxos, State.parent, e],
    s,sa,o,i,m,v,d,n,before⟩,e,f⟩

theorem retained_iff (t : Coins.Table) (k : OutPoint) (c : Coins.Coin) :
    (k,c) ∈ retainedEntries t ↔ ∃ old, t[k]? = some old ∧ retainCoin old = c := by
  simp only [retainedEntries, List.mem_map, Prod.exists, Prod.mk.injEq,
    Std.TreeMap.mem_toList_iff_getElem?_eq_some]
  exact ⟨fun ⟨_,x,h,rfl,e⟩ => ⟨x,h,e⟩, fun ⟨x,h,e⟩ => ⟨k,x,h,rfl,e⟩⟩

private theorem legacy_roundtrip (t : UtxoTable) : (Std.TreeMap.ofList t.toList : UtxoTable).toList = t.toList := by
  apply Std.TreeMap.equiv_iff_toList_eq.mp
  apply Std.TreeMap.Equiv.of_forall_constGet?_eq
  intro k
  cases h : t[k]? with
  | none =>
    letI : BEq OutPoint := ⟨fun a b => decide (a = b)⟩
    letI : LawfulBEq OutPoint := {
      eq_of_beq := of_decide_eq_true
      rfl := decide_eq_true rfl }
    letI : Std.LawfulBEqCmp (compare : OutPoint → OutPoint → Ordering) :=
      ⟨by intros; simp⟩
    apply Std.TreeMap.getElem?_ofList_of_contains_eq_false
    apply Bool.eq_false_iff.mpr
    intro hit
    have mem : k ∈ t.toList.map Prod.fst := List.contains_iff_mem.mp hit
    obtain ⟨⟨a,u⟩,found,e⟩ := List.mem_map.mp mem
    change a = k at e
    subst a
    have contra := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp found
    rw [h] at contra
    contradiction
  | some v =>
    exact Std.TreeMap.getElem?_ofList_of_mem (by simp) Std.TreeMap.distinct_keys_toList
      (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h)

private theorem legacy_decode (xs : List (OutPoint × Utxo)) :
    ((xs.map fun (k,u) => (k,Coins.embedLegacy u)).filterMap fun (k,c) => match c.payload with
      | .legacy o => some (k, Utxo.mk c.point ⟨o.value, o.scriptPubKey⟩ c.created c.coinbase c.version)
      | .pq _ => none) = xs := by
  induction xs with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨k,⟨p,⟨v,script⟩,h,b,ver⟩⟩
    exact congrArg (_ :: ·) ih

theorem embed_exact (s : Zcash.Validation.Historical.State) : Embedding s (embed s) := by
  have table : (embed s).asState.utxos.toList = s.utxos.toList := by
    exact (congrArg (fun xs => (Std.TreeMap.ofList xs : UtxoTable).toList)
      (legacy_decode s.utxos.toList)).trans (legacy_roundtrip s.utxos)
  have entries (k c) : (k,c) ∈ (embed s).entries ↔
      ∃ u, s.utxos[k]? = some u ∧ Coins.embedLegacy u = c := by
    simp only [embed, Coins.legacyEntries, List.mem_map, Prod.exists, Prod.mk.injEq,
      Std.TreeMap.mem_toList_iff_getElem?_eq_some]
    exact ⟨fun ⟨_,u,h,rfl,e⟩ => ⟨u,h,e⟩,fun ⟨u,h,e⟩ => ⟨k,u,h,rfl,e⟩⟩
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,table,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl⟩,entries,?_,rfl,rfl⟩
  · simp [Branch.SproutEq, State.asState, embed]
  · simp [Branch.NotePoolEq, State.asState, embed]
  · simp [Branch.NotePoolEq, State.asState, embed]
  · simp [Branch.NotePoolEq, State.asState, embed]
  · rintro ⟨k,c⟩ member
    obtain ⟨u,_,rfl⟩ := (entries k c).mp member
    rfl

theorem reserve_after_seed (s : State) {seed : Nat}
    (h : s.profile.consensus.activations.nu7 = some seed)
    (positive : 0 < seed) (activated : seed ≤ s.height) : s.reserve = s.nsmValueBalance := by
  cases params : s.profile.consensus.nu7 <;>
    simp [State.reserve, h, params, Zcash.Accounting.Historical.nsmLogicalReserve,
      show s.height ≠ seed - 1 by omega]


end Zcash.Experimental.NU8.Acceptance
