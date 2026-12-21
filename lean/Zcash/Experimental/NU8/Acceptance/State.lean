module

public import Zcash.Experimental.NU8.Acceptance.Contract
public import Zcash.Experimental.NU8.Coins.LegacyProofs
public import Zcash.Chain.Historical.BranchJournal

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Chain.Historical Zcash.Types
open Zcash.Validation.Historical (UtxoTable Utxo)

/-- The extra coordinates are compared in addition to *all* old coordinates.
The old table is a deterministic function of `entries`, so this test never
needs to rebuild it or compare two balanced-tree representations. -/
def ConsensusEq (a b : State) : Prop :=
  a.profile = b.profile ∧ a.height = b.height ∧ a.tip = b.tip ∧ a.chainWork = b.chainWork ∧
  a.headers = b.headers ∧ a.entries = b.entries ∧ Branch.SproutEq a.sprout b.sprout ∧
  Branch.NotePoolEq a.sapling b.sapling ∧ Branch.NotePoolEq a.orchard b.orchard ∧
  Branch.NotePoolEq a.ironwood b.ironwood ∧ a.history = b.history ∧
  a.transparentValueBalance = b.transparentValueBalance ∧ a.deferredValueBalance = b.deferredValueBalance ∧
  a.fdldf = b.fdldf ∧ a.nsmValueBalance = b.nsmValueBalance ∧ a.prefix.toList = b.prefix.toList

instance (a b : State) : Decidable (ConsensusEq a b) := by unfold ConsensusEq; infer_instance

theorem ConsensusEq.refl (s : State) : ConsensusEq s s := by
  simp [ConsensusEq, Branch.SproutEq, Branch.NotePoolEq]

theorem ConsensusEq.complete {a b : State} (h : ConsensusEq a b) :
    Branch.ConsensusEq a.asState b.asState ∧ a.entries = b.entries ∧ a.fdldf = b.fdldf := by
  obtain ⟨p,h,t,w,c,e,s,sa,o,i,m,v,d,f,n,before⟩ := h
  exact ⟨⟨p,h,t,w,c,by simp only [State.asState, ShieldedState.legacyUtxos, State.parent, e],
    s,sa,o,i,m,v,d,n,before⟩,e,f⟩

/-- Only the transient index is erased. Physical output ordinals, creator
height, raw version, coinbase bit and the entire typed payload survive. -/
def retainCoin (c : Coins.Coin) : Coins.Coin := { c with creator := none }

def retainedEntries (t : Coins.Table) : List (OutPoint × Coins.Coin) :=
  t.toList.map fun (k,c) => (k,retainCoin c)

theorem retained_iff (t : Coins.Table) (k : OutPoint) (c : Coins.Coin) :
    (k,c) ∈ retainedEntries t ↔ ∃ old, t[k]? = some old ∧ retainCoin old = c := by
  simp only [retainedEntries, List.mem_map, Prod.exists, Prod.mk.injEq,
    Std.TreeMap.mem_toList_iff_getElem?_eq_some]
  exact ⟨fun ⟨_,x,h,rfl,e⟩ => ⟨x,h,e⟩, fun ⟨x,h,e⟩ => ⟨k,x,h,rfl,e⟩⟩

/-- Only the activation predecessor is lifted. This is a representation
conversion; the history theorem supplies ancestry, not the converter. -/
def embed (s : Zcash.Validation.Historical.State) : State :=
  ⟨s.profile,s.height,s.tip,s.chainWork,s.headers,Coins.legacyEntries s.utxos,s.sprout,
    s.sapling,s.orchard,s.ironwood,s.history,s.transparentValueBalance,s.deferredValueBalance,
    0,s.nsmValueBalance,s.prefix⟩

structure Embedding (old : Zcash.Validation.Historical.State) (s : State) : Prop where
  inherited : Branch.ConsensusEq s.asState old
  entries : ∀ k c, (k,c) ∈ s.entries ↔ ∃ u, old.utxos[k]? = some u ∧ Coins.embedLegacy u = c
  noPQ : ∀ e ∈ s.entries, e.2.payload.kind = .legacy
  lockbox : s.fdldf = 0
  reserve : s.reserve = old.logicalNsmValueBalance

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

theorem reserve_after_seed (s : State) (h : s.profile.consensus.activations.nu7 = some 480)
    (activated : 599 ≤ s.height) : s.reserve = s.nsmValueBalance := by
  cases params : s.profile.consensus.nu7 <;>
    simp [State.reserve, h, params, Zcash.Accounting.Historical.nsmLogicalReserve, show s.height ≠ 479 by omega]

end Zcash.Experimental.NU8.Acceptance
