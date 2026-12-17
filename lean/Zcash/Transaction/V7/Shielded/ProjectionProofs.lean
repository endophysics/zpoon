module

public import Zcash.Transaction.V7.Shielded.Projection
public import Zcash.Transaction.V7.Shielded.ReaderProofs
public import Zcash.Transaction.V7.Envelope.PayloadProofs
public import Zcash.Transaction.V7.Envelope.Proofs

@[expose] public section

namespace Zcash.Transaction.V7.Shielded
open Zcash.Encoding.Fields Laws

private theorem select_iff {α} (v : Envelope.View) (t : Nat) (cap : Nat)
    (read : Nat → Cursor → Cursor → Except BodyError α)
    (R : Cursor → Cursor → α → Prop) (charge : α → Nat)
    (law : ∀ b e a x, read b e a = .ok x ↔ R e a x ∧ charge x ≤ b) (x : Option (Owned α)) :
    select v t (read cap) = .ok x ↔ SelectionSpec v t R x ∧ cost charge x ≤ cap := by
  by_cases known : (v.join t).variant = some 0
  · cases eff : (v.join t).effect with
    | none => cases x <;> simp [select, SelectionSpec, Owner.Original, known, eff]
    | some e =>
      cases auth : (v.join t).auth with
      | none => cases x <;> simp [select, SelectionSpec, Owner.Original, known, eff, auth]
      | some a =>
        cases x with
        | none =>
          simp only [select, known, ite_true, eff, auth, bind_ok, pure_ok, SelectionSpec]
          simp
        | some x =>
          rcases x with ⟨⟨source, effect, authorization, delta⟩, body⟩
          simp only [select, known, ite_true, eff, auth, bind_ok, map_ok, law, pure_ok,
            Option.some.injEq, Owned.mk.injEq, Owner.mk.injEq, SelectionSpec, Owner.Original,
            cost, Option.elim_some, true_and]
          constructor
          · rintro ⟨_, ⟨s,b⟩, ⟨rfl,rfl,rfl,rfl⟩, rfl⟩
            exact ⟨⟨⟨rfl,rfl,rfl,rfl⟩,s⟩,b⟩
          · rintro ⟨⟨⟨rfl,rfl,rfl,rfl⟩,s⟩,b⟩
            exact ⟨_,⟨s,b⟩,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  · cases x <;> simp [select, SelectionSpec, Owner.Original, known, cost]

/-- A component may consume just the paired Sapling entry of an exact
envelope, leaving even registered non-target bodies uninterpreted. -/
theorem selectSapling_iff (v : Envelope.View) (cap : Nat) (s : Option (Owned Sapling.View)) :
    select v 2 (Sapling.decode cap) = .ok s ↔
      SelectionSpec v 2 Sapling.BodySpec s ∧ cost saplingCost s ≤ cap :=
  select_iff v 2 cap Sapling.decode Sapling.BodySpec saplingCost Sapling.decode_iff s

/-- Independent exact-envelope grammar and paired body sources characterize all
successes, including sufficiency of the cumulative operational allowance. -/
theorem decodeWithBudget_iff (b : Budget) (c : Cursor) (p : Projection) :
    decodeWithBudget b c = .ok p ↔ Source c p ∧ b.Allows p := by
  rcases p with ⟨v,s,o,i⟩
  simp only [decodeWithBudget, bind_ok, Prod.exists, map_ok, Envelope.decodeExactWithBudget_iff,
    select_iff _ _ _ Sapling.decode Sapling.BodySpec saplingCost Sapling.decode_iff,
    select_iff _ _ _ (Protocol.decode .orchard) (Protocol.BodySpec .orchard) protocolCost
      (Protocol.decode_iff .orchard),
    select_iff _ _ _ (Protocol.decode .ironwood) (Protocol.BodySpec .ironwood) protocolCost
      (Protocol.decode_iff .ironwood), pure_ok, Projection.mk.injEq, Budget.Allows, Projection.items]
  constructor
  · rintro ⟨_,n,⟨h,outer,last⟩,_,⟨hs,cs⟩,_,⟨ho,co⟩,_,⟨hi,ci⟩,rfl,rfl,rfl,rfl⟩
    exact ⟨⟨⟨n,h,last⟩,hs,ho,hi⟩,outer,by omega⟩
  · rintro ⟨⟨⟨n,h,last⟩,hs,ho,hi⟩,outer,items⟩
    exact ⟨v,n,⟨h,outer,last⟩,s,⟨hs,by omega⟩,o,⟨ho,by omega⟩,i,⟨hi,by omega⟩,rfl,rfl,rfl,rfl⟩

theorem decodeWithBudget_mono {b bigger : Budget} {c : Cursor} {p : Projection}
    (decode : decodeWithBudget b c = .ok p) (more : bigger.Extends b) :
    decodeWithBudget bigger c = .ok p := by
  obtain ⟨s,outer,items⟩ := (decodeWithBudget_iff ..).mp decode
  exact (decodeWithBudget_iff ..).mpr ⟨s, outer.mono more.1, Nat.le_trans items more.2⟩

theorem Source.protocol {c p} (s : Source c p) (pool : Pool) :
    SelectionSpec p.envelope pool.typeId (Protocol.BodySpec pool) (p.protocol pool) := by
  cases pool
  · exact s.orchard
  · exact s.ironwood

theorem SelectionSpec.coverage {α v t R} {x : Option (Owned α)} (s : SelectionSpec v t R x) :
    x.isSome = true ↔ (v.join t).variant = some 0 := by
  cases x with
  | none => simp [SelectionSpec] at s; simp [s]
  | some a => exact ⟨fun _ => s.1.1, fun _ => rfl⟩

/-- Membership in *any* of the three original maps forces a unique typed slot.
This includes the delta-only case: the checked projection must then fail unless
both payloads exist. -/
theorem SelectionSpec.exhaustive {α c n v t R} {x : Option (Owned α)}
    (s : SelectionSpec v t R x) (wire : Envelope.ViewWireSpec c v n)
    (mem : (⟨t,0⟩ : Envelope.Key) ∈ Envelope.keys v.deltas ++ Envelope.keys v.effects ++ Envelope.keys v.auths) :
    ∃ a, x = some a ∧ a.owner.Original v t ∧ R a.owner.effectCursor a.owner.authCursor a.body := by
  have known := wire.join_variant mem
  cases x with
  | none => exact (s known).elim
  | some a => exact ⟨a,rfl,s⟩

private theorem key_of_member {α} {xs : List (Envelope.Located α)} {x : Envelope.Located α}
    (mem : x ∈ xs) : x.item.key ∈ Envelope.keys xs := List.mem_map.mpr ⟨x,mem,rfl⟩

private theorem selected_key {v : Envelope.View} {c n : Cursor} {t : Nat} {k : Envelope.Key}
    (s : Envelope.ViewWireSpec c v n) (known : (v.join t).variant = some 0)
    (mem : k ∈ Envelope.keys v.deltas ++ Envelope.keys v.effects ++ Envelope.keys v.auths)
    (id : k.typeId = t) : k = ⟨t,0⟩ := by
  have variant := s.join_variant mem
  rw [id, known] at variant
  cases k
  simp_all only [Option.some.injEq, eq_self]

/-- Both original records, including independent map indices and exact payload
bounds in the transaction's original backing array. -/
theorem Owner.Original.records {v t o c n} (s : Owner.Original v t o)
    (wire : Envelope.ViewWireSpec c v n) :
    v.effects[o.effect.1]? = some o.effect.2 ∧ v.auths[o.auth.1]? = some o.auth.2 ∧
    o.effect.2.item.key = ⟨t,0⟩ ∧ o.auth.2.item.key = ⟨t,0⟩ ∧
    o.effectCursor.Valid ∧ o.authCursor.Valid ∧
    o.effectCursor.bytes = c.bytes ∧ o.authCursor.bytes = c.bytes ∧
    c.position ≤ o.effectCursor.position ∧ o.effectCursor.limit ≤ n.position ∧
    c.position ≤ o.authCursor.position ∧ o.authCursor.limit ≤ n.position := by
  have he : Envelope.lookup v.effects t = some (o.effect.1,o.effect.2) := s.2.2.1
  have ha : Envelope.lookup v.auths t = some (o.auth.1,o.auth.2) := s.2.2.2.1
  obtain ⟨me,te⟩ := Envelope.lookup_mem he
  obtain ⟨ma,ta⟩ := Envelope.lookup_mem ha
  have ke := selected_key wire s.1 (List.mem_append.mpr (.inl (List.mem_append.mpr
    (.inr (key_of_member me))))) te
  have ka := selected_key wire s.1 (List.mem_append.mpr (.inr (key_of_member ma))) ta
  obtain ⟨ve,el,eu,eb,_⟩ := wire.payload_scope (.inl me)
  obtain ⟨va,al,au,ab,_⟩ := wire.payload_scope (.inr ma)
  simp only [Owner.effectCursor, Owner.authCursor, s.2.1]
  exact ⟨Envelope.lookup_index he, Envelope.lookup_index ha, ke, ka, ve, va, eb, ab, el, eu, al, au⟩

theorem Owner.Original.balance_source {v t o c n} (s : Owner.Original v t o)
    (wire : Envelope.ViewWireSpec c v n) :
    (o.delta = none ∧ (∀ d ∈ v.deltas, d.item.key.typeId ≠ t) ∧ o.balance = 0) ∨
    ∃ i d, o.delta = some (i,d) ∧ v.deltas[i]? = some d ∧ d.item.key = ⟨t,0⟩ ∧
      o.balance = d.item.body ∧ o.balance = signedI64Value c.bytes d.valueSpan.start ∧ o.balance ≠ 0 := by
  have eq : Envelope.lookup v.deltas t = o.delta := s.2.2.2.2
  cases hd : o.delta with
  | none =>
    refine .inl ⟨rfl, ?_, by simp [Owner.balance, Owner.physical, hd]⟩
    intro d mem same
    obtain ⟨i,found⟩ := Envelope.lookup_complete wire.2.2.2.2.deltas mem
    rw [same,eq,hd] at found
    contradiction
  | some entry =>
    obtain ⟨i,d⟩ := entry
    have found := eq.trans hd
    obtain ⟨mem,id⟩ := Envelope.lookup_mem found
    have key := selected_key wire s.1 (List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inl (key_of_member mem))))) id
    have value : o.balance = d.item.body := by simp [Owner.balance, Owner.physical, hd]
    exact .inr ⟨i,d,rfl,Envelope.lookup_index found,key,value, value.symm ▸ wire.delta_lookup_source found⟩

/-- Opaque occurrences retain their actual map ordinals; none are silently
reclassified by the payload decoder. -/
theorem opaqueEntries_iff {α} (xs : List (Envelope.Located α)) (i : Nat) (x : Envelope.Located α) :
    (i,x) ∈ opaqueEntries xs ↔ xs[i]? = some x ∧ ¬Understood x.item.key := by
  simp only [opaqueEntries, List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨y,j,mem,hit⟩
    split at hit
    · contradiction
    · simp only [Option.some.injEq, Prod.mk.injEq] at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨by simpa using List.mem_zipIdx_iff_getElem?.mp mem, by assumption⟩
  · rintro ⟨idx,opaqueKey⟩
    exact ⟨x,i,by simpa [List.mem_zipIdx_iff_getElem?] using idx, by simp [opaqueKey]⟩

end Zcash.Transaction.V7.Shielded
