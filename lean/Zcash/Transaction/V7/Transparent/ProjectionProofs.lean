module

public import Zcash.Transaction.V7.Transparent.Assembly
public import Zcash.Transaction.V7.Transparent.ReaderProofs
public import Zcash.Transaction.V7.Envelope.PayloadProofs
public import Zcash.Transaction.V7.Envelope.Proofs

@[expose] public section

namespace Zcash.Transaction.V7.Transparent
open Zcash.Encoding.Fields
open Zcash.Transaction.V7.Shielded.Laws

theorem select_iff (cap : Nat) (v : Envelope.View) (s : Selection) :
    select cap v = .ok s ↔ SelectionSpec v s ∧ s.cost ≤ cap := by
  cases variant : (v.join 0).variant with
  | none =>
    cases s <;> simp [select, SelectionSpec, Selection.cost, variant, Owner.Original]
  | some k =>
    by_cases zero : k = 0
    · subst k
      cases eff : (v.join 0).effect with
      | none => cases s <;> simp [select, SelectionSpec, Selection.cost, variant, eff, Owner.Original] <;> omega
      | some e =>
        let o : Owner := ⟨v,e,(v.join 0).auth,(v.join 0).delta⟩
        cases h : decode cap o.effectCursor o.authCursor with
        | error err =>
          simp only [o] at h
          cases s with
          | absent => simp only [select, variant, ite_true, eff, bind_ok, map_ok, pure_ok, h,
              reduceCtorEq, false_and, and_false, exists_false, SelectionSpec]
          | «opaque» k =>
            simp only [select, ite_true, eff, bind_ok, map_ok, pure_ok, h,
              reduceCtorEq, and_false, exists_false, SelectionSpec, variant, Option.some.injEq,
              Selection.cost, Nat.zero_le, and_true] <;> simp [eq_comm]
          | projected x =>
            rcases x with ⟨⟨source, effect, authorization, delta⟩, body⟩
            simp only [select, variant, ite_true, eff, h, bind_ok, map_ok, pure_ok,
              SelectionSpec, Owner.Original, Selection.cost, reduceCtorEq, false_iff,
              Option.some.injEq, true_and, false_and, exists_false]
            intro hs
            rcases hs with ⟨⟨⟨rfl, rfl, rfl, rfl⟩, bodySpec⟩, cost⟩
            have := (decode_iff cap o.effectCursor o.authCursor body).mpr ⟨bodySpec,cost⟩
            simp only [o] at this
            rw [h] at this
            contradiction
        | ok body =>
          have law := (decode_iff cap o.effectCursor o.authCursor body).mp h
          simp only [o] at h
          cases s with
          | absent => simp only [select, variant, ite_true, eff, bind_ok, map_ok, pure_ok, h,
              reduceCtorEq, false_and, and_false, exists_false, SelectionSpec]
          | «opaque» k =>
            simp only [select, ite_true, eff, bind_ok, map_ok, pure_ok, h,
              reduceCtorEq, and_false, exists_false, SelectionSpec, variant, Option.some.injEq,
              Selection.cost, Nat.zero_le, and_true] <;> simp [eq_comm]
          | projected x =>
            rcases x with ⟨⟨source, effect, authorization, delta⟩, b⟩
            simp only [select, ite_true, eff, h, bind_ok, map_ok, pure_ok,
              Selection.projected.injEq, Owned.mk.injEq, Owner.mk.injEq, SelectionSpec,
              Owner.Original, Selection.cost, variant, Option.some.injEq, Except.ok.injEq, true_and]
            constructor
            · rintro ⟨_,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
              exact ⟨⟨⟨rfl,rfl,rfl,rfl⟩,law.1⟩,law.2⟩
            · rintro ⟨⟨⟨rfl,rfl,rfl,rfl⟩,spec⟩,cost⟩
              have same := (decode_iff cap o.effectCursor o.authCursor b).mpr ⟨spec,cost⟩
              simp only [o] at same
              rw [h] at same
              cases same
              exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
    · cases s <;> simp [select, SelectionSpec, Selection.cost, variant, zero, Owner.Original] <;> omega

theorem decodeWithBudget_iff (b : Budget) (c : Cursor) (p : Projection) :
    decodeWithBudget b c = .ok p ↔ Source c p ∧ b.Allows p := by
  rcases p with ⟨v,s⟩
  simp only [decodeWithBudget, bind_ok, Prod.exists, map_ok, Envelope.decodeExactWithBudget_iff,
    select_iff, pure_ok, Projection.mk.injEq, Budget.Allows]
  constructor
  · rintro ⟨_,n,⟨h,outer,last⟩,_,⟨hs,items⟩,rfl,rfl⟩
    exact ⟨⟨⟨n,h,last⟩,hs⟩,outer,items⟩
  · rintro ⟨⟨⟨n,h,last⟩,hs⟩,outer,items⟩
    exact ⟨v,n,⟨h,outer,last⟩,s,⟨hs,items⟩,rfl,rfl⟩

theorem decodeWithBudget_mono {b bigger : Budget} {c : Cursor} {p : Projection}
    (h : decodeWithBudget b c = .ok p) (more : bigger.Extends b) :
    decodeWithBudget bigger c = .ok p := by
  obtain ⟨s,outer,items⟩ := (decodeWithBudget_iff ..).mp h
  exact (decodeWithBudget_iff ..).mpr ⟨s, outer.mono more.1, Nat.le_trans items more.2⟩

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

theorem untouchedEntries_iff {α} (xs : List (Envelope.Located α))
    (i : Nat) (x : Envelope.Located α) :
    (i,x) ∈ untouchedEntries xs ↔ xs[i]? = some x := by
  simp only [untouchedEntries, List.mem_map, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨y,j,mem,rfl,rfl⟩
    simpa using List.mem_zipIdx_iff_getElem?.mp mem
  · intro idx
    exact ⟨x,i,by simpa [List.mem_zipIdx_iff_getElem?] using idx,rfl,rfl⟩

private theorem key_of_member {α} {xs : List (Envelope.Located α)} {x : Envelope.Located α}
    (mem : x ∈ xs) : x.item.key ∈ Envelope.keys xs := List.mem_map.mpr ⟨x,mem,rfl⟩

private theorem selected_key {v : Envelope.View} {c n : Cursor} {k : Envelope.Key}
    (s : Envelope.ViewWireSpec c v n) (known : (v.join 0).variant = some 0)
    (mem : k ∈ Envelope.keys v.deltas ++ Envelope.keys v.effects ++ Envelope.keys v.auths)
    (id : k.typeId = 0) : k = ⟨0,0⟩ := by
  have variant := s.join_variant mem
  rw [id, known] at variant
  cases k
  simp_all only [Option.some.injEq, eq_self]

/-- The selected effect is the indexed original occurrence, including its
canonical key and length-prefix location. Its bounded cursor shares the source. -/
theorem Owner.Original.effect_record {v o c n} (s : Owner.Original v o)
    (wire : Envelope.ViewWireSpec c v n) :
    v.effects[o.effect.1]? = some o.effect.2 ∧ o.effect.2.item.key = ⟨0,0⟩ ∧
    o.effectCursor.Valid ∧ o.effectCursor.bytes = c.bytes ∧
    c.position ≤ o.effectCursor.position ∧ o.effectCursor.limit ≤ n.position ∧
    o.effectCursor.position = o.effect.2.item.body.start ∧
    o.effectCursor.limit = o.effect.2.item.body.stop := by
  have he : Envelope.lookup v.effects 0 = some (o.effect.1,o.effect.2) := s.2.2.1
  obtain ⟨me,te⟩ := Envelope.lookup_mem he
  have ke := selected_key wire s.1 (List.mem_append.mpr (.inl (List.mem_append.mpr
    (.inr (key_of_member me))))) te
  obtain ⟨ve,el,eu,eb,ep,eq⟩ := wire.payload_scope (.inl me)
  simp only [Owner.effectCursor, s.2.1]
  exact ⟨Envelope.lookup_index he, ke, ve, eb, el, eu, ep, eq⟩

/-- The selected effect's type, variant and canonical payload length are
consecutive fields in the original envelope, not synthesized wrappers. -/
theorem Owner.Original.effect_prefix {v o c n} (s : Owner.Original v o)
    (wire : Envelope.ViewWireSpec c v n) :
    ∃ first last, Envelope.BundleSpec first o.effect.2 last ∧
      first.bytes = c.bytes ∧ first.limit = c.limit := by
  have he : Envelope.lookup v.effects 0 = some (o.effect.1,o.effect.2) := s.2.2.1
  obtain ⟨h, d, e, header, ds, _, es, _, _⟩ := wire.2.2.1
  obtain ⟨first,last,source,bytes,limit,_,_⟩ :=
    es.at_index Envelope.bundleMinimum (Envelope.lookup_index he)
  have da := ds.advances Envelope.deltaMinimum
  exact ⟨first,last,source, bytes.trans (da.2.1.trans header.consumes.bytes_eq),
    limit.trans (da.2.2.1.trans header.consumes.limit_eq)⟩

theorem Owner.Original.auth_prefix {v o c n i a} (s : Owner.Original v o)
    (wire : Envelope.ViewWireSpec c v n) (auth : o.auth = some (i,a)) :
    ∃ first last, Envelope.BundleSpec first a last ∧
      first.bytes = c.bytes ∧ first.limit = c.limit := by
  have ha : Envelope.lookup v.auths 0 = some (i,a) := s.2.2.2.1.trans auth
  obtain ⟨first,last,source,bytes,limit,_,_⟩ := wire.auth_lookup_source ha
  exact ⟨first,last,source,bytes,limit⟩

theorem Owner.Original.auth_record {v o c n i a} (s : Owner.Original v o)
    (wire : Envelope.ViewWireSpec c v n) (auth : o.auth = some (i,a)) :
    v.auths[i]? = some a ∧ a.item.key = ⟨0,0⟩ ∧
    (Envelope.payloadCursor v a).Valid ∧ (Envelope.payloadCursor v a).bytes = c.bytes ∧
    c.position ≤ (Envelope.payloadCursor v a).position ∧
    (Envelope.payloadCursor v a).limit ≤ n.position ∧
    (Envelope.payloadCursor v a).position = a.item.body.start ∧
    (Envelope.payloadCursor v a).limit = a.item.body.stop := by
  have ha : Envelope.lookup v.auths 0 = some (i,a) := s.2.2.2.1.trans auth
  obtain ⟨ma,ta⟩ := Envelope.lookup_mem ha
  have ka := selected_key wire s.1 (List.mem_append.mpr (.inr (key_of_member ma))) ta
  obtain ⟨valid,lo,hi,bytes,start,stop⟩ := wire.payload_scope (.inr ma)
  exact ⟨Envelope.lookup_index ha, ka, valid, bytes, lo, hi, start, stop⟩

theorem Owner.Original.balance_source {v o c n} (s : Owner.Original v o)
    (wire : Envelope.ViewWireSpec c v n) :
    (o.delta = none ∧ (∀ d ∈ v.deltas, d.item.key.typeId ≠ 0) ∧ o.balance = 0) ∨
    ∃ i d, o.delta = some (i,d) ∧ v.deltas[i]? = some d ∧ d.item.key = ⟨0,0⟩ ∧
      o.balance = d.item.body ∧ o.balance = signedI64Value c.bytes d.valueSpan.start ∧ o.balance ≠ 0 := by
  have eq : Envelope.lookup v.deltas 0 = o.delta := s.2.2.2.2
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

theorem SelectionSpec.disjoint {v : Envelope.View} {x : Owned}
    (a : SelectionSpec v .absent) (b : SelectionSpec v (.projected x)) : False := by
  have h : (v.join 0).variant = none := a
  have hb : (v.join 0).variant = some 0 := b.1.1
  rw [h] at hb
  contradiction

theorem SelectionSpec.opaque_ne_known {v : Envelope.View} {x : Owned} {k : Nat}
    (a : SelectionSpec v (.opaque k)) (b : SelectionSpec v (.projected x)) : False := by
  have eq := a.1.symm.trans b.1.1
  exact a.2 (Option.some.inj eq)

theorem SelectionSpec.absent_ne_opaque {v : Envelope.View} {k : Nat}
    (a : SelectionSpec v .absent) (b : SelectionSpec v (.opaque k)) : False := by
  have h : (v.join 0).variant = none := a
  have hb : (v.join 0).variant = some k := b.1
  rw [h] at hb
  contradiction

/-- A known key in any map, including a delta-only entry, forces a projected
body in a successful source judgment. -/
theorem SelectionSpec.exhaustive {c n : Cursor} {v : Envelope.View} {s : Selection}
    (spec : SelectionSpec v s) (wire : Envelope.ViewWireSpec c v n)
    (mem : (⟨0,0⟩ : Envelope.Key) ∈
      Envelope.keys v.deltas ++ Envelope.keys v.effects ++ Envelope.keys v.auths) :
    ∃ x, s = .projected x ∧ x.owner.Original v ∧
      BodySpec x.owner.effectCursor x.owner.authCursor x.body := by
  have known := wire.join_variant mem
  cases s with
  | absent =>
    have h : (v.join 0).variant = none := spec
    rw [h] at known
    contradiction
  | «opaque» k =>
    have h : (v.join 0).variant = some k ∧ k ≠ 0 := spec
    rw [known] at h
    simp at h
    exact (h.2 h.1.symm).elim
  | projected x => exact ⟨x,rfl,spec⟩

end Zcash.Transaction.V7.Transparent
