module

public import Zcash.Transaction.V7.Envelope.Layout
public import Zcash.Transaction.V7.Envelope.Basics
public import Zcash.Transaction.V7.Envelope.MapProofs

@[expose] public section

namespace Zcash.Transaction.V7.Envelope
open Zcash.Encoding.Fields

private theorem lookupFrom_mem {α} {xs : List (Located α)} {t i j : Nat} {x : Located α}
    (h : lookupFrom xs t i = some (j, x)) : x ∈ xs ∧ x.item.key.typeId = t := by
  induction xs generalizing i with
  | nil => simp [lookupFrom] at h
  | cons y ys ih =>
    simp only [lookupFrom] at h
    split at h
    next eq => cases h; exact ⟨by simp, eq⟩
    next _ =>
      obtain ⟨mem, eq⟩ := ih h
      exact ⟨by simp [mem], eq⟩

theorem lookup_mem {α} {xs : List (Located α)} {t i : Nat} {x : Located α}
    (h : lookup xs t = some (i, x)) : x ∈ xs ∧ x.item.key.typeId = t :=
  lookupFrom_mem h

private theorem lookupFrom_exists {α} {xs : List (Located α)} {t i : Nat}
    (h : ∃ x ∈ xs, x.item.key.typeId = t) :
    ∃ j x, lookupFrom xs t i = some (j, x) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    by_cases eq : y.item.key.typeId = t
    · exact ⟨i, y, by simp [lookupFrom, eq]⟩
    · have h' : ∃ x ∈ ys, x.item.key.typeId = t := by
        obtain ⟨x, mem, key⟩ := h
        simp only [List.mem_cons] at mem
        rcases mem with rfl | mem
        · exact False.elim (eq key)
        · exact ⟨x, mem, key⟩
      obtain ⟨j, x, found⟩ := ih h'
      exact ⟨j, x, by simpa [lookupFrom, eq] using found⟩

private theorem lookupFrom_index {α} {xs : List (Located α)} {t i j : Nat}
    {x : Located α} (h : lookupFrom xs t i = some (j, x)) :
    ∃ k, j = i + k ∧ xs[k]? = some x := by
  induction xs generalizing i with
  | nil => simp [lookupFrom] at h
  | cons y ys ih =>
    simp only [lookupFrom] at h
    split at h
    next eq =>
      cases h
      exact ⟨0, by simp, by simp⟩
    next _ =>
      obtain ⟨k, hk, indexed⟩ := ih h
      exact ⟨k + 1, by omega, by simpa using indexed⟩

/-- Lookup retains the actual source ordinal, not merely an equal entry. -/
theorem lookup_index {α} {xs : List (Located α)} {t i : Nat} {x : Located α}
    (h : lookup xs t = some (i, x)) : xs[i]? = some x := by
  obtain ⟨k, eq, indexed⟩ := lookupFrom_index h
  simp only [Nat.zero_add] at eq
  rw [eq]
  exact indexed

/-- Strict type order makes the physical entry for a type unique. -/
theorem ordered_located_unique {α} {xs : List (Located α)} (h : Ordered (keys xs))
    {x y : Located α} (hx : x ∈ xs) (hy : y ∈ xs)
    (eq : x.item.key.typeId = y.item.key.typeId) : x = y := by
  induction xs with
  | nil => simp at hx
  | cons k ks ih =>
    have hp : (∀ a ∈ ks, k.item.key.typeId < a.item.key.typeId) ∧ Ordered (keys ks) := by
      have p := List.pairwise_cons.mp h
      refine ⟨?_, p.2⟩
      intro a mem
      exact p.1 a.item.key (List.mem_map.mpr ⟨a, mem, rfl⟩)
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · rfl
      · have lt := hp.1 y hy; omega
    · rcases hy with rfl | hy
      · have lt := hp.1 x hx; omega
      · exact ih hp.2 hx hy

/-- Every member of an ordered map can be recovered by its type. -/
theorem lookup_complete {α} {xs : List (Located α)} (h : Ordered (keys xs))
    {x : Located α} (mem : x ∈ xs) :
    ∃ i, lookup xs x.item.key.typeId = some (i, x) := by
  obtain ⟨i, y, found⟩ :=
    lookupFrom_exists (i := 0) ⟨x, mem, rfl⟩
  have ym := lookupFrom_mem found
  have eq := ordered_located_unique h ym.1 mem ym.2
  subst y
  exact ⟨i, found⟩

theorem ViewWireSpec.auth_effect {c n : Cursor} {v : View} (s : ViewWireSpec c v n)
    {t i : Nat} {a : Located Span} (found : lookup v.auths t = some (i,a)) :
    ∃ j e, lookup v.effects t = some (j,e) ∧ e.item.key = a.item.key := by
  obtain ⟨amem, atype⟩ := lookup_mem found
  have keymem : a.item.key ∈ keys v.auths := List.mem_map.mpr ⟨a, amem, rfl⟩
  have emem := s.2.2.2.2.covered _ keymem
  obtain ⟨e, emem, ekey⟩ : ∃ e ∈ v.effects, e.item.key = a.item.key := by
    simpa [keys] using emem
  obtain ⟨j, efound⟩ := lookup_complete s.2.2.2.2.effects emem
  rw [ekey, atype] at efound
  exact ⟨j, e, efound, ekey⟩

/-- Coverage and effect ordering extend the cross-map variant rule to auth. -/
theorem Canonical.delta_auth_agree {ds es auth : List Key} (h : Canonical ds es auth) :
    Agree ds auth := by
  intro d dm a am eq
  exact h.variants d dm a (h.covered a am) eq

theorem Canonical.effect_auth_agree {ds es auth : List Key} (h : Canonical ds es auth) :
    Agree es auth := by
  intro e em a am eq
  have same := h.effects.key_unique em (h.covered a am) eq
  rw [same]

/-- An auth lookup selects its actual ordered source record and ordinal. -/
theorem ViewWireSpec.auth_lookup_source {c n : Cursor} {v : View}
    (s : ViewWireSpec c v n) {t i : Nat} {a : Located Span}
    (found : lookup v.auths t = some (i, a)) :
    ∃ first last, BundleSpec first a last ∧
      first.bytes = c.bytes ∧ first.limit = c.limit ∧
      first.position ≤ a.item.body.start ∧ a.item.body.stop ≤ n.position := by
  obtain ⟨h, d, e, header, ds, _, es, _, auth⟩ := s.2.2.1
  obtain ⟨first, last, source, bytes, limit, _, upper⟩ :=
    auth.at_index bundleMinimum (lookup_index found)
  have headerBytes := header.consumes.bytes_eq
  have headerLimit := header.consumes.limit_eq
  have da := ds.advances deltaMinimum
  have ea := es.advances bundleMinimum
  have source' := source
  obtain ⟨_, a', b, typ, var, _, middle, len, payload⟩ := source'
  have p := typ.consumes.advances.position_le
  have q := var.consumes.advances.position_le
  have r := len.consumes.advances.position_le
  refine ⟨first, last, source, ?_, ?_, ?_, ?_⟩
  · exact bytes.trans (ea.2.1.trans (da.2.1.trans headerBytes))
  · exact limit.trans (ea.2.2.1.trans (da.2.2.1.trans headerLimit))
  · rw [payload.2.1]; omega
  · rw [payload.2.2]; exact upper

/-- The retained words are read from the four spans in `headerSpans`. -/
theorem ViewWireSpec.header_readback {c n : Cursor} {v : View} (s : ViewWireSpec c v n) :
    v.header.word = littleEndianValue c.bytes c.position 4 ∧
    v.header.group = littleEndianValue c.bytes (c.position + 4) 4 ∧
    v.header.branch = littleEndianValue c.bytes (c.position + 8) 4 ∧
    v.header.expiry = littleEndianValue c.bytes (c.position + 12) 4 := by
  obtain ⟨h, _, _, ⟨a, b, d, w, g, _, br, ex⟩, _⟩ := s.2.2.1
  have ap := w.1.position_eq
  have bp := g.1.position_eq
  have dp := br.1.position_eq
  have ab := w.1.bytes_eq
  have bb := g.1.bytes_eq
  have db := br.1.bytes_eq
  refine ⟨w.2, ?_, ?_, ?_⟩
  · rw [g.2, ab, ap]
  · rw [br.2, bb, ab, bp, ap]
  · rw [ex.2, db, bb, ab, dp, bp, ap]

/-- The four fixed-width header fields are consecutive source words. -/
theorem ViewWireSpec.header_source {c n : Cursor} {v : View} (s : ViewWireSpec c v n) :
    ∃ a b d h, LESpec 4 c v.header.word a ∧ LESpec 4 a v.header.group b ∧
      LESpec 4 b v.header.branch d ∧ LESpec 4 d v.header.expiry h ∧
      a.position = c.position + 4 ∧ b.position = c.position + 8 ∧
      d.position = c.position + 12 ∧ h.position = c.position + 16 := by
  obtain ⟨h, _, _, ⟨a, b, d, w, g, _, br, ex⟩, _⟩ := s.2.2.1
  refine ⟨a, b, d, h, w, g, br, ex, w.1.position_eq, ?_, ?_, ?_⟩ <;>
    have p := w.1.position_eq <;> have q := g.1.position_eq <;>
    have r := br.1.position_eq <;> have z := ex.1.position_eq <;> omega

/-- Every selected delta reads its signed value directly from its value span. -/
theorem ViewWireSpec.delta_source {c n : Cursor} {v : View} (s : ViewWireSpec c v n)
    {l : Located Int} (mem : l ∈ v.deltas) :
    l.item.body = signedI64Value c.bytes l.valueSpan.start ∧ l.item.body ≠ 0 := by
  obtain ⟨h, d, e, header, ds, _, _, _, _⟩ := s.2.2.1
  obtain ⟨first, last, ⟨start, a, b, typ, var, body⟩, bytes, _, _, _⟩ :=
    ds.member_range deltaMinimum mem
  have headerBytes := header.consumes.bytes_eq
  have ab := typ.consumes.bytes_eq
  have bb := var.consumes.bytes_eq
  have ap := typ.consumes.position_eq
  have bp := var.consumes.position_eq
  constructor
  · rw [body.2, bb, ab, bytes, headerBytes]
    congr 1
    simp only [Located.valueSpan, Located.variantSpan, Located.typeSpan]
    omega
  · exact s.2.2.2.1 l mem

theorem ViewWireSpec.delta_lookup_source {c n : Cursor} {v : View}
    (s : ViewWireSpec c v n) {t i : Nat} {l : Located Int}
    (found : lookup v.deltas t = some (i, l)) :
    l.item.body = signedI64Value c.bytes l.valueSpan.start ∧ l.item.body ≠ 0 :=
  s.delta_source (lookup_mem found).1

theorem View.join_delta_absent (v : View) (t : Nat)
    (h : lookup v.deltas t = none) : (v.join t).deltaValue = 0 := by
  simp [View.join, Join.deltaValue, h]

/-- On a decoded envelope zero means physical absence, not a serialized record. -/
theorem ViewWireSpec.join_zero_iff {c n : Cursor} {v : View} (s : ViewWireSpec c v n)
    (t : Nat) : (v.join t).deltaValue = 0 ↔ (v.join t).delta = none := by
  cases h : lookup v.deltas t with
  | none => simp [View.join, Join.deltaValue, h]
  | some p =>
    obtain ⟨i, l⟩ := p
    simp [View.join, Join.deltaValue, h, (s.delta_lookup_source h).2]

private theorem lookup_key {α} {xs : List (Located α)} {t i : Nat} {x : Located α}
    (h : lookup xs t = some (i, x)) : x.item.key ∈ keys xs :=
  List.mem_map.mpr ⟨x, (lookup_mem h).1, rfl⟩

private theorem no_key {α} {xs : List (Located α)} {k : Key}
    (h : lookup xs k.typeId = none) (mem : k ∈ keys xs) : False := by
  obtain ⟨x, xm, rfl⟩ := List.mem_map.mp mem
  obtain ⟨i, y, found⟩ := lookupFrom_exists (i := 0) ⟨x, xm, rfl⟩
  cases h.symm.trans found

/-- Every physical occurrence, regardless of role, yields its actual variant in the join. -/
theorem ViewWireSpec.join_variant {c n : Cursor} {v : View} (s : ViewWireSpec c v n)
    {k : Key} (mem : k ∈ keys v.deltas ++ keys v.effects ++ keys v.auths) :
    (v.join k.typeId).variant = some k.variant := by
  have canon := s.2.2.2.2
  cases hd : lookup v.deltas k.typeId with
  | some p =>
    obtain ⟨i, d⟩ := p
    have eq := canon.union_variants
      (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (lookup_key hd))))) mem (lookup_mem hd).2
    simp [View.join, hd, eq]
  | none =>
    cases he : lookup v.effects k.typeId with
    | some p =>
      obtain ⟨i, e⟩ := p
      have eq := canon.union_variants
        (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (lookup_key he))))) mem (lookup_mem he).2
      simp [View.join, hd, he, eq]
    | none =>
      simp only [List.mem_append] at mem
      rcases mem with (d | e) | a
      · exact (no_key hd d).elim
      · exact (no_key he e).elim
      · exact (no_key he (canon.covered k a)).elim

/-- The source fields of a delta record meet without gaps. -/
theorem DeltaSpec.layout {c n : Cursor} {l : Located Int} (s : DeltaSpec c l n) :
    ∃ a b, CompactSize64Spec c l.item.key.typeId a ∧
      CompactSize64Spec a l.item.key.variant b ∧ I64Spec b l.item.body n ∧
      l.typeSpan.start = c.position ∧ l.typeSpan.stop = a.position ∧
      l.variantSpan.start = a.position ∧ l.variantSpan.stop = b.position ∧
      l.valueSpan.start = b.position ∧ l.valueSpan.stop = n.position := by
  obtain ⟨start, a, b, typ, var, body⟩ := s
  have ap := typ.consumes.position_eq
  have bp := var.consumes.position_eq
  have np := body.1.position_eq
  refine ⟨a, b, typ, var, body, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Located.typeSpan, Located.variantSpan, Located.valueSpan] <;> omega

/-- Bundle metadata and its opaque payload form one contiguous record. -/
theorem BundleSpec.layout {c n : Cursor} {l : Located Span} (s : BundleSpec c l n) :
    ∃ a b count after, CompactSize64Spec c l.item.key.typeId a ∧
      CompactSize64Spec a l.item.key.variant b ∧ CompactSize64Spec b count after ∧
      BytesSpec count after l.item.body n ∧
      l.typeSpan.start = c.position ∧ l.typeSpan.stop = a.position ∧
      l.variantSpan.start = a.position ∧ l.variantSpan.stop = b.position ∧
      l.lengthSpan.start = b.position ∧ l.lengthSpan.stop = l.item.body.start ∧
      l.item.body.stop = n.position := by
  obtain ⟨start, a, b, typ, var, count, after, len, body⟩ := s
  have ap := typ.consumes.position_eq
  have bp := var.consumes.position_eq
  refine ⟨a, b, count, after, typ, var, len, body, ?_, ?_, ?_, ?_, ?_, rfl, body.2.2⟩ <;>
    simp only [Located.typeSpan, Located.variantSpan, Located.lengthSpan] <;> omega

/-- The count prefix has exactly the canonical width of the retained list. -/
theorem counted_count_source {α} {element : Cursor → α → Cursor → Prop}
    {c n : Cursor} {xs : List α} (s : CountedSpec element c xs n) :
    ∃ after, CompactSize64Spec c xs.length after ∧
      after.position = c.position + compactSizeWidth xs.length ∧
      Steps element xs.length after xs n := by
  obtain ⟨count, after, source, length, steps⟩ := s
  subst count
  exact ⟨after, source, source.consumes.position_eq, steps⟩

/-- A bundle occurrence is physically scoped by its enclosing counted map. -/
theorem bundle_scope {c n : Cursor} {xs : List (Located Span)} {l : Located Span}
    (s : CountedSpec BundleSpec c xs n) (mem : l ∈ xs) :
    ∃ first last, BundleSpec first l last ∧ first.bytes = c.bytes ∧
      first.limit = c.limit ∧ c.position ≤ l.item.body.start ∧
      l.item.body.start ≤ l.item.body.stop ∧ l.item.body.stop ≤ n.position ∧
      l.item.body.stop ≤ c.limit := by
  obtain ⟨first, last, source, bytes, limit, lower, upper⟩ :=
    s.member_range bundleMinimum mem
  have source' := source
  obtain ⟨_, a, b, typ, var, _, middle, len, payload⟩ := source'
  have p := typ.consumes.advances.position_le
  have q := var.consumes.advances.position_le
  have r := len.consumes.advances.position_le
  have t := payload.1.advances.position_le
  have bound := payload.1.2.2
  have bl := len.consumes.limit_eq
  have bv := var.consumes.limit_eq
  have bt := typ.consumes.limit_eq
  refine ⟨first, last, source, bytes, limit, ?_, ?_, ?_, ?_⟩ <;>
    simp only [payload.2.1, payload.2.2] <;> omega

/-- The mandatory counts and their full ordered traversals originate at the
three physical map boundaries. -/
theorem ViewWireSpec.count_sources {c n : Cursor} {v : View} (s : ViewWireSpec c v n) :
    ∃ h d e, h.position = (v.mapSpan .delta).start ∧
      d.position = (v.mapSpan .effect).start ∧
      e.position = (v.mapSpan .auth).start ∧
      CountedSpec DeltaSpec h v.deltas d ∧
      CountedSpec BundleSpec d v.effects e ∧ CountedSpec BundleSpec e v.auths n := by
  obtain ⟨h, d, e, header, ds, de, es, ee, auth⟩ := s.2.2.1
  refine ⟨h, d, e, ?_, ?_, ?_, ds, es, auth⟩
  · simpa [View.mapSpan, s.1] using header.consumes.position_eq
  · simpa [View.mapSpan] using de.symm
  · simpa [View.mapSpan] using ee.symm

/-- Consecutive half-open spans covering exactly the stated interval. -/
inductive SpanChain : Nat → List Span → Nat → Prop where
  | nil (p) : SpanChain p [] p
  | cons {p q r} {spans} : p ≤ q → SpanChain q spans r →
      SpanChain p (⟨p, q⟩ :: spans) r

def deltaSpan (l : Located Int) : Span := ⟨l.start, l.valueSpan.stop⟩
def bundleSpan (l : Located Span) : Span := ⟨l.start, l.item.body.stop⟩

/-- Every list element occupies the next source interval; no equal-looking
records are coalesced, and an empty payload still has its own record. -/
theorem steps_span_chain {α} {element : Cursor → α → Cursor → Prop}
    {width count : Nat} {c n : Cursor} {xs : List α} (span : α → Span)
    (minimum : ElementMinimum width element)
    (extent : ∀ {a b x}, element a x b → (span x).start = a.position ∧
      (span x).stop = b.position)
    (steps : Steps element count c xs n) :
    SpanChain c.position (xs.map span) n.position := by
  induction steps with
  | nil => exact .nil _
  | @cons _ first middle last x rest one tail ih =>
    have bounds := extent one
    have ordered := (minimum one).position_le
    have eq : span x = ⟨first.position, middle.position⟩ := by
      cases h : span x with
      | mk start stop =>
        simp only [h] at bounds
        simp [bounds.1, bounds.2]
    simp only [List.map_cons, eq]
    exact .cons ordered ih

theorem delta_steps_partition {count : Nat} {c n : Cursor} {xs : List (Located Int)}
    (steps : Steps DeltaSpec count c xs n) :
    SpanChain c.position (xs.map deltaSpan) n.position := by
  apply steps_span_chain deltaSpan deltaMinimum _ steps
  intro a b x source
  obtain ⟨_, _, _, _, _, start, _, _, _, _, stop⟩ := source.layout
  exact ⟨start, stop⟩

theorem bundle_steps_partition {count : Nat} {c n : Cursor} {xs : List (Located Span)}
    (steps : Steps BundleSpec count c xs n) :
    SpanChain c.position (xs.map bundleSpan) n.position := by
  apply steps_span_chain bundleSpan bundleMinimum _ steps
  intro a b x source
  obtain ⟨_, _, _, _, _, _, _, _, start, _, _, _, _, _, stop⟩ := source.layout
  exact ⟨start, stop⟩

/-- The four header spans partition the entire fixed-width header. -/
theorem View.header_partition (v : View) :
    SpanChain v.cursor.position v.headerSpans (v.cursor.position + 16) := by
  simp only [View.headerSpans]
  apply SpanChain.cons (by omega)
  apply SpanChain.cons (by omega)
  apply SpanChain.cons (by omega)
  apply SpanChain.cons (by omega)
  exact .nil _

/-- The count prefix and all records partition each complete map interval. -/
theorem ViewWireSpec.map_record_partitions {c n : Cursor} {v : View}
    (s : ViewWireSpec c v n) :
    SpanChain (v.mapSpan .delta).start
      (v.countSpan .delta :: v.deltas.map deltaSpan) (v.mapSpan .delta).stop ∧
    SpanChain (v.mapSpan .effect).start
      (v.countSpan .effect :: v.effects.map bundleSpan) (v.mapSpan .effect).stop ∧
    SpanChain (v.mapSpan .auth).start
      (v.countSpan .auth :: v.auths.map bundleSpan) (v.mapSpan .auth).stop := by
  obtain ⟨h, d, e, header, ds, de, es, ee, auth⟩ := s.2.2.1
  obtain ⟨da, _, dp, dsteps⟩ := counted_count_source ds
  obtain ⟨ea, _, ep, esteps⟩ := counted_count_source es
  obtain ⟨aa, _, ap, asteps⟩ := counted_count_source auth
  have hp := header.consumes.position_eq
  have first := delta_steps_partition dsteps
  have second := bundle_steps_partition esteps
  have third := bundle_steps_partition asteps
  have dchain := SpanChain.cons (Nat.le_add_right h.position (compactSizeWidth v.deltas.length))
    (by simpa [dp] using first)
  have echain := SpanChain.cons (Nat.le_add_right d.position (compactSizeWidth v.effects.length))
    (by simpa [ep] using second)
  have achain := SpanChain.cons (Nat.le_add_right e.position (compactSizeWidth v.auths.length))
    (by simpa [ap] using third)
  refine ⟨?_, ?_, ?_⟩
  · simpa [View.mapSpan, View.countSpan, s.1, ← hp, de] using dchain
  · simpa [View.mapSpan, View.countSpan, de, ee] using echain
  · simpa [View.mapSpan, View.countSpan, ee, s.2.1] using achain

/-- All map extents are ordered and contained in the original bounded view. -/
theorem ViewWireSpec.map_bounds {c n : Cursor} {v : View} (s : ViewWireSpec c v n) :
    c.position + 16 ≤ v.deltaEnd ∧ v.deltaEnd ≤ v.effectEnd ∧
      v.effectEnd ≤ v.stop ∧ v.stop ≤ c.limit ∧ c.limit ≤ c.bytes.size := by
  obtain ⟨h, d, e, header, ds, de, es, ee, auth⟩ := s.2.2.1
  have hp := header.consumes.position_eq
  have da := (ds.advances deltaMinimum).position_le
  have ea := (es.advances bundleMinimum).position_le
  have aa := (auth.advances bundleMinimum).position_le
  have bound := s.advances.2.2.2.2
  have valid := s.advances.1.2
  have stop := s.2.1
  omega

/-- The three map intervals meet exactly and cover the post-header region. -/
theorem View.map_partition (v : View) :
    (v.mapSpan .delta).start = v.cursor.position + 16 ∧
    (v.mapSpan .delta).stop = (v.mapSpan .effect).start ∧
    (v.mapSpan .effect).stop = (v.mapSpan .auth).start ∧
    (v.mapSpan .auth).stop = v.span.stop := by
  simp [View.mapSpan, View.span]

end Zcash.Transaction.V7.Envelope
