module

public import Zcash.Transaction.V7.Transparent.SiteProofs
public import Zcash.Encoding.Fields.CompositionProofs
public import Zcash.Transaction.V7.Transparent.ReaderProofs

@[expose] public section

namespace Zcash.Transaction.V7.Transparent
open Zcash.Encoding.Fields

private theorem steps_length {α : Type} {R : Cursor → α → Cursor → Prop}
    {n : Nat} {c d : Cursor} {xs : List α} (h : Steps R n c xs d) : xs.length = n := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The two authorization lists have the effect-derived lengths independently. -/
theorem authSpec_lengths {l p : Nat} {c d : Cursor} {a : Auth Span}
    (h : AuthSpec l p c a d) : a.legacy.length = l ∧ a.pq.length = p := by
  obtain ⟨_, hl, hp⟩ := h
  exact ⟨steps_length hl, steps_length hp⟩

/-- Auth presence and both list lengths follow from the independent body grammar. -/
theorem body_auth_lengths {e : Cursor} {a : Option Cursor} {v : View}
    (h : BodySpec e a v) :
    match v.auth with
    | none => v.effects.inputs.length = 0 ∧ v.effects.pqInputs.length = 0
    | some auth => auth.legacy.length = v.effects.inputs.length ∧
        auth.pq.length = v.effects.pqInputs.length := by
  have hp := h.2.2
  unfold PairSpec at hp
  split at hp
  next hz =>
    obtain ⟨_, hv⟩ := hp
    rw [hv]
    simp_all
  next hz =>
    obtain ⟨c, auth, _, hv, hs⟩ := hp
    rw [hv]
    exact authSpec_lengths hs

private theorem steps_member {α : Type} {R : Cursor → α → Cursor → Prop}
    {n : Nat} {c d : Cursor} {xs : List α} {v : α}
    (h : Steps R n c xs d) (hv : v ∈ xs) : ∃ a b, R a v b := by
  induction h with
  | nil => simp at hv
  | cons first rest ih =>
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨_, _, first⟩
    · exact ih hv

private theorem counted_member {α : Type} {R : Cursor → α → Cursor → Prop}
    {c d : Cursor} {xs : List α} {v : α}
    (h : CountedSpec R c xs d) (hv : v ∈ xs) : ∃ a b, R a v b := by
  obtain ⟨_, _, _, _, steps⟩ := h
  exact steps_member steps hv

private theorem steps_origin {α : Type} {R : Cursor → α → Cursor → Prop} {width : Nat}
    (minimum : ElementMinimum width R) {n : Nat} {c d : Cursor} {xs : List α}
    (h : Steps R n c xs d) : d.bytes = c.bytes ∧ d.limit = c.limit := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons first _ ih =>
    exact ⟨ih.1.trans (minimum first).2.1, ih.2.trans (minimum first).2.2.1⟩

private theorem steps_member_origin {α : Type} {R : Cursor → α → Cursor → Prop} {width : Nat}
    (minimum : ElementMinimum width R) {n : Nat} {c d : Cursor} {xs : List α} {v : α}
    (h : Steps R n c xs d) (hv : v ∈ xs) :
    ∃ a b, R a v b ∧ a.bytes = c.bytes ∧ a.limit = c.limit := by
  induction h with
  | nil => simp at hv
  | cons first _ ih =>
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨_, _, first, rfl, rfl⟩
    · obtain ⟨a, b, hr, hb, hl⟩ := ih hv
      exact ⟨a, b, hr, hb.trans (minimum first).2.1, hl.trans (minimum first).2.2.1⟩

private theorem counted_origin {α : Type} {R : Cursor → α → Cursor → Prop} {width : Nat}
    (minimum : ElementMinimum width R) {c d : Cursor} {xs : List α}
    (h : CountedSpec R c xs d) : d.bytes = c.bytes ∧ d.limit = c.limit := by
  obtain ⟨_, _, count, _, steps⟩ := h
  have origin := steps_origin minimum steps
  exact ⟨origin.1.trans count.consumes.bytes_eq, origin.2.trans count.consumes.limit_eq⟩

private theorem counted_member_origin {α : Type} {R : Cursor → α → Cursor → Prop} {width : Nat}
    (minimum : ElementMinimum width R) {c d : Cursor} {xs : List α} {v : α}
    (h : CountedSpec R c xs d) (hv : v ∈ xs) :
    ∃ a b, R a v b ∧ a.bytes = c.bytes ∧ a.limit = c.limit := by
  obtain ⟨_, _, count, _, steps⟩ := h
  obtain ⟨a, b, hr, hb, hl⟩ := steps_member_origin minimum steps hv
  exact ⟨a, b, hr, hb.trans count.consumes.bytes_eq, hl.trans count.consumes.limit_eq⟩

/-- One site is exactly the same local index in the relevant input and auth lists. -/
def SiteAt (x : Owned) (kind : Kind) (s : Site) : Prop :=
  ∃ i input record,
    (match kind with | .legacy => x.body.effects.inputs | .pq => x.body.effects.pqInputs)[i]? = some input ∧
    (match x.body.auth with
      | none => []
      | some a => match kind with | .legacy => a.legacy | .pq => a.pq)[i]? = some record ∧
    s = ⟨x.owner, kind, i, input, record⟩

theorem sites_iff (x : Owned) (kind : Kind) (s : Site) : s ∈ sites x kind ↔ SiteAt x kind s := by
  cases kind <;> cases ha : x.body.auth with
  | none => simp [sites, SiteAt, ha]
  | some a =>
    simp only [sites, SiteAt, ha, List.mem_iff_getElem, List.length_map, List.length_zipIdx,
      List.length_zip, List.getElem_map, List.getElem_zipIdx, List.getElem_zip, Nat.zero_add,
      List.getElem?_eq_some_iff]
    constructor
    · rintro ⟨i, hi, he⟩
      refine ⟨i, _, _, ?_, ?_, he.symm⟩ <;> exact ⟨by omega, rfl⟩
    · rintro ⟨i, input, record, ⟨hi, rfl⟩, ⟨hr, rfl⟩, rfl⟩
      exact ⟨i, by omega, rfl⟩

/-- No inputs are lost to zipping: body grammar supplies precisely one record per input. -/
theorem sites_length (x : Owned)
    (body : BodySpec x.owner.effectCursor x.owner.authCursor x.body) (kind : Kind) :
    (sites x kind).length =
      (match kind with | .legacy => x.body.effects.inputs | .pq => x.body.effects.pqInputs).length := by
  have lengths := body_auth_lengths body
  cases h : x.body.auth with
  | none =>
    simp only [h] at lengths
    cases kind <;> simp [sites, h, lengths.1, lengths.2]
  | some a =>
    simp only [h] at lengths
    cases kind <;> simp [sites, h, List.length_zip, lengths.1, lengths.2]

/-- Each paired site is independently justified by both the input and record grammars. -/
theorem site_record_relations (x : Owned)
    (body : BodySpec x.owner.effectCursor x.owner.authCursor x.body)
    (kind : Kind) (s : Site) (mem : s ∈ sites x kind) :
    (∃ c d, InputSpec c s.input d) ∧ (∃ c d, RecordSpec c s.record d) := by
  obtain ⟨i, input, record, hi, hr, rfl⟩ := (sites_iff x kind s).1 mem
  obtain ⟨a, b, d, f, li, _, pi, _, _⟩ := body.1
  have pair := body.2.2
  unfold PairSpec at pair
  split at pair
  · obtain ⟨_, ha⟩ := pair
    rw [ha] at hr
    cases kind <;> simp at hr
  · obtain ⟨_, auth, _, ha, hs⟩ := pair
    obtain ⟨_, ls, ps⟩ := hs
    rw [ha] at hr
    cases kind with
    | legacy =>
      simp only at hi hr
      have mi : input ∈ x.body.effects.inputs := List.mem_of_getElem? hi
      have mr : record ∈ auth.legacy := List.mem_of_getElem? hr
      exact ⟨counted_member li mi, steps_member ls mr⟩
    | pq =>
      simp only at hi hr
      have mi : input ∈ x.body.effects.pqInputs := List.mem_of_getElem? hi
      have mr : record ∈ auth.pq := List.mem_of_getElem? hr
      exact ⟨counted_member pi mi, steps_member ps mr⟩

/-- Both input kinds retain the original effect payload backing and bound. -/
theorem site_input_origin (x : Owned)
    (body : BodySpec x.owner.effectCursor x.owner.authCursor x.body)
    (kind : Kind) (s : Site) (mem : s ∈ sites x kind) :
    ∃ a b, InputSpec a s.input b ∧ a.bytes = x.owner.effectCursor.bytes ∧
      a.limit = x.owner.effectCursor.limit := by
  obtain ⟨i, input, record, hi, hr, rfl⟩ := (sites_iff x kind s).1 mem
  obtain ⟨_, _, _, _, li, lo, pi, _, _⟩ := body.1
  cases kind with
  | legacy =>
    have mi : input ∈ x.body.effects.inputs := List.mem_of_getElem? hi
    exact counted_member_origin (R := InputSpec) inputMinimum li mi
  | pq =>
    have mi : input ∈ x.body.effects.pqInputs := List.mem_of_getElem? hi
    obtain ⟨a, b, rel, hb, hl⟩ := counted_member_origin (R := InputSpec) inputMinimum pi mi
    have h1 := counted_origin inputMinimum li
    have h2 := counted_origin Zcash.Transaction.Transparent.Wire.outputWireMinimum lo
    exact ⟨a, b, rel, (hb.trans h2.1).trans h1.1, (hl.trans h2.2).trans h1.2⟩

/-- Both authorizing lists read their records from the owner's original buffer,
with the same declared authorization payload bound. -/
theorem site_auth_origin (x : Owned)
    (body : BodySpec x.owner.effectCursor x.owner.authCursor x.body)
    (kind : Kind) (s : Site) (mem : s ∈ sites x kind) :
    ∃ c a b, x.owner.authCursor = some c ∧ RecordSpec a s.record b ∧
      a.bytes = c.bytes ∧ a.limit = c.limit := by
  obtain ⟨i, input, record, hi, hr, rfl⟩ := (sites_iff x kind s).1 mem
  have pair := body.2.2
  unfold PairSpec at pair
  split at pair
  · obtain ⟨_, ha⟩ := pair
    rw [ha] at hr
    cases kind <;> simp at hr
  · obtain ⟨c, auth, hc, ha, hs⟩ := pair
    obtain ⟨middle, ls, ps⟩ := hs
    rw [ha] at hr
    cases kind with
    | legacy =>
      have mr : record ∈ auth.legacy := List.mem_of_getElem? hr
      obtain ⟨a, b, rel, hb, hl⟩ := steps_member_origin recordMinimum ls mr
      exact ⟨c, a, b, hc, rel, hb, hl⟩
    | pq =>
      have mr : record ∈ auth.pq := List.mem_of_getElem? hr
      obtain ⟨a, b, rel, hb, hl⟩ := steps_member_origin recordMinimum ps mr
      have origin := steps_origin recordMinimum ls
      exact ⟨c, a, b, hc, rel, hb.trans origin.1, hl.trans origin.2⟩

theorem site_auth_original_bytes (x : Owned)
    (body : BodySpec x.owner.effectCursor x.owner.authCursor x.body)
    (kind : Kind) (s : Site) (mem : s ∈ sites x kind) :
    ∃ a b, RecordSpec a s.record b ∧ a.bytes = x.owner.envelope.cursor.bytes ∧
      s.variant = s.record.variant a.bytes := by
  obtain ⟨c, a, b, hc, hr, hb, _⟩ := site_auth_origin x body kind s mem
  have original : c.bytes = x.owner.envelope.cursor.bytes := by
    cases h : x.owner.auth with
    | none => simp [Owner.authCursor, h] at hc
    | some occurrence =>
      simp [Owner.authCursor, h] at hc
      subst c
      rfl
  have hs : s.owner = x.owner := by
    obtain ⟨_, _, _, _, _, hs⟩ := (sites_iff x kind s).1 mem
    rw [hs]
  exact ⟨a, b, hr, hb.trans original, by simp [Site.variant, hs, hb, original]⟩

/-- The record and script intervals are exactly the original grammar intervals. -/
theorem record_span_exact {c n : Cursor} {r : AuthView} (h : RecordSpec c r n) :
    r.span.start = c.position ∧ r.span.stop = n.position ∧
    r.info.stop ≤ r.scriptSig.start ∧ r.scriptSig.start ≤ r.scriptSig.stop := by
  obtain ⟨⟨a, ⟨k, b, count, info⟩, ⟨j, d, count2, script⟩⟩, _⟩ := h
  have lengthInfo := bytesSpec_length info
  have countPos := count.position_eq_width
  have infoStart := info.2.1
  have infoStop := info.2.2
  have countPos2 := count2.position_eq_width
  have scriptStart := script.2.1
  have scriptStop := script.2.2
  have extent := script.1.position_eq
  have widthPositive := compactSizeWidth_positive j
  simp only [Record.span, lengthSpan]
  constructor
  · rw [lengthInfo]
    omega
  · constructor
    · exact scriptStop
    · constructor <;> omega

/-- Output membership uses the complete serialized legacy list as the PQ offset. -/
def OutputAt (x : Owned) (s : OutputSite) : Prop :=
  (∃ i o, x.body.effects.outputs[i]? = some o ∧
    s = ⟨x.owner, i, i, .legacy o⟩) ∨
  (∃ i o, x.body.effects.pqOutputs[i]? = some o ∧
    s = ⟨x.owner, i, x.body.effects.outputs.length + i, .pq o⟩)

theorem outputs_iff (x : Owned) (s : OutputSite) : s ∈ outputs x ↔ OutputAt x s := by
  unfold outputs OutputAt
  rw [List.mem_append]
  simp only [List.mem_iff_getElem, List.length_map,
    List.length_zipIdx, List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
    List.getElem?_eq_some_iff]
  constructor
  · intro h
    rcases h with ⟨i, hi, he⟩ | ⟨i, hi, he⟩
    · exact Or.inl ⟨i, _, ⟨hi, rfl⟩, he.symm⟩
    · exact Or.inr ⟨i, _, ⟨hi, rfl⟩, he.symm⟩
  · intro h
    rcases h with ⟨i, o, ⟨hi, rfl⟩, rfl⟩ | ⟨i, o, ⟨hi, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩

theorem outputs_length (x : Owned) :
    (outputs x).length = x.body.effects.outputs.length + x.body.effects.pqOutputs.length := by
  simp [outputs]

/-- Output projections retain the appropriate independent wire relation. -/
theorem output_record_relation (x : Owned)
    (body : BodySpec x.owner.effectCursor x.owner.authCursor x.body)
    (s : OutputSite) (mem : s ∈ outputs x) :
    match s.output with
    | .legacy o => ∃ c d, Zcash.Transaction.Transparent.Wire.OutputWireSpec c o d
    | .pq o => ∃ c d, PQSpec c o d := by
  obtain ⟨_, _, _, _, _, lo, _, po, _⟩ := body.1
  rcases (outputs_iff x s).1 mem with ⟨i, o, h, rfl⟩ | ⟨i, o, h, rfl⟩
  · exact counted_member lo (List.mem_of_getElem? h)
  · exact counted_member po (List.mem_of_getElem? h)

/-- Output scalars are read from the original bounded effect payload, not a
separately supplied buffer. -/
theorem output_origin (x : Owned)
    (body : BodySpec x.owner.effectCursor x.owner.authCursor x.body)
    (s : OutputSite) (mem : s ∈ outputs x) :
    match s.output with
    | .legacy o => ∃ a b, Zcash.Transaction.Transparent.Wire.OutputWireSpec a o b ∧
        a.bytes = x.owner.effectCursor.bytes ∧ a.limit = x.owner.effectCursor.limit
    | .pq o => ∃ a b, PQSpec a o b ∧
        a.bytes = x.owner.effectCursor.bytes ∧ a.limit = x.owner.effectCursor.limit := by
  obtain ⟨_, _, _, _, li, lo, pi, po, _⟩ := body.1
  have h1 := counted_origin inputMinimum li
  rcases (outputs_iff x s).1 mem with ⟨i, o, h, rfl⟩ | ⟨i, o, h, rfl⟩
  · obtain ⟨a, b, hr, hb, hl⟩ :=
      counted_member_origin (R := Zcash.Transaction.Transparent.Wire.OutputWireSpec)
        Zcash.Transaction.Transparent.Wire.outputWireMinimum lo (List.mem_of_getElem? h)
    exact ⟨a, b, hr, hb.trans h1.1, hl.trans h1.2⟩
  · obtain ⟨a, b, hr, hb, hl⟩ :=
      counted_member_origin (R := PQSpec) pqMinimum po (List.mem_of_getElem? h)
    have h2 := counted_origin Zcash.Transaction.Transparent.Wire.outputWireMinimum lo
    have h3 := counted_origin inputMinimum pi
    exact ⟨a, b, hr, ((hb.trans h3.1).trans h2.1).trans h1.1,
      ((hl.trans h3.2).trans h2.2).trans h1.2⟩

/-- Every independently described input/record pair is projected, in either kind. -/
theorem site_coverage (x : Owned) (kind : Kind) (i : Nat)
    (input : InputView) (record : AuthView)
    (hi : (match kind with | .legacy => x.body.effects.inputs | .pq => x.body.effects.pqInputs)[i]? = some input)
    (hr : (match x.body.auth with
      | none => []
      | some a => match kind with | .legacy => a.legacy | .pq => a.pq)[i]? = some record) :
    (⟨x.owner, kind, i, input, record⟩ : Site) ∈ sites x kind :=
  (sites_iff x kind _).2 ⟨i, input, record, hi, hr, rfl⟩

/-- Word conversion never wraps. -/
theorem wordIndex_iff (i : Nat) (w : UInt32) :
    wordIndex i = some w ↔ i < 2^32 ∧ w.toNat = i := by
  unfold wordIndex
  split
  next h =>
    simp only [Option.some.injEq]
    constructor
    · intro hw; subst w
      exact ⟨h, by simp [Nat.mod_eq_of_lt h]⟩
    · rintro ⟨_, hw⟩
      apply UInt32.toNat_inj.mp
      simp [Nat.mod_eq_of_lt h, hw]
  next h => simp [h]

/-- The original selected source supplies the same local pairing and wire relations. -/
theorem source_site_relations {c : Cursor} {p : Projection} (source : Source c p)
    {x : Owned} (selected : p.selection = .projected x)
    (kind : Kind) (s : Site) (mem : s ∈ sites x kind) :
    x.owner.Original p.envelope ∧ SiteAt x kind s ∧
      (∃ a b, InputSpec a s.input b) ∧ (∃ a b, RecordSpec a s.record b) := by
  have sel := source.selection
  rw [selected] at sel
  exact ⟨sel.1, (sites_iff x kind s).1 mem, site_record_relations x sel.2 kind s mem⟩

end Zcash.Transaction.V7.Transparent
