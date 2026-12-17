module

public import Zcash.Transaction.V7.Envelope.Proofs

@[expose] public section

namespace Zcash.Transaction.V7.Envelope
open Zcash.Encoding.Fields

variable {c n r : Cursor} {v : View}

theorem HeaderSpec.replace_source {h : Header} (s : HeaderSpec c h n) (f : c.Replacement n r) :
    HeaderSpec r h {r with position := n.position} := by
  obtain ⟨_, _, _, word, group, sel, branch, expiry⟩ := s
  obtain ⟨fw, f⟩ := f.split word.1.advances ((group.1.trans branch.1).trans expiry.1).advances.position_le
  obtain ⟨fg, f⟩ := f.split group.1.advances (branch.1.trans expiry.1).advances.position_le
  obtain ⟨fb, fe⟩ := f.split branch.1.advances expiry.1.advances.position_le
  exact ⟨_, _, _, word.replace_source fw, group.replace_source fg, sel,
    branch.replace_source fb, expiry.replace_source fe⟩

private theorem RecordSpec.replace_source {α} {body : Cursor → α → Cursor → Prop}
    (progress : ∀ {a l b}, body a l b → a.position ≤ b.position)
    (localBody : ∀ {a l b t}, body a l b → a.Replacement b t → body t l {t with position := b.position})
    {l : Located α} (s : RecordSpec body c l n) (f : c.Replacement n r) :
    RecordSpec body r l {r with position := n.position} := by
  obtain ⟨start, _, _, t, k, payload⟩ := s
  obtain ⟨ft, rest⟩ := f.split t.consumes.advances
    (Nat.le_trans k.consumes.advances.position_le (progress payload))
  obtain ⟨fk, fp⟩ := rest.split k.consumes.advances (progress payload)
  exact ⟨start.trans f.start_eq.symm, _, _, t.replace_source ft, k.replace_source fk, localBody payload fp⟩

theorem ViewWireSpec.replace_source (s : ViewWireSpec c v n) (f : c.Replacement n r) :
    ViewWireSpec r {v with cursor := r} {r with position := n.position} := by
  obtain ⟨h, d, e, header, ds, de, es, ee, auth⟩ := s.2.2.1
  have da := ds.advances deltaMinimum
  have ea := es.advances bundleMinimum
  have aa := auth.advances bundleMinimum
  obtain ⟨fh, f⟩ := f.split header.consumes.advances
    (Nat.le_trans da.position_le (Nat.le_trans ea.position_le aa.position_le))
  obtain ⟨fd, f⟩ := f.split da (Nat.le_trans ea.position_le aa.position_le)
  obtain ⟨fe, fa⟩ := f.split ea aa.position_le
  have localBundle : ∀ {a b t l}, BundleSpec a l b → a.Replacement b t →
      BundleSpec t l {t with position := b.position} := by
    intro a b t l wire frame
    exact RecordSpec.replace_source (fun w => w.advances.position_le)
      (fun w g => w.replace_source g) wire frame
  refine ⟨rfl, s.2.1, ⟨{r with position := h.position}, {r with position := d.position},
    {r with position := e.position}, header.replace_source fh, ?_, de,
    es.replace_source bundleMinimum localBundle fe, ee, auth.replace_source bundleMinimum localBundle fa⟩,
    s.2.2.2⟩
  exact ds.replace_source deltaMinimum (fun w g => RecordSpec.replace_source
    (fun p => p.1.advances.position_le) (fun p frame => p.replace_source frame) w g) fd

private theorem materialize_local {l : Located Span} (s : BundleSpec c l n) (f : c.Replacement n r) :
    materializeBundle r.bytes l = materializeBundle c.bytes l := by
  obtain ⟨_, _, _, t, k, _, _, len, bytes⟩ := s
  have before := (t.consumes.trans k.consumes).trans len.consumes
  have valid := bytesSpec_span_valid bytes
  rw [before.bytes_eq] at valid
  have eq := f.extract_eq valid (by rw [bytes.2.1]; exact before.advances.position_le)
    (Nat.le_of_eq bytes.2.2)
  simp only [materializeBundle, eq]

theorem ViewWireSpec.materialize_replace_source (s : ViewWireSpec c v n) (f : c.Replacement n r) :
    ({v with cursor := r} : View).materialize = v.materialize := by
  obtain ⟨_, _, _, header, ds, _, es, _, auth⟩ := s.2.2.1
  have da := ds.advances deltaMinimum
  have ea := es.advances bundleMinimum
  have aa := auth.advances bundleMinimum
  obtain ⟨_, f⟩ := f.split header.consumes.advances
    (Nat.le_trans da.position_le (Nat.le_trans ea.position_le aa.position_le))
  obtain ⟨_, f⟩ := f.split da (Nat.le_trans ea.position_le aa.position_le)
  obtain ⟨fe, fa⟩ := f.split ea aa.position_le
  have e := es.materialize_replace_source bundleMinimum materializeBundle materialize_local fe
  have a := auth.materialize_replace_source bundleMinimum materializeBundle materialize_local fa
  simp only [ea.2.1, da.2.1, header.consumes.bytes_eq] at e a
  simp only [View.materialize, s.1, e, a]

theorem decodePrefixWithBudget_replace {b : Budget}
    (read : decodePrefixWithBudget b c = .ok (v,n)) (f : c.Replacement n r) :
    decodePrefixWithBudget b r = .ok ({v with cursor := r}, {r with position := n.position}) := by
  obtain ⟨s, ok⟩ := (decodePrefixWithBudget_iff _ _ _ _).mp read
  exact (decodePrefixWithBudget_iff _ _ _ _).mpr ⟨s.replace_source f, ok⟩

/-- The suffix can be hidden without enlarging any cap or copying a payload. -/
theorem decodePrefixWithBudget_restrict {b : Budget}
    (read : decodePrefixWithBudget b c = .ok (v,n)) :
    decodeExactWithBudget b {c with limit := n.position} =
      .ok ({v with cursor := {c with limit := n.position}}, {n with limit := n.position}) := by
  obtain ⟨s, ok⟩ := (decodePrefixWithBudget_iff _ _ _ _).mp read
  have step := s.advances
  have f : c.Replacement n {c with limit := n.position} :=
    ⟨⟨step.position_le, Nat.le_trans step.2.2.2.2 step.1.2⟩, rfl, Nat.le_refl _, fun _ _ _ => rfl⟩
  have exactWire := s.replace_source f
  have endEq : ({bytes := c.bytes, position := n.position, limit := n.position} : Cursor) =
      {n with limit := n.position} := by rw [step.2.1]
  exact (decodeExactWithBudget_iff _ _ _ _).mpr ⟨endEq ▸ exactWire, ok, rfl⟩

end Zcash.Transaction.V7.Envelope
