module

public import Zcash.Transaction.V7.Envelope.Payload
public import Zcash.Transaction.V7.Envelope.LayoutProofs

@[expose] public section

namespace Zcash.Transaction.V7.Envelope
open Zcash.Encoding.Fields

/-- Any payload occurring in either bundle map is an exact valid subcursor of
the original selected transaction interval. -/
theorem ViewWireSpec.payload_scope {c n : Cursor} {v : View}
    (s : ViewWireSpec c v n) {l : Located Span}
    (mem : l ∈ v.effects ∨ l ∈ v.auths) :
    (payloadCursor v l).Valid ∧
      c.position ≤ l.item.body.start ∧ l.item.body.stop ≤ n.position ∧
      (payloadCursor v l).bytes = c.bytes ∧
      (payloadCursor v l).position = l.item.body.start ∧
      (payloadCursor v l).limit = l.item.body.stop := by
  obtain ⟨h, d, e, header, ds, _, es, _, auth⟩ := s.2.2.1
  have ha := header.consumes.advances
  have da := ds.advances deltaMinimum
  have ea := es.advances bundleMinimum
  have aa := auth.advances bundleMinimum
  rcases mem with mem | mem
  · obtain ⟨_, _, _, _, _, lower, ordered, upper, _⟩ := bundle_scope es mem
    refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩
    · change l.item.body.start ≤ l.item.body.stop ∧ l.item.body.stop ≤ v.cursor.bytes.size
      rw [s.1]
      have p := aa.position_le
      have bound := s.advances.2.2.2.2
      exact ⟨ordered, by have size := ha.1.2; omega⟩
    · have p := ha.position_le; have q := da.position_le; omega
    · have p := aa.position_le; omega
    · simp [payloadCursor, s.1]
  · obtain ⟨_, _, _, _, _, lower, ordered, upper, _⟩ := bundle_scope auth mem
    refine ⟨?_, ?_, upper, ?_, rfl, rfl⟩
    · change l.item.body.start ≤ l.item.body.stop ∧ l.item.body.stop ≤ v.cursor.bytes.size
      rw [s.1]
      have bound := s.advances.2.2.2.2
      exact ⟨ordered, by have size := ha.1.2; omega⟩
    · have p := ha.position_le; have q := da.position_le; have r := ea.position_le; omega
    · simp [payloadCursor, s.1]

/-- A successful handoff necessarily comes from an exact, source-preserving return. -/
theorem runPayload_success {α} {v : View} {l : Located Span}
    {read : Cursor → Except DecodeError (α × Cursor)} {value : α}
    (h : runPayload v l read = .ok value) :
    ∃ next, read (payloadCursor v l) = .ok (value, next) ∧
      next.bytes = v.cursor.bytes ∧ next.limit = l.item.body.stop ∧
      next.position = l.item.body.stop := by
  unfold runPayload at h
  cases hr : read (payloadCursor v l) with
  | error err => simp [hr] at h
  | ok pair =>
    rcases pair with ⟨result, next⟩
    by_cases exact : next.bytes = v.cursor.bytes ∧ next.limit = l.item.body.stop ∧
        next.position = l.item.body.stop
    · simp [hr, exact] at h
      subst result
      exact ⟨next, rfl, exact⟩
    · simp [hr, exact] at h

/-- Semantic refinement is inherited only from the supplied decoder's own proof. -/
theorem runPayload_refines {α} {v : View} {l : Located Span}
    {read : Cursor → Except DecodeError (α × Cursor)} {R : Cursor → α → Cursor → Prop}
    (refines : ∀ {value next}, read (payloadCursor v l) = .ok (value, next) →
      R (payloadCursor v l) value next)
    {value : α} (h : runPayload v l read = .ok value) :
    ∃ next, R (payloadCursor v l) value next ∧
      next.bytes = v.cursor.bytes ∧ next.limit = l.item.body.stop ∧
      next.position = l.item.body.stop := by
  obtain ⟨next, result, source, limit, position⟩ := runPayload_success h
  exact ⟨next, refines result, source, limit, position⟩

end Zcash.Transaction.V7.Envelope
