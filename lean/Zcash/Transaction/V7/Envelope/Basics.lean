module

public import Lean.Elab.Tactic.Omega
public import Zcash.Encoding.Fields.LocalityProofs
public import Zcash.Transaction.V7.Envelope.Spec

@[expose] public section

namespace Zcash.Transaction.V7.Envelope
open Zcash.Encoding.Fields

theorem HeaderSpec.consumes {c n : Cursor} {h : Header} (s : HeaderSpec c h n) :
    c.Consumes n 16 := by
  obtain ⟨_, _, _, w, g, _, b, e⟩ := s
  exact ((w.1.trans g.1).trans b.1).trans e.1

theorem deltaMinimum : ElementMinimum 10 DeltaSpec := by
  rintro c l n ⟨_, _, _, t, v, i⟩
  have all := (t.consumes.trans v.consumes).trans i.1
  have p := compactSizeWidth_positive l.item.key.typeId
  have q := compactSizeWidth_positive l.item.key.variant
  exact ⟨all.1, all.bytes_eq, all.limit_eq, by rw [all.position_eq]; omega, all.2.2⟩

/-- The count of payload bytes may be zero; its CompactSize field may not be absent. -/
theorem bundleProgress {c n : Cursor} {l : Located Span} (s : BundleSpec c l n) :
    c.AdvancesAtLeast n (3 + l.item.body.length) := by
  obtain ⟨_, _, _, t, v, len, _, k, bytes⟩ := s
  have all := ((t.consumes.trans v.consumes).trans k.consumes).trans bytes.1
  have p := compactSizeWidth_positive l.item.key.typeId
  have q := compactSizeWidth_positive l.item.key.variant
  have r := compactSizeWidth_positive len
  have size := bytesSpec_length bytes
  exact ⟨all.1, all.bytes_eq, all.limit_eq, by rw [all.position_eq]; omega, all.2.2⟩

theorem bundleMinimum : ElementMinimum 3 BundleSpec := by
  intro c l n s
  obtain ⟨a, b, d, f, g⟩ := bundleProgress s
  exact ⟨a, b, d, by omega, g⟩

theorem ViewWireSpec.advances {c n : Cursor} {v : View} (s : ViewWireSpec c v n) :
    c.AdvancesAtLeast n 0 := by
  obtain ⟨h, d, e, header, ds, _, es, _, auth⟩ := s.2.2.1
  have a := header.consumes.advances
  have b := ds.advances deltaMinimum
  have f := es.advances bundleMinimum
  have g := auth.advances bundleMinimum
  refine ⟨a.1, g.2.1.trans (f.2.1.trans (b.2.1.trans a.2.1)),
    g.2.2.1.trans (f.2.2.1.trans (b.2.2.1.trans a.2.2.1)), ?_, ?_⟩
  · exact Nat.le_trans a.position_le (Nat.le_trans b.position_le (Nat.le_trans f.position_le g.position_le))
  · rw [← a.2.2.1, ← b.2.2.1, ← f.2.2.1]
    exact g.2.2.2.2

theorem ViewWireSpec.next_eq {c n : Cursor} {v : View} (s : ViewWireSpec c v n) :
    v.next = n := by
  simp only [View.next, s.1, s.2.1, ← s.advances.2.1, ← s.advances.2.2.1]

end Zcash.Transaction.V7.Envelope
