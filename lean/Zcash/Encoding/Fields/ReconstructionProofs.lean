module

public import Zcash.Encoding.Fields.LocalityProofs

@[expose] public section

namespace Zcash.Encoding.Fields

/-- A writer has reconstructed the original prefix through the current cursor.
This proposition does not add an executable accumulator or another grammar. -/
structure AppendReplay (start current : Cursor) (out : ByteArray) : Prop where
  sameBytes : current.bytes = start.bytes
  ordered : start.position ≤ current.position
  original : out = start.bytes.extract start.position current.position

theorem AppendReplay.initial (cursor : Cursor) : AppendReplay cursor cursor ByteArray.empty :=
  ⟨rfl, Nat.le_refl _, by simp⟩

theorem AppendReplay.advance {start cursor next : Cursor} {out cooked : ByteArray} {width : Nat}
    (replay : AppendReplay start cursor out) (step : cursor.AdvancesAtLeast next width)
    (written : cooked = out ++ cursor.bytes.extract cursor.position next.position) :
    AppendReplay start next cooked := by
  have last := step.position_le
  refine ⟨step.2.1.trans replay.sameBytes, Nat.le_trans replay.ordered last, ?_⟩
  rw [written, replay.original, replay.sameBytes]
  exact (ByteArray.extract_eq_extract_append_extract cursor.position replay.ordered last).symm

theorem AppendReplay.fixed {start cursor next : Cursor} {out field cooked : ByteArray} {width : Nat}
    (replay : AppendReplay start cursor out) (step : cursor.Consumes next width)
    (written : cooked = out ++ field)
    (source : cursor.bytes.extract cursor.position next.position = field) :
    AppendReplay start next cooked :=
  replay.advance step.advances (source.symm ▸ written)

theorem AppendReplay.counted {α β : Type} {element : Cursor → α → Cursor → Prop}
    {start cursor next : Cursor} {values : List α} {out : ByteArray} {minimum : Nat}
    (replay : AppendReplay start cursor out) (wire : CountedSpec element cursor values next)
    (minBound : ElementMinimum minimum element) (materialize : ByteArray → α → β)
    (appendItem : ByteArray → β → ByteArray)
    (preserves : ∀ out value, appendItem out value = out ++ appendItem ByteArray.empty value)
    (exactBytes : ∀ {c n value}, element c value n →
      c.bytes.extract c.position n.position = appendItem ByteArray.empty (materialize c.bytes value)) :
    AppendReplay start next (appendCounted out appendItem (values.map (materialize start.bytes))) := by
  apply replay.advance (wire.advances minBound)
  rw [appendCounted_map]
  apply appendCounted_extract_with_base out element minimum appendItem materialize start.bytes
    (fun destination value => preserves destination (materialize start.bytes value)) _ minBound wire replay.sameBytes
  intro c n value source bytes
  simpa only [bytes] using exactBytes source

end Zcash.Encoding.Fields
