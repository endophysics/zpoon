module

public import Zcash.Block.Framing.Proofs
public import Zcash.Header.Wire.LocalityProofs

@[expose] public section

namespace Zcash.Block.Framing

open Zcash.Encoding.Fields
open Zcash.Header

variable {α β : Type} {elementSpec : Cursor → α → Cursor → Prop} {minimum : Nat}

/-- Transfer source ownership without relocating any header or element. The
caller supplies the lawful element-specific change of backing bytes and limit. -/
def View.replaceSource (rebase : ByteArray → Nat → α → α) (replacement : Cursor)
    (view : View α) : View α :=
  { view with
    cursor := replacement
    header := { view.header with cursor := replacement }
    transactions := view.transactions.map (rebase replacement.bytes replacement.limit) }

private theorem steps_replace {count : Nat} {cursor next replacement : Cursor} {values : List α}
    (minimumBound : ElementMinimum minimum elementSpec)
    (rebase : ByteArray → Nat → α → α) (materialize : α → β)
    (transport : ∀ {c n d value}, elementSpec c value n → c.Replacement n d →
      elementSpec d (rebase d.bytes d.limit value) { d with position := n.position } ∧
      materialize (rebase d.bytes d.limit value) = materialize value)
    (steps : Steps elementSpec count cursor values next) (frame : cursor.Replacement next replacement) :
    Steps elementSpec count replacement (values.map (rebase replacement.bytes replacement.limit))
      { replacement with position := next.position } ∧
      (values.map (rebase replacement.bytes replacement.limit)).map materialize = values.map materialize := by
  induction steps generalizing replacement with
  | nil cursor =>
      rw [← frame.start_eq]
      cases replacement
      exact ⟨.nil _, rfl⟩
  | cons first rest ih =>
      obtain ⟨headFrame, tailFrame⟩ := frame.split (minimumBound first)
        (steps_preserve_view minimumBound rest).2.2
      obtain ⟨head, headEq⟩ := transport first headFrame
      obtain ⟨tail, tailEq⟩ := ih tailFrame
      refine ⟨.cons head tail, ?_⟩
      simp only [List.map_cons, headEq]
      exact congrArg (List.cons _) tailEq

/-- The header, original canonical count, and every ordered element transport
under consumed-interval agreement. A lawful element transport preserves the
materialized list as well as the independent source steps. -/
theorem WireSpec.replace_source {cursor next replacement : Cursor} {view : View α}
    (source : WireSpec elementSpec cursor view next)
    (minimumBound : ElementMinimum minimum elementSpec)
    (rebase : ByteArray → Nat → α → α) (materialize : α → β)
    (transport : ∀ {c n d value}, elementSpec c value n → c.Replacement n d →
      elementSpec d (rebase d.bytes d.limit value) { d with position := n.position } ∧
      materialize (rebase d.bytes d.limit value) = materialize value)
    (frame : cursor.Replacement next replacement) :
    WireSpec elementSpec replacement (view.replaceSource rebase replacement)
      { replacement with position := next.position } ∧
      View.materialize materialize (view.replaceSource rebase replacement) = view.materialize materialize := by
  obtain ⟨afterHeader, header, counted, countSpan⟩ := source.2.2.2
  obtain ⟨headerFrame, restFrame⟩ := frame.split header.advances (counted.advances minimumBound).position_le
  obtain ⟨count, afterCount, countSource, length, steps⟩ := counted
  obtain ⟨countFrame, elementFrame⟩ := restFrame.split countSource.consumes.advances
    (steps_preserve_view minimumBound steps).2.2
  obtain ⟨newSteps, sameElements⟩ := steps_replace minimumBound rebase materialize transport steps elementFrame
  have sameHeader := header.materialize_replace_source headerFrame
  refine ⟨⟨rfl, source.2.1.trans frame.start_eq.symm, source.2.2.1, _, header.replace_source headerFrame,
    ⟨count, _, countSource.replace_source countFrame, by simpa [View.replaceSource] using length, newSteps⟩,
    by simpa [View.replaceSource] using countSpan⟩, ?_⟩
  change (⟨({ view.header with cursor := replacement } : Wire.View).materialize,
    (view.transactions.map (rebase replacement.bytes replacement.limit)).map materialize⟩ : Value β) =
    ⟨view.header.materialize, view.transactions.map materialize⟩
  rw [sameHeader, sameElements]

end Zcash.Block.Framing
