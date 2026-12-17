module
import all Init.Data.String.Defs

public import Zcash.Transaction.Identity.V5.Exec
public import Zcash.Transaction.Digest.V5.EffectsProofs
public import Zcash.Transaction.V5.Proofs

@[expose] public section

namespace Zcash.Transaction.Identity.V5

open Zcash.Encoding.Fields
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V5

attribute [local simp] Except.bind Except.pure Functor.map Except.map

/-- The executable root has the independent ZIP 244 source meaning once its four
source-derived branches have been established. -/
theorem digest_refines {hash : Interpretation} {view : Zcash.Transaction.V5.View}
    {header transparent sapling orchard : Node}
    (components : ComponentsSpec view header transparent sapling orchard)
    (nodes : header = headerNode view ∧ transparent = transparentNode view ∧
      sapling = saplingNode view ∧ orchard = orchardNode view) :
    DigestSpec hash view (digest hash view) := by
  obtain ⟨wire, headerSource, transparentSource, saplingSource, orchardSource⟩ := components
  rcases nodes with ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨tree view, ?_, rfl⟩
  refine ⟨headerNode view, transparentNode view, saplingNode view, orchardNode view,
    ⟨wire, headerSource, transparentSource, saplingSource, orchardSource⟩, rfl⟩

/-- Canonical source branches immediately refine the public executable TxID root. -/
theorem digest_refines_canonical {hash : Interpretation} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec view.cursor view view.next)
    (header : HeaderNodeSpec view (headerNode view))
    (transparent : TransparentNodeSpec view (transparentNode view))
    (sapling : SaplingNodeSpec view (saplingNode view))
    (orchard : OrchardNodeSpec view (orchardNode view)) :
    DigestSpec hash view (digest hash view) :=
  digest_refines (componentsSpec_of_nodes wire header transparent sapling orchard)
    ⟨rfl, rfl, rfl, rfl⟩

/-- An exact V5 source supplies every independent effect branch of the public
ZIP-244 TxID tree. -/
theorem digest_refines_exact_source {hash : Interpretation} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec view.cursor view view.next) :
    DigestSpec hash view (digest hash view) :=
  digest_refines (components_spec_of_exact_source wire) ⟨rfl, rfl, rfl, rfl⟩

/-- Successful exact decoding is equivalent to the V5 bounded source grammar; the
identity endpoint neither accepts a prefix nor re-encodes the source. -/
theorem decodeExact_view_iff (hash : Interpretation) (cursor : Cursor)
    (id : TxId) (view : Zcash.Transaction.V5.View) :
    decodeExact hash cursor = .ok (id, view) ↔
      Zcash.Transaction.V5.decodeExact cursor = .ok view ∧ id = digest hash view := by
  constructor
  · intro decoded
    cases parsed : Zcash.Transaction.V5.decodeExact cursor with
    | error error => simp [decodeExact, parsed, Except.map] at decoded
    | ok actual =>
      have same : (digest hash actual, actual) = (id, view) := by
        simpa [decodeExact, parsed, Except.map] using decoded
      obtain ⟨digestEq, viewEq⟩ := Prod.mk.inj same
      subst view
      exact ⟨rfl, digestEq.symm⟩
  · rintro ⟨parsed, idEq⟩
    subst id
    simp [decodeExact, parsed, Except.map]

/-- The endpoint's successful view is a complete original interval, by the V5 decoder
rather than an assumed serialization equality. -/
theorem decodeExact_source {hash : Interpretation} {cursor : Cursor} {id : TxId}
    {view : Zcash.Transaction.V5.View}
    (decoded : decodeExact hash cursor = .ok (id, view)) :
    Zcash.Transaction.V5.ViewWireSpec cursor view { cursor with position := cursor.limit } := by
  exact (Zcash.Transaction.V5.decodeExact_view_iff _ _).mp ((decodeExact_view_iff _ _ _ _).mp decoded).1

private theorem decode_source_at_view {cursor : Cursor} {view : Zcash.Transaction.V5.View}
    (source : Zcash.Transaction.V5.ViewWireSpec cursor view
      { cursor with position := cursor.limit }) :
    Zcash.Transaction.V5.ViewWireSpec view.cursor view view.next := by
  rcases source with ⟨cursorEq, spanStart, spanStop, afterEnvelope, envelope, selected, body⟩
  subst cursor
  simpa [Zcash.Transaction.V5.View.next, spanStop] using
    ⟨rfl, spanStart, spanStop, afterEnvelope, envelope, selected, body⟩

/-- Every successful exact TxID decode has the independently specified root
meaning, over the complete source interval. -/
theorem decodeExact_digestSpec {hash : Interpretation} {cursor : Cursor} {id : TxId}
    {view : Zcash.Transaction.V5.View}
    (decoded : decodeExact hash cursor = .ok (id, view)) :
    DigestSpec hash view id := by
  obtain ⟨parsed, idEq⟩ := (decodeExact_view_iff hash cursor id view).mp decoded
  subst id
  exact digest_refines_exact_source
    (decode_source_at_view ((Zcash.Transaction.V5.decodeExact_view_iff _ _).mp parsed))

/-- Accepted exact results are precisely parser successes with the executable
root, and every such result carries `DigestSpec`. -/
theorem decodeExact_digest_spec_iff {hash : Interpretation} {cursor : Cursor} {id : TxId}
    {view : Zcash.Transaction.V5.View} :
    decodeExact hash cursor = .ok (id, view) ↔
      Zcash.Transaction.V5.decodeExact cursor = .ok view ∧ id = digest hash view ∧
        DigestSpec hash view id := by
  constructor
  · intro decoded
    obtain ⟨parsed, idEq⟩ := (decodeExact_view_iff hash cursor id view).mp decoded
    exact ⟨parsed, idEq, decodeExact_digestSpec decoded⟩
  · rintro ⟨parsed, idEq, _⟩
    exact (decodeExact_view_iff hash cursor id view).mpr ⟨parsed, idEq⟩
/-- Exact source constructively completes the public endpoint without a hash-provider
success premise. -/
theorem decodeExact_complete {hash : Interpretation} {cursor : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec cursor view { cursor with position := cursor.limit }) :
    decodeExact hash cursor = .ok (digest hash view, view) := by
  have parsed : Zcash.Transaction.V5.decodeExact cursor = .ok view :=
    (Zcash.Transaction.V5.decodeExact_view_iff _ _).mpr wire
  simp [decodeExact, parsed, Except.map]


/-- T.1--T.4 are the sole TxID root children, in the ZIP 244 order. -/
theorem tree_root_children (view : Zcash.Transaction.V5.View) :
    tree view = Node.parent .v5TxId (branchDomain "ZcashTxHash_" view.branchId)
      [headerNode view, transparentNode view, saplingNode view, orchardNode view] := rfl

/-- The TxID root consumes exactly four raw 32-byte child digests. -/
theorem tree_root_preimage_size (hash : Interpretation) (view : Zcash.Transaction.V5.View) :
    (message ByteArray.empty
      [Node.eval hash (headerNode view), Node.eval hash (transparentNode view),
        Node.eval hash (saplingNode view), Node.eval hash (orchardNode view)]
      ByteArray.empty).size = 128 := by
  simp [message, ByteArray.size_append,
    (Node.eval hash (headerNode view)).property,
    (Node.eval hash (transparentNode view)).property,
    (Node.eval hash (saplingNode view)).property,
    (Node.eval hash (orchardNode view)).property]

end Zcash.Transaction.Identity.V5
