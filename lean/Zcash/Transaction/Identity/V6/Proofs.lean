module
import all Init.Data.String.Defs

public import Zcash.Transaction.Identity.V6.Exec
public import Zcash.Transaction.Digest.V6.Proofs
public import Zcash.Transaction.V6.Proofs

@[expose] public section

namespace Zcash.Transaction.Identity.V6

open Zcash.Encoding.Fields
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V6

attribute [local simp] Except.bind Except.pure Functor.map Except.map

/-- The executable V6 root refines the independently read-back five-child
source tree. -/
theorem digest_spec {hash : Interpretation} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next) :
    DigestSpec hash view (digest hash view) := by
  refine ⟨tree view, ?_, rfl⟩
  exact ⟨headerNode view, transparentNode view, saplingNode view, orchardNode view, ironwoodNode view,
    components_spec wire, rfl⟩

/-- The independent V6 TxID tree relation determines the executable five-child
root once its source component relation is canonicalized. -/
theorem TreeSpec.canonical {view : Zcash.Transaction.V6.View} {node : Node}
    (specified : TreeSpec view node) : node = tree view := by
  obtain ⟨header, transparent, sapling, orchard, ironwood, components, nodeEq⟩ := specified
  obtain ⟨headerEq, transparentEq, saplingEq, orchardEq, ironwoodEq⟩ := components.canonical
  rw [headerEq, transparentEq, saplingEq, orchardEq, ironwoodEq] at nodeEq
  simpa [tree] using nodeEq

/-- An independently specified V6 TxID has the executable root evaluation. -/
theorem DigestSpec.canonical {hash : Interpretation} {view : Zcash.Transaction.V6.View} {id : TxId}
    (specified : DigestSpec hash view id) : id = digest hash view := by
  obtain ⟨root, treeSpecified, rawSpecified⟩ := specified
  rw [treeSpecified.canonical] at rawSpecified
  cases id
  cases rawSpecified
  rfl

/-- The pure root keeps the mandatory five named child roles in protocol order. -/
theorem tree_root_children (view : Zcash.Transaction.V6.View) :
    tree view = Node.parent .v6TxId
      (Zcash.Transaction.Digest.V5.branchDomain "ZcashTxHash_" view.branchId)
      [headerNode view, transparentNode view, saplingNode view, orchardNode view, ironwoodNode view] := rfl

/-- Successful exact decoding is exactly a complete V6 source interval paired
with the public V6 TxID construction. -/
theorem decodeExact_view_iff (hash : Interpretation) (cursor : Cursor)
    (id : TxId) (view : Zcash.Transaction.V6.View) :
    decodeExact hash cursor = .ok (id, view) ↔
      Zcash.Transaction.V6.decodeExact cursor = .ok view ∧ id = digest hash view := by
  constructor
  · intro decoded
    cases parsed : Zcash.Transaction.V6.decodeExact cursor with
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

/-- The decoder endpoint retains an exact original V6 interval rather than a
prefix, re-encoding, or V5-selector premise. -/
theorem decodeExact_source {hash : Interpretation} {cursor : Cursor} {id : TxId}
    {view : Zcash.Transaction.V6.View} (decoded : decodeExact hash cursor = .ok (id, view)) :
    Zcash.Transaction.V6.ViewWireSpec cursor view { cursor with position := cursor.limit } := by
  exact (Zcash.Transaction.V6.decodeExact_view_iff _ _).mp
    ((decodeExact_view_iff hash cursor id view).mp decoded).1

private theorem decode_source_at_view {cursor : Cursor} {view : Zcash.Transaction.V6.View}
    (source : Zcash.Transaction.V6.ViewWireSpec cursor view
      { cursor with position := cursor.limit }) :
    Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next := by
  simpa [source.cursor_eq, source.next_eq] using source

/-- Exact decoder success constructively carries the independent TxID meaning. -/
theorem decodeExact_digest_spec {hash : Interpretation} {cursor : Cursor} {id : TxId}
    {view : Zcash.Transaction.V6.View} (decoded : decodeExact hash cursor = .ok (id, view)) :
    DigestSpec hash view id := by
  obtain ⟨parsed, idEq⟩ := (decodeExact_view_iff hash cursor id view).mp decoded
  subst id
  exact digest_spec (decode_source_at_view
    ((Zcash.Transaction.V6.decodeExact_view_iff cursor view).mp parsed))

/-- Exact-source completeness needs no provider-success premise because this is
the pure interpretation endpoint. -/
theorem decodeExact_complete {hash : Interpretation} {cursor : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view { cursor with position := cursor.limit }) :
    decodeExact hash cursor = .ok (digest hash view, view) := by
  have parsed : Zcash.Transaction.V6.decodeExact cursor = .ok view :=
    (Zcash.Transaction.V6.decodeExact_view_iff _ _).mpr wire
  simp [decodeExact, parsed, Except.map]

/-- Exact decoder success is equivalent to the independently specified V6 TxID
result. -/
theorem decodeExact_independent_iff (hash : Interpretation) (cursor : Cursor)
    (id : TxId) (view : Zcash.Transaction.V6.View) :
    decodeExact hash cursor = .ok (id, view) ↔ ExactDigest hash cursor id view := by
  constructor
  · intro decoded
    exact ⟨decodeExact_source decoded, decodeExact_digest_spec decoded⟩
  · intro specified
    rw [specified.2.canonical]
    exact decodeExact_complete specified.1

/-- The V6 TxID root preimage is exactly five 32-byte child digests. -/
theorem tree_root_preimage_size (hash : Interpretation) (view : Zcash.Transaction.V6.View) :
    (Zcash.Transaction.Digest.V5.message ByteArray.empty
      [Node.eval hash (headerNode view), Node.eval hash (transparentNode view),
        Node.eval hash (saplingNode view), Node.eval hash (orchardNode view),
        Node.eval hash (ironwoodNode view)] ByteArray.empty).size = 160 :=
  txid_root_preimage_size hash view

end Zcash.Transaction.Identity.V6
