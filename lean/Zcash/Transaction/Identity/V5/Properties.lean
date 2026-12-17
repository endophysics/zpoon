module

public import Zcash.Transaction.Digest.V5.EffectsSaplingPayloadProofs
public import Zcash.Transaction.Digest.V5.EffectsUniqueProofs
public import Zcash.Transaction.Identity.V5.Proofs

@[expose] public section

namespace Zcash.Transaction.Digest.V5

/-- The five T.1 words are present in the selected effect payload. -/
theorem headerNode_eq_of_effectPayload {left right : Zcash.Transaction.V5.View}
    (same : Fields.effectPayload left = Fields.effectPayload right) : headerNode left = headerNode right := by
  have version : left.version = right.version := congrArg Fields.EffectPayload.version same
  have group : left.groupId = right.groupId := congrArg Fields.EffectPayload.groupId same
  have branch : left.branchId = right.branchId := congrArg Fields.EffectPayload.branchId same
  have lock : left.lockTime = right.lockTime := congrArg Fields.EffectPayload.lockTime same
  have expiry : left.expiryHeight = right.expiryHeight := congrArg Fields.EffectPayload.expiryHeight same
  simp only [headerNode, headerMessage, version, group, branch, lock, expiry]

end Zcash.Transaction.Digest.V5

namespace Zcash.Transaction.Identity.V5

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V5

theorem TreeSpec.canonical {view : Zcash.Transaction.V5.View} {root : Node}
    (source : TreeSpec view root) : root = tree view := by
  obtain ⟨header, transparent, sapling, orchard, components, shaped⟩ := source
  obtain ⟨rfl, rfl, rfl, rfl⟩ := components.canonical
  exact shaped

theorem DigestSpec.canonical {hash : Interpretation} {view : Zcash.Transaction.V5.View} {id : TxId}
    (source : DigestSpec hash view id) : id = digest hash view := by
  obtain ⟨root, spec, raw⟩ := source
  rw [spec.canonical] at raw
  cases id
  cases raw
  rfl

/-- Successful exact decoding is equivalent to independent source semantics;
this direction does not require the caller to supply successful execution. -/
theorem decodeExact_independent_iff (hash : Interpretation) (cursor : Cursor)
    (view : Zcash.Transaction.V5.View) (id : TxId) :
    decodeExact hash cursor = .ok (id, view) ↔ ExactDigest hash cursor id view := by
  constructor
  · intro observed
    exact ⟨decodeExact_source observed, decodeExact_digestSpec observed⟩
  · intro source
    rw [source.2.canonical]
    exact decodeExact_complete source.1

/-- Authorization-only edits preserve the TxID tree, even when the exact wire
coordinates move. This is a message equality, not a hash-injectivity claim. -/
theorem tree_eq_of_effectPayload {lc ln rc rn : Cursor} {left right : Zcash.Transaction.V5.View}
    (leftWire : Zcash.Transaction.V5.ViewWireSpec lc left ln)
    (rightWire : Zcash.Transaction.V5.ViewWireSpec rc right rn)
    (same : Fields.effectPayload left = Fields.effectPayload right) : tree left = tree right := by
  have branch : left.branchId = right.branchId := congrArg Fields.EffectPayload.branchId same
  simp only [tree, branch, headerNode_eq_of_effectPayload same, transparentNode_eq_of_effectPayload same,
    saplingNode_eq_of_effectPayload same, orchardNode_eq_of_effectPayload leftWire rightWire same]

theorem digest_eq_of_effectPayload (hash : Interpretation) {lc ln rc rn : Cursor}
    {left right : Zcash.Transaction.V5.View} (leftWire : Zcash.Transaction.V5.ViewWireSpec lc left ln)
    (rightWire : Zcash.Transaction.V5.ViewWireSpec rc right rn)
    (same : Fields.effectPayload left = Fields.effectPayload right) : digest hash left = digest hash right := by
  simp only [digest, tree_eq_of_effectPayload leftWire rightWire same]

end Zcash.Transaction.Identity.V5
