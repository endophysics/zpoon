module

public import Zcash.Transaction.AuthorizationCommitment.V6.Exec
public import Zcash.Transaction.Digest.V6.Proofs
public import Zcash.Transaction.V6.Proofs
public import Zcash.Transaction.V5.ValueReadbackProofs
public import Zcash.Transaction.SignatureDigest.V3.FinalProofs

@[expose] public section

namespace Zcash.Transaction.AuthorizationCommitment.V6

open Zcash.Encoding Zcash.Encoding.Fields Zcash.Pools
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.SignatureDigest.V3
open Zcash.Transaction.Digest.V6

attribute [local simp] Except.bind Except.pure Functor.map Except.map

private theorem foldJoin (fields : List ByteArray) (acc : ByteArray) :
    fields.foldl ByteArray.fastAppend acc =
      acc ++ fields.foldr (· ++ ·) ByteArray.empty := by
  induction fields generalizing acc with
  | nil => simp
  | cons field fields ih =>
      simp only [List.foldl_cons, List.foldr_cons, ih,
        ByteArray.fastAppend_eq, ByteArray.append_assoc]

private theorem join_eq (fields : List ByteArray) :
    join fields = fields.foldr (· ++ ·) ByteArray.empty := by
  simp [join, foldJoin]

private theorem join_spec (fields : List ByteArray) : OrderedJoin fields (join fields) := by
  rw [join_eq]
  exact orderedJoin_foldr fields

private theorem join_unique {fields : List ByteArray} {bytes : ByteArray}
    (source : OrderedJoin fields bytes) : bytes = join fields := by
  rw [join_eq]
  exact orderedJoin_eq_foldr source

private theorem script_fields_canonical {bytes : ByteArray}
    {inputs : List Zcash.Transaction.Transparent.Wire.InputView} {fields : List ByteArray}
    (source : ScriptSigFields bytes inputs fields) :
    fields = inputs.map (fun input => transparentScriptField bytes input.scriptSig) := by
  induction source with
  | nil => rfl
  | @cons input inputs field fields source _ induction =>
      obtain ⟨countBytes, canonical, joined⟩ := source
      have countEq :=
        canonical.2.trans (compactSizeBytes_appendCompactSize64 _ canonical.1).2.symm
      simp only [List.map_cons, ← induction]
      congr 1
      simpa [countEq, transparentScriptField, appendVarBytes, ByteArray.fastAppend_eq]
        using orderedJoin_eq_foldr joined

private theorem script_field_spec (bytes : ByteArray) (input : Zcash.Transaction.Transparent.Wire.InputView)
    (bound : (input.scriptSig.extract bytes).size ≤ maxCompactSize64) :
    ScriptSigBytes bytes input (transparentScriptField bytes input.scriptSig) := by
  let script := input.scriptSig.extract bytes
  refine ⟨appendCompactSize64 ByteArray.empty script.size,
    compactSizeBytes_appendCompactSize64 _ bound, ?_⟩
  simpa [transparentScriptField, appendVarBytes, ByteArray.fastAppend_eq, script]
    using orderedJoin_foldr [appendCompactSize64 ByteArray.empty script.size, script]

private theorem script_fields_spec (bytes : ByteArray) (inputs : List Zcash.Transaction.Transparent.Wire.InputView)
    (bounds : ∀ input ∈ inputs, (input.scriptSig.extract bytes).size ≤ maxCompactSize64) :
    ScriptSigFields bytes inputs (inputs.map fun input => transparentScriptField bytes input.scriptSig) := by
  induction inputs with
  | nil => exact .nil
  | cons input inputs ih =>
      exact .cons (script_field_spec bytes input (bounds _ (by simp)))
        (ih fun rest present => bounds rest (List.mem_cons_of_mem _ present))

private theorem script_bounds {cursor next : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next) :
    ∀ input ∈ view.inputs, (input.scriptSig.extract view.bytes).size ≤ maxCompactSize64 := by
  obtain ⟨_, front⟩ := wire.front_source
  intro input present
  exact front.materialize_frontWellFormed.2.2.2.1 _
    (List.mem_map.mpr ⟨input, present, rfl⟩)

/-- A.1 reads each original script span and its individual canonical frame. -/
theorem transparent_leaf_readback {cursor next : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next) :
    TransparentScriptsMessage view (transparentScriptsMessage view) :=
  ⟨_, script_fields_spec view.bytes view.inputs (script_bounds wire), join_spec _⟩

/-- A.2 preserves all categories then appends the conditional shared anchor once. -/
theorem sapling_leaf_readback (view : Zcash.Transaction.V6.View) :
    SaplingAuthorizationMessage view (saplingAuthorizationMessage view) :=
  join_spec _

/-- A.3/A.4 select opaque aggregate proof bytes, ordered action signatures,
binding signature, and finally that pool's anchor. -/
theorem orchard_leaf_readback (view : Zcash.Transaction.V6.View) :
    OrchardAuthorizationMessage view (orchardAuthorizationMessage view) := by
  cases tail : view.orchard.tail <;>
    simpa [OrchardAuthorizationMessage, ActionAuthorizationMessage,
      orchardAuthorizationMessage, orchardAuthorizationFields, actionAuthorizationFields, tail] using
      join_spec (orchardAuthorizationFields view)

theorem ironwood_leaf_readback (view : Zcash.Transaction.V6.View) :
    IronwoodAuthorizationMessage view (ironwoodAuthorizationMessage view) := by
  cases tail : view.ironwood.tail <;>
    simpa [IronwoodAuthorizationMessage, ActionAuthorizationMessage,
      ironwoodAuthorizationMessage, ironwoodAuthorizationFields, actionAuthorizationFields, tail] using
      join_spec (ironwoodAuthorizationFields view)

/-- Every valid V6 source gives the actual four authorization leaves their
independent source-message meanings. -/
theorem tree_spec {cursor next : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next) : TreeSpec view (tree view) :=
  ⟨transparentScriptsMessage view, saplingAuthorizationMessage view,
    orchardAuthorizationMessage view, ironwoodAuthorizationMessage view,
    transparent_leaf_readback wire, sapling_leaf_readback view,
    orchard_leaf_readback view, ironwood_leaf_readback view, rfl⟩

/-- The executable authorization result refines the exact V6 source tree. -/
theorem digest_spec (hash : Interpretation) {cursor next : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next) :
    DigestSpec hash view (digest hash view) :=
  ⟨by
    rw [wire.cursor_eq, wire.next_eq]
    exact wire,
    tree view, tree_spec wire, rfl⟩

/-- Every independently specified V6 authorization root is the executable
four-leaf tree. -/
theorem TreeSpec.canonical {view : Zcash.Transaction.V6.View} {root : Node}
    (specified : TreeSpec view root) : root = tree view := by
  obtain ⟨transparent, sapling, orchard, ironwood, transparentSpecified, saplingSpecified,
    orchardSpecified, ironwoodSpecified, rootSpecified⟩ := specified
  have transparentEq : transparent = transparentScriptsMessage view := by
    obtain ⟨fields, framed, ordered⟩ := transparentSpecified
    simpa only [transparentScriptsMessage, transparentScriptFields,
      script_fields_canonical framed] using join_unique ordered
  have saplingEq : sapling = saplingAuthorizationMessage view := join_unique saplingSpecified
  have orchardEq : orchard = orchardAuthorizationMessage view := by
    exact join_unique (fields := orchardAuthorizationFields view) (by
      cases tail : view.orchard.tail <;>
        simpa [OrchardAuthorizationMessage, ActionAuthorizationMessage,
          orchardAuthorizationMessage, orchardAuthorizationFields, actionAuthorizationFields, tail] using
          orchardSpecified)
  have ironwoodEq : ironwood = ironwoodAuthorizationMessage view := by
    exact join_unique (fields := ironwoodAuthorizationFields view) (by
      cases tail : view.ironwood.tail <;>
        simpa [IronwoodAuthorizationMessage, ActionAuthorizationMessage,
          ironwoodAuthorizationMessage, ironwoodAuthorizationFields, actionAuthorizationFields, tail] using
          ironwoodSpecified)
  simpa [tree, transparentEq, saplingEq, orchardEq, ironwoodEq] using rootSpecified

/-- An independently specified V6 authorization commitment has the executable
root evaluation. -/
theorem DigestSpec.canonical {hash : Interpretation} {view : Zcash.Transaction.V6.View}
    {commitment : Commitment} (specified : DigestSpec hash view commitment) :
    commitment = digest hash view := by
  obtain ⟨_, root, treeSpecified, rawSpecified⟩ := specified
  rw [treeSpecified.canonical] at rawSpecified
  cases commitment
  cases rawSpecified
  rfl

/-- The public decoder endpoint is source exact and computes this role-specific
commitment, not a TxID-shaped value. -/
theorem decodeExact_view_iff (hash : Interpretation) (cursor : Cursor)
    (commitment : Commitment) (view : Zcash.Transaction.V6.View) :
    decodeExact hash cursor = .ok (commitment, view) ↔
      Zcash.Transaction.V6.decodeExact cursor = .ok view ∧ commitment = digest hash view := by
  constructor
  · intro decoded
    cases parsed : Zcash.Transaction.V6.decodeExact cursor with
    | error error => simp [decodeExact, parsed, Except.map] at decoded
    | ok actual =>
      have same : (digest hash actual, actual) = (commitment, view) := by
        simpa [decodeExact, parsed, Except.map] using decoded
      obtain ⟨commitmentEq, viewEq⟩ := Prod.mk.inj same
      subst view
      exact ⟨rfl, commitmentEq.symm⟩
  · rintro ⟨parsed, same⟩
    subst commitment
    simp [decodeExact, parsed, Except.map]

private theorem decode_source_at_view {cursor : Cursor} {view : Zcash.Transaction.V6.View}
    (source : Zcash.Transaction.V6.ViewWireSpec cursor view
      { cursor with position := cursor.limit }) :
    Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next := by
  simpa [source.cursor_eq, source.next_eq] using source

/-- Exact decoder success has the independently specified authorization meaning. -/
theorem decodeExact_digest_spec {hash : Interpretation} {cursor : Cursor} {commitment : Commitment}
    {view : Zcash.Transaction.V6.View} (decoded : decodeExact hash cursor = .ok (commitment, view)) :
    DigestSpec hash view commitment := by
  obtain ⟨parsed, same⟩ := (decodeExact_view_iff hash cursor commitment view).mp decoded
  subst commitment
  exact digest_spec hash (decode_source_at_view
    ((Zcash.Transaction.V6.decodeExact_view_iff cursor view).mp parsed))

/-- Exact source completeness constructs the endpoint without a provider success
premise. -/
theorem decodeExact_complete {hash : Interpretation} {cursor : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view { cursor with position := cursor.limit }) :
    decodeExact hash cursor = .ok (digest hash view, view) := by
  have parsed : Zcash.Transaction.V6.decodeExact cursor = .ok view :=
    (Zcash.Transaction.V6.decodeExact_view_iff _ _).mpr wire
  simp [decodeExact, parsed, Except.map]

/-- Exact decoder success is equivalent to the independently specified V6
authorization commitment. -/
theorem decodeExact_independent_iff (hash : Interpretation) (cursor : Cursor)
    (commitment : Commitment) (view : Zcash.Transaction.V6.View) :
    decodeExact hash cursor = .ok (commitment, view) ↔
      Zcash.Transaction.V6.ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
        DigestSpec hash view commitment := by
  constructor
  · intro decoded
    obtain ⟨parsed, _⟩ := (decodeExact_view_iff hash cursor commitment view).mp decoded
    exact ⟨(Zcash.Transaction.V6.decodeExact_view_iff cursor view).mp parsed,
      decodeExact_digest_spec decoded⟩
  · rintro ⟨wire, specified⟩
    rw [specified.canonical]
    exact decodeExact_complete wire

/-- The root has exactly four raw 32-byte child results in transparent, Sapling,
Orchard, Ironwood order. -/
theorem root_parent_size (hash : Interpretation) (view : Zcash.Transaction.V6.View) :
    (Zcash.Transaction.Digest.V5.message ByteArray.empty
      [ Node.eval hash (Node.leaf .v5AuthTransparent transparentPersonalization
          (transparentScriptsMessage view))
      , Node.eval hash (Node.leaf .v6AuthSapling saplingPersonalization
          (saplingAuthorizationMessage view))
      , Node.eval hash (Node.leaf .v6AuthOrchard orchardPersonalization
          (orchardAuthorizationMessage view))
      , Node.eval hash (Node.leaf .v6AuthIronwood ironwoodPersonalization
          (ironwoodAuthorizationMessage view)) ] ByteArray.empty).size = 128 := by
  simp [Zcash.Transaction.Digest.V5.message, ByteArray.size_append,
    (Node.eval hash (Node.leaf .v5AuthTransparent transparentPersonalization
      (transparentScriptsMessage view))).property,
    (Node.eval hash (Node.leaf .v6AuthSapling saplingPersonalization
      (saplingAuthorizationMessage view))).property,
    (Node.eval hash (Node.leaf .v6AuthOrchard orchardPersonalization
      (orchardAuthorizationMessage view))).property,
    (Node.eval hash (Node.leaf .v6AuthIronwood ironwoodPersonalization
      (ironwoodAuthorizationMessage view))).property]

/-- A source-valid active Sapling bundle has an appended authorization anchor
exactly once; source validity rules out a fabricated output-only anchor. -/
theorem sapling_anchor_append_once {cursor next : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next)
    (spends : view.sapling.spends ≠ []) :
    ∃ anchor, view.sapling.anchor = some anchor ∧
      saplingAuthorizationFields view =
        view.sapling.spendProofs.map (·.extract view.bytes) ++
          view.sapling.spendAuthSigs.map (·.extract view.bytes) ++
            view.sapling.outputProofs.map (·.extract view.bytes) ++
              view.sapling.bindingSig.toList.map (·.extract view.bytes) ++ [anchor.1.toWireBytes] := by
  obtain ⟨_, front⟩ := wire.front_source
  obtain ⟨_, _, source, _, _⟩ := front.sapling_source
  have present : ∃ anchor, view.sapling.anchor = some anchor := by
    cases anchorEq : view.sapling.anchor with
    | none =>
        have empty := (Sapling.WireV5.ViewWireSpec.anchor_none_iff_spends_nil source).mp anchorEq
        exact (spends empty).elim
    | some value => exact ⟨value, rfl⟩
  obtain ⟨anchor, anchorEq⟩ := present
  refine ⟨anchor, anchorEq, ?_⟩
  simp [saplingAuthorizationFields, anchorEq, spends]

end Zcash.Transaction.AuthorizationCommitment.V6
