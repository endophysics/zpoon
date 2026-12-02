import Zcash.Transaction.AuthorizationCommitment.V5.Exec
import Zcash.Transaction.V5.ValueReadbackProofs
import Zcash.Transaction.Digest.V5.FieldsReconstruction
import Zcash.Transaction.V5.LayoutProofs
import Zcash.Transaction.SignatureDigest.V3.FinalProofs

namespace Zcash.Transaction.AuthorizationCommitment.V5

open Zcash.Encoding Zcash.Encoding.Fields Zcash.Pools
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V5
open Zcash.Transaction.SignatureDigest.V3

private abbrev InputView := Zcash.Transaction.Transparent.Wire.InputView

private theorem foldJoin (fields : List ByteArray) (acc : ByteArray) :
    fields.foldl ByteArray.fastAppend acc =
      acc ++ fields.foldr (· ++ ·) ByteArray.empty := by
  induction fields generalizing acc with
  | nil => simp
  | cons field fields ih =>
      simp only [List.foldl_cons, List.foldr_cons, ih,
        ByteArray.fastAppend_eq, ByteArray.append_assoc]

private theorem join_eq (fields : List ByteArray) :
    Fields.join fields = fields.foldr (· ++ ·) ByteArray.empty := by
  simp [Fields.join, foldJoin]

private theorem join_spec (fields : List ByteArray) :
    OrderedJoin fields (Fields.join fields) := by
  rw [join_eq]
  exact orderedJoin_foldr fields

private theorem join_unique {fields : List ByteArray} {bytes : ByteArray}
    (source : OrderedJoin fields bytes) : bytes = Fields.join fields := by
  rw [join_eq]
  exact orderedJoin_eq_foldr source

private theorem script_field_spec (bytes : ByteArray) (input : InputView)
    (bound : (input.scriptSig.extract bytes).size ≤ maxCompactSize64) :
    ScriptSigBytes bytes input (Fields.transparentScriptField bytes input.scriptSig) := by
  let script := input.scriptSig.extract bytes
  refine ⟨appendCompactSize64 ByteArray.empty script.size,
    compactSizeBytes_appendCompactSize64 _ bound, ?_⟩
  simpa [Fields.transparentScriptField, appendVarBytes, ByteArray.fastAppend_eq, script]
    using orderedJoin_foldr [appendCompactSize64 ByteArray.empty script.size, script]

private theorem script_fields_spec (bytes : ByteArray) (inputs : List InputView)
    (bounds : ∀ input ∈ inputs, (input.scriptSig.extract bytes).size ≤ maxCompactSize64) :
    ScriptSigFields bytes inputs (inputs.map fun input => Fields.transparentScriptField bytes input.scriptSig) := by
  induction inputs with
  | nil => exact .nil
  | cons input inputs ih =>
      exact .cons (script_field_spec bytes input (bounds _ (by simp)))
        (ih fun rest present => bounds rest (List.mem_cons_of_mem _ present))

private theorem script_fields_unique {bytes : ByteArray} {inputs : List InputView}
    {fields : List ByteArray} (source : ScriptSigFields bytes inputs fields) :
    fields = inputs.map (fun input => Fields.transparentScriptField bytes input.scriptSig) := by
  induction source with
  | nil => rfl
  | @cons input inputs field fields source _ ih =>
      obtain ⟨countBytes, canonical, joined⟩ := source
      have countEq := canonical.2.trans (compactSizeBytes_appendCompactSize64 _ canonical.1).2.symm
      simp only [List.map_cons, ← ih]
      congr 1
      simpa [countEq, Fields.transparentScriptField, appendVarBytes, ByteArray.fastAppend_eq]
        using orderedJoin_eq_foldr joined

private theorem script_bounds {cursor next : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec cursor view next) :
    ∀ input ∈ view.inputs, (input.scriptSig.extract view.bytes).size ≤ maxCompactSize64 := by
  intro input present
  exact wire.materialize_wellFormed.2.2.2.1 _
    (List.mem_map.mpr ⟨input, present, rfl⟩)

private theorem transparent_leaf_readback {cursor next : Cursor}
    {view : Zcash.Transaction.V5.View} (wire : Zcash.Transaction.V5.ViewWireSpec cursor view next) :
    TransparentScriptsMessage view (Fields.transparentScriptsMessage view) :=
  ⟨_, script_fields_spec view.bytes view.inputs (script_bounds wire), join_spec _⟩

/-- A.2 retains the ordered physical groups, not per-spend proof/signature pairs. -/
theorem sapling_leaf_readback (view : Zcash.Transaction.V5.View) :
    SaplingAuthorizationMessage view (Fields.saplingAuthorizationMessage view) :=
  join_spec _

/-- A.3 uses only the original proof payload and ordered authorization signatures. -/
theorem orchard_leaf_readback (view : Zcash.Transaction.V5.View) :
    OrchardAuthorizationMessage view (Fields.orchardAuthorizationMessage view) := by
  cases tail : view.orchard.tail <;>
    simpa [OrchardAuthorizationMessage, Fields.orchardAuthorizationMessage,
      Fields.orchardAuthorizationFields, tail] using join_spec (Fields.orchardAuthorizationFields view)

/-- The executable node has the independent A.1/A.2/A.3 source relation. -/
theorem tree_refines {cursor next : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec cursor view next) : TreeSpec view (tree view) :=
  ⟨_, _, _, transparent_leaf_readback wire, sapling_leaf_readback view,
    orchard_leaf_readback view, rfl⟩

/-- The source-message relation determines every named tree role and order. -/
theorem TreeSpec.unique {view : Zcash.Transaction.V5.View} {root : Node}
    (specified : TreeSpec view root) : root = tree view := by
  obtain ⟨transparent, sapling, orchard, ⟨fields, framed, ordered⟩, saplingSpec, orchardSpec, rootSpec⟩ :=
    specified
  have transEq : transparent = Fields.transparentScriptsMessage view := by
    simpa only [Fields.transparentScriptsMessage, Fields.transparentScriptFields,
      script_fields_unique framed] using join_unique ordered
  have saplingEq : sapling = Fields.saplingAuthorizationMessage view := join_unique saplingSpec
  have orchardEq : orchard = Fields.orchardAuthorizationMessage view := by
    exact join_unique (fields := Fields.orchardAuthorizationFields view) (by
      cases tail : view.orchard.tail <;>
        simpa [OrchardAuthorizationMessage, Fields.orchardAuthorizationFields, tail] using orchardSpec)
  simpa [tree, transEq, saplingEq, orchardEq] using rootSpec

/-- Executable evaluation refines the source-bound authorization commitment. -/
theorem digest_refines (hash : Interpretation) {cursor next : Cursor}
    {view : Zcash.Transaction.V5.View} (wire : Zcash.Transaction.V5.ViewWireSpec cursor view next) :
    Spec hash cursor next view (digest hash view) :=
  ⟨wire, tree view, tree_refines wire, rfl⟩

/-- Any independently specified result is the executable commitment. -/
theorem spec_refines (hash : Interpretation) {cursor next : Cursor}
    {view : Zcash.Transaction.V5.View} {commitment : Commitment}
    (_wire : Zcash.Transaction.V5.ViewWireSpec cursor view next)
    (specified : Spec hash cursor next view commitment) : commitment = digest hash view := by
  obtain ⟨_, root, treeSpecified, rawSpecified⟩ := specified
  have rootEq : root = tree view := TreeSpec.unique treeSpecified
  cases commitment with
  | mk raw =>
    rw [rootEq] at rawSpecified
    cases rawSpecified
    rfl

/-- The independent relation and executable commitment are equivalent on an
actual V5 source interval. -/
theorem digest_spec_iff (hash : Interpretation) {cursor next : Cursor}
    {view : Zcash.Transaction.V5.View} {commitment : Commitment}
    (wire : Zcash.Transaction.V5.ViewWireSpec cursor view next) :
    Spec hash cursor next view commitment ↔ commitment = digest hash view := by
  constructor
  · exact spec_refines hash wire
  · intro same
    subst commitment
    exact digest_refines hash wire

/-- Exact V5 decoding composes with the authorization construction without
losing the original interval. -/
theorem decodeExact_refines (hash : Interpretation) {cursor : Cursor}
    {view : Zcash.Transaction.V5.View}
    (decoded : Zcash.Transaction.V5.decodeExact cursor = .ok view) :
    Spec hash cursor { cursor with position := cursor.limit } view (digest hash view) :=
  digest_refines hash ((Zcash.Transaction.V5.decodeExact_view_iff cursor view).mp decoded)

/-- A valid exact V5 source produces the exact paired endpoint result. -/
theorem decodeExact_of_source (hash : Interpretation) {cursor : Cursor}
    {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec cursor view
      { cursor with position := cursor.limit }) :
    decodeExact hash cursor = .ok (digest hash view, view) := by
  unfold decodeExact
  rw [(Zcash.Transaction.V5.decodeExact_view_iff cursor view).mpr wire]
  rfl

/-- Public exact-endpoint characterization: a result is returned exactly for an
exact V5 source, and its commitment is the source-derived executable result. -/
theorem decodeExact_spec_iff (hash : Interpretation) (cursor : Cursor)
    (commitment : Commitment) (view : Zcash.Transaction.V5.View) :
    decodeExact hash cursor = .ok (commitment, view) ↔
      Zcash.Transaction.V5.ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
        commitment = digest hash view := by
  constructor
  · intro result
    change (fun decoded => (digest hash decoded, decoded)) <$>
      Zcash.Transaction.V5.decodeExact cursor = .ok (commitment, view) at result
    cases decoded : Zcash.Transaction.V5.decodeExact cursor with
    | error error =>
      rw [decoded] at result
      cases result
    | ok parsed =>
      rw [decoded] at result
      change Except.ok (digest hash parsed, parsed) =
        Except.ok (commitment, view) at result
      have pair : (digest hash parsed, parsed) = (commitment, view) := Except.ok.inj result
      have viewEq : parsed = view := congrArg Prod.snd pair
      have commitmentEq : digest hash parsed = commitment := congrArg Prod.fst pair
      subst view
      refine ⟨(Zcash.Transaction.V5.decodeExact_view_iff cursor parsed).mp decoded, ?_⟩
      exact commitmentEq.symm
  · rintro ⟨wire, same⟩
    subst commitment
    exact decodeExact_of_source hash wire

/-- The exact endpoint and independent authorization relation coincide in both directions. -/
theorem decodeExact_independent_iff (hash : Interpretation) (cursor : Cursor)
    (commitment : Commitment) (view : Zcash.Transaction.V5.View) :
    decodeExact hash cursor = .ok (commitment, view) ↔
      Spec hash cursor { cursor with position := cursor.limit } view commitment := by
  constructor
  · intro observed
    obtain ⟨wire, same⟩ := (decodeExact_spec_iff hash cursor commitment view).mp observed
    exact (digest_spec_iff hash wire).mpr same
  · intro source
    exact (decodeExact_spec_iff hash cursor commitment view).mpr
      ⟨source.1, (digest_spec_iff hash source.1).mp source⟩

/-- The concatenation used by the three authorization leaves has the exact sum
of its named field-encoding widths. -/
theorem fields_join_size (fields : List ByteArray) :
    (Fields.join fields).size = (fields.map ByteArray.size).sum := by
  rw [join_eq]
  induction fields with
  | nil => rfl
  | cons field fields induction =>
      simp [ByteArray.size_append, induction]

/-- A transparent script field includes precisely its canonical CompactSize
length and its original script bytes. -/
theorem transparent_script_field_size (bytes : ByteArray) (script : Span) :
    (Fields.transparentScriptField bytes script).size =
      compactSizeWidth (script.extract bytes).size + (script.extract bytes).size := by
  simpa [Fields.transparentScriptField] using appendVarBytes_size ByteArray.empty (script.extract bytes)

/-- The A.1 leaf length is the sum of its source script field encodings. -/
theorem transparent_leaf_size (view : Zcash.Transaction.V5.View) :
    (Fields.transparentScriptsMessage view).size =
      (Fields.transparentScriptFields view |>.map ByteArray.size).sum :=
  fields_join_size _

/-- In a valid original transaction, the script field hashed in A.1 is
exactly the physical interval after the original outpoint and before sequence. -/
theorem transparent_script_original {cursor next : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec cursor view next) {index : Nat} {input : InputView}
    (selected : view.inputs[index]? = some input) :
    ∃ before after : Cursor,
      VarBytesSpec before input.scriptSig after ∧ before.bytes = view.bytes ∧
      Fields.transparentScriptField view.bytes input.scriptSig =
        view.bytes.extract before.position after.position := by
  obtain ⟨first, last, source, backing, _, _⟩ := wire.transparent_input_at selected
  obtain ⟨afterHash, before, after, ⟨_, hashRead, _⟩, ⟨_, indexRead, _⟩, script, _⟩ := source
  have bytesEq : before.bytes = view.bytes :=
    indexRead.1.bytes_eq.trans (hashRead.1.bytes_eq.trans (backing.trans (congrArg Cursor.bytes wire.1).symm))
  refine ⟨before, after, script, bytesEq, ?_⟩
  simpa [Fields.transparentScriptField, bytesEq] using appendVarBytes_extract_of_spec ByteArray.empty script

/-- The A.2 leaf has the exact sum of its separately ordered proof and
signature field encodings. -/
theorem sapling_leaf_size (view : Zcash.Transaction.V5.View) :
    (Fields.saplingAuthorizationMessage view).size =
      (Fields.saplingAuthorizationFields view |>.map ByteArray.size).sum :=
  fields_join_size _

/-- The A.3 leaf has the exact sum of its opaque proof payload, action
signatures, and binding signature. -/
theorem orchard_leaf_size (view : Zcash.Transaction.V5.View) :
    (Fields.orchardAuthorizationMessage view).size =
      (Fields.orchardAuthorizationFields view |>.map ByteArray.size).sum :=
  fields_join_size _

/-- A.2's source readback preserves all proofs before all spend signatures,
then output proofs and the binding signature. -/
theorem sapling_payload_readback (view : Zcash.Transaction.V5.View) :
    Fields.saplingAuthorizationMessage view =
      Fields.join
        (view.sapling.spendProofs.map (·.extract view.bytes) ++
          view.sapling.spendAuthSigs.map (·.extract view.bytes) ++
            view.sapling.outputProofs.map (·.extract view.bytes) ++
              view.sapling.bindingSig.toList.map (·.extract view.bytes)) := rfl

/-- A.3 reads the one original aggregate-proof span directly: its separate
CompactSize span and raw flag byte are absent from the authorization message. -/
theorem orchard_payload_readback {view : Zcash.Transaction.V5.View}
    {tail : Orchard.WireV5.Tail.View} (present : view.orchard.tail = some tail) :
    Fields.orchardAuthorizationMessage view =
      Fields.join
        (tail.proof.extract view.bytes ::
          tail.actionSigs.map (·.extract view.bytes) ++ [tail.bindingSig.extract view.bytes]) := by
  simp [Fields.orchardAuthorizationMessage, Fields.orchardAuthorizationFields, present]

/-- Every successful V5 source traversal supplies the three exact authorization
leaf-message relations directly from its retained original fields. -/
theorem source_leaf_readback {cursor next : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec cursor view next) :
    TransparentScriptsMessage view (Fields.transparentScriptsMessage view) ∧
      SaplingAuthorizationMessage view (Fields.saplingAuthorizationMessage view) ∧
        OrchardAuthorizationMessage view (Fields.orchardAuthorizationMessage view) :=
  ⟨transparent_leaf_readback wire, sapling_leaf_readback view, orchard_leaf_readback view⟩

/-- The exact source projects to the two disjoint selected-field payloads. -/
theorem source_projection {cursor next : Cursor} {view : Zcash.Transaction.V5.View}
    (_wire : Zcash.Transaction.V5.ViewWireSpec cursor view next) :
    Fields.Projection view (Fields.effectPayload view) (Fields.authorizationPayload view) :=
  ⟨rfl, rfl⟩

/-- Selected effect and authorization fields reconstruct the materialized V5
value for every valid original source traversal. -/
theorem source_projection_reconstruct {cursor next : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec cursor view next) :
    Fields.reconstruct (Fields.effectPayload view) (Fields.authorizationPayload view) =
      some view.materialize :=
  Fields.reconstruct_projected wire

/-- Canonical re-encoding of the reconstructed fields is the exact original
transaction interval, composed with `V5.ViewWireSpec.encode_original`. -/
theorem source_projection_encode_original {cursor next : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec cursor view next) :
    Fields.reconstructEncoded (Fields.effectPayload view) (Fields.authorizationPayload view) =
      some (view.span.extract view.bytes) :=
  Fields.reconstructEncoded_original wire

private theorem transparent_payload (view : Zcash.Transaction.V5.View) :
    Fields.transparentScriptFields view =
      (Fields.authorizationPayload view).transparent.scriptSigs.map (appendVarBytes ByteArray.empty) := by
  simp [Fields.transparentScriptFields, Fields.authorizationPayload, Fields.transparentScriptField, List.map_map,
    Function.comp_def]

private theorem sapling_payload (view : Zcash.Transaction.V5.View) :
    Fields.saplingAuthorizationFields view =
      let payload := (Fields.authorizationPayload view).sapling
      payload.spendProofs ++ payload.spendAuthSigs ++ payload.outputProofs ++ payload.bindingSig.toList := by
  cases binding : view.sapling.bindingSig <;>
    simp [Fields.saplingAuthorizationFields, Fields.authorizationPayload, binding]

private def orchardFields : Option Fields.OrchardAuthorizationPayload → List ByteArray
  | none => []
  | some present => present.proof :: present.actionSigs ++ [present.bindingSig]

private theorem orchard_payload (view : Zcash.Transaction.V5.View) :
    Fields.orchardAuthorizationFields view = orchardFields (Fields.authorizationPayload view).orchard := by
  cases tail : view.orchard.tail <;>
    simp [Fields.orchardAuthorizationFields, Fields.authorizationPayload, orchardFields, tail]

/-- Effect-only changes, including changes in source coordinates, do not change
the authorization tree when the branch personalization and original selected
authorization bytes are fixed. No injectivity of BLAKE2b is assumed. -/
theorem tree_eq_of_authorizationPayload {left right : Zcash.Transaction.V5.View}
    (branch : left.branchId = right.branchId)
    (same : Fields.authorizationPayload left = Fields.authorizationPayload right) :
    tree left = tree right := by
  simp only [tree, Fields.transparentScriptsMessage, Fields.saplingAuthorizationMessage,
    Fields.orchardAuthorizationMessage, transparent_payload, sapling_payload, orchard_payload, branch, same]

theorem digest_eq_of_authorizationPayload (hash : Interpretation) {left right : Zcash.Transaction.V5.View}
    (branch : left.branchId = right.branchId)
    (same : Fields.authorizationPayload left = Fields.authorizationPayload right) :
    digest hash left = digest hash right := by
  simp only [digest, tree_eq_of_authorizationPayload branch same]

/-- Every authorization root has three 32-byte child digests in transparent,
Sapling, Orchard order, hence a 96-byte root preimage. -/
theorem root_parent_size (hash : Interpretation) (view : Zcash.Transaction.V5.View) :
    (message ByteArray.empty
      [ Node.eval hash (Node.leaf .v5AuthTransparent transparentPersonalization
          (Fields.transparentScriptsMessage view))
      , Node.eval hash (Node.leaf .v5AuthSapling saplingPersonalization
          (Fields.saplingAuthorizationMessage view))
      , Node.eval hash (Node.leaf .v5AuthOrchard orchardPersonalization
          (Fields.orchardAuthorizationMessage view)) ]
      ByteArray.empty).size = 96 := by
  simp only [message, List.foldl_cons, List.foldl_nil, ByteArray.append_empty,
    ByteArray.size_append, ByteArray.size_empty]
  have transparentSize :=
    (Node.eval hash (Node.leaf .v5AuthTransparent transparentPersonalization
      (Fields.transparentScriptsMessage view))).property
  have saplingSize :=
    (Node.eval hash (Node.leaf .v5AuthSapling saplingPersonalization
      (Fields.saplingAuthorizationMessage view))).property
  have orchardSize :=
    (Node.eval hash (Node.leaf .v5AuthOrchard orchardPersonalization
      (Fields.orchardAuthorizationMessage view))).property
  omega

end Zcash.Transaction.AuthorizationCommitment.V5
