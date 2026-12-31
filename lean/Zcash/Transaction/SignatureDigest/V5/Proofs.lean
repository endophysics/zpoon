module
import all Init.Data.String.Defs

public import Zcash.Transaction.Digest.V5.EffectsProofs
public import Zcash.Transaction.Digest.V5.EffectsUniqueProofs
public import Zcash.Transaction.SignatureDigest.V5.Exec
public import Zcash.Transaction.SignatureDigest.V3.FinalProofs
public import Zcash.Transaction.V5.Proofs

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V5

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V5
open Zcash.Transaction.SignatureDigest.V3

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

private theorem foldl_fields {α : Type} (write : ByteArray → α → ByteArray)
    (appendField : ∀ out item, write out item = out ++ write ByteArray.empty item)
    (items : List α) (out : ByteArray) :
    items.foldl write out = out ++
      (items.map (write ByteArray.empty)).foldr (· ++ ·) ByteArray.empty := by
  induction items generalizing out with
  | nil => simp
  | cons item items ih =>
      simp only [List.foldl_cons, List.map_cons, List.foldr_cons]
      rw [ih, appendField out item, ByteArray.append_assoc]

private theorem amountFields_map {outputs : List SpentOutput} {fields : List ByteArray}
    (source : AmountFields outputs fields)
    (bounds : ∀ output ∈ outputs, I64InRange output.value) :
    fields = outputs.map (fun output => appendI64 ByteArray.empty output.value) := by
  induction source with
  | nil => rfl
  | @cons output outputs bytes fields value rest ih =>
      have byteEq := value.2.trans
        (i64Bytes_appendI64 output.value (bounds output (by simp))).2.symm
      simp only [List.map_cons, byteEq, ih (fun other member =>
        bounds other (List.mem_cons_of_mem _ member))]

private theorem map_amountFields (outputs : List SpentOutput)
    (bounds : ∀ output ∈ outputs, I64InRange output.value) :
    AmountFields outputs (outputs.map fun output => appendI64 ByteArray.empty output.value) := by
  induction outputs with
  | nil => exact .nil
  | cons output outputs ih =>
      exact .cons (i64Bytes_appendI64 output.value (bounds output (by simp)))
        (ih fun other member => bounds other (List.mem_cons_of_mem _ member))

/-- Every checked raw previous-output vector reads back to exactly the signed
i64 amount preimage in its supplied input order. -/
theorem amountsMessage_eq_iff (outputs : List SpentOutput)
    (bounds : ∀ output ∈ outputs, I64InRange output.value) (bytes : ByteArray) :
    AmountsMessage outputs bytes ↔ bytes = amountsMessage outputs := by
  have encoded := foldl_fields (fun out (output : SpentOutput) => appendI64 out output.value)
    (fun out output => appendI64_prefix out output.value) outputs ByteArray.empty
  simp only [ByteArray.empty_append] at encoded
  change amountsMessage outputs = _ at encoded
  constructor
  · rintro ⟨fields, source, ordered⟩
    rw [orderedJoin_eq_foldr ordered, amountFields_map source bounds, encoded]
  · rintro rfl
    rw [encoded]
    exact ⟨_, map_amountFields outputs bounds, orderedJoin_foldr _⟩

private theorem scriptPubKeyFields_map {outputs : List SpentOutput} {fields : List ByteArray}
    (source : ScriptPubKeyFields outputs fields)
    (bounds : ∀ output ∈ outputs, output.scriptPubKey.size ≤ maxCompactSize64) :
    fields = outputs.map (fun output => appendVarBytes ByteArray.empty output.scriptPubKey) := by
  induction source with
  | nil => rfl
  | @cons output outputs bytes fields scriptLength length bytesEq rest ih =>
      have lengthEq := length.2.trans
        (compactSizeBytes_appendCompactSize64 output.scriptPubKey.size
          (bounds output (by simp))).2.symm
      have fieldEq : bytes = appendVarBytes ByteArray.empty output.scriptPubKey := by
        rw [bytesEq, lengthEq]
        simp [appendVarBytes, ByteArray.fastAppend_eq]
      simp only [List.map_cons, fieldEq, ih (fun other member =>
        bounds other (List.mem_cons_of_mem _ member))]

private theorem map_scriptPubKeyFields (outputs : List SpentOutput)
    (bounds : ∀ output ∈ outputs, output.scriptPubKey.size ≤ maxCompactSize64) :
    ScriptPubKeyFields outputs
      (outputs.map fun output => appendVarBytes ByteArray.empty output.scriptPubKey) := by
  induction outputs with
  | nil => exact .nil
  | cons output outputs ih =>
      exact .cons (appendCompactSize64 ByteArray.empty output.scriptPubKey.size)
        (compactSizeBytes_appendCompactSize64 output.scriptPubKey.size (bounds output (by simp)))
        (by simp [appendVarBytes, ByteArray.fastAppend_eq])
        (ih fun other member => bounds other (List.mem_cons_of_mem _ member))

/-- Every checked raw previous-output vector reads back to exactly the framed
outer-script preimage in its supplied input order. -/
theorem scriptPubKeysMessage_eq_iff (outputs : List SpentOutput)
    (bounds : ∀ output ∈ outputs, output.scriptPubKey.size ≤ maxCompactSize64) (bytes : ByteArray) :
    ScriptPubKeysMessage outputs bytes ↔ bytes = scriptPubKeysMessage outputs := by
  have encoded := foldl_fields (fun out (output : SpentOutput) =>
    appendVarBytes out output.scriptPubKey)
    (fun out output => appendVarBytes_prefix out output.scriptPubKey) outputs ByteArray.empty
  simp only [ByteArray.empty_append] at encoded
  change scriptPubKeysMessage outputs = _ at encoded
  constructor
  · rintro ⟨fields, source, ordered⟩
    rw [orderedJoin_eq_foldr ordered, scriptPubKeyFields_map source bounds, encoded]
  · rintro rfl
    rw [encoded]
    exact ⟨_, map_scriptPubKeyFields outputs bounds, orderedJoin_foldr _⟩

private def selectedInputFields (input : Zcash.Transaction.Transparent.Wire.InputView)
    (output : SpentOutput) : List ByteArray :=
  [appendOutPoint ByteArray.empty input.previousOutput,
    appendI64 ByteArray.empty output.value,
    appendCompactSize64 ByteArray.empty output.scriptPubKey.size,
    output.scriptPubKey,
    appendUInt32 ByteArray.empty input.sequence]

private theorem selectedInput_fields (input : Zcash.Transaction.Transparent.Wire.InputView)
    (output : SpentOutput) :
    appendUInt32
      (appendVarBytes (appendI64 (appendOutPoint ByteArray.empty input.previousOutput) output.value)
        output.scriptPubKey)
      input.sequence =
      (selectedInputFields input output).foldr (· ++ ·) ByteArray.empty := by
  rw [appendUInt32_prefix, appendVarBytes_prefix, appendI64_prefix]
  simp only [selectedInputFields, appendVarBytes, ByteArray.fastAppend_eq, List.foldr_cons,
    List.foldr_nil, ByteArray.append_empty, ByteArray.append_assoc]

private theorem appendOutPoint_source_v5 (point : Zcash.Types.OutPoint) :
    OutPointBytes point (appendOutPoint ByteArray.empty point) := by
  simpa [appendOutPoint, Zcash.Transaction.SignatureDigest.V3.appendOutPoint] using
    Zcash.Transaction.SignatureDigest.V3.appendOutPoint_source point

/-- The selected message relation is both complete and unique for its original
input/context ordinal. -/
theorem selectedInputMessage_iff {view : Zcash.Transaction.V5.View} {context : Context}
    {index : Nat} {input : Zcash.Transaction.Transparent.Wire.InputView} {output : SpentOutput}
    (inputAt : view.inputs[index]? = some input)
    (outputAt : context.previousOutputs[index]? = some output)
    (valueBound : I64InRange output.value)
    (scriptBound : output.scriptPubKey.size ≤ maxCompactSize64) (bytes : ByteArray) :
    SelectedInputMessage view context index bytes ↔
      bytes = appendUInt32
        (appendVarBytes (appendI64 (appendOutPoint ByteArray.empty input.previousOutput) output.value)
          output.scriptPubKey)
        input.sequence := by
  simp only [SelectedInputMessage, inputAt, outputAt]
  constructor
  · rintro ⟨outpoint, value, scriptLength, sequence, pointSource, valueSource, lengthSource,
      sequenceSource, joined⟩
    rw [orderedJoin_eq_foldr joined,
      Zcash.Transaction.SignatureDigest.V3.outPointBytes_eq_appendOutPoint pointSource,
      valueSource.2.trans (i64Bytes_appendI64 output.value valueBound).2.symm,
      lengthSource.2.trans
        (compactSizeBytes_appendCompactSize64 output.scriptPubKey.size scriptBound).2.symm,
      sequenceSource.2.trans (uint32Bytes_appendUInt32 input.sequence).2.symm,
      selectedInput_fields]
    simp [selectedInputFields, appendOutPoint, Zcash.Transaction.SignatureDigest.V3.appendOutPoint,
      Zcash.Types.Hash32.appendWireBytes_eq]
  · rintro rfl
    refine ⟨appendOutPoint ByteArray.empty input.previousOutput,
      appendI64 ByteArray.empty output.value,
      appendCompactSize64 ByteArray.empty output.scriptPubKey.size,
      appendUInt32 ByteArray.empty input.sequence, appendOutPoint_source_v5 input.previousOutput,
      i64Bytes_appendI64 output.value valueBound,
      compactSizeBytes_appendCompactSize64 output.scriptPubKey.size scriptBound,
      uint32Bytes_appendUInt32 input.sequence, ?_⟩
    rw [selectedInput_fields]
    exact orderedJoin_foldr _


/-- The runtime guard accepts precisely the six ZIP 244 transparent tag values;
it cannot first narrow an arbitrary `Int` to `UInt8`. -/
theorem checkHashType_iff (hashType : Int) :
    checkHashType hashType = .ok () ↔ LegalHashType hashType := by
  simp [checkHashType]

/-- The complete supplied vector is checked in order, even when a later mode
will use only its selected entry. -/
theorem checkPreviousOutputs_iff (outputs : List SpentOutput) :
    checkPreviousOutputs outputs = .ok () ↔
      ∀ output ∈ outputs, I64InRange output.value ∧ output.scriptPubKey.size ≤ maxCompactSize64 := by
  induction outputs with
  | nil => simp [checkPreviousOutputs]
  | cons output outputs ih =>
      by_cases value : I64InRange output.value <;>
        by_cases script : output.scriptPubKey.size ≤ maxCompactSize64 <;>
        simp [checkPreviousOutputs, value, script, ih]

/-- The complete-vector guard succeeds whenever its cardinality and every raw
output representation are supplied explicitly. -/
theorem checkOrdinaryContext_of_valid (view : Zcash.Transaction.V5.View) (context : Context)
    (lengths : context.previousOutputs.length = view.inputs.length)
    (outputs : ∀ output ∈ context.previousOutputs,
      I64InRange output.value ∧ output.scriptPubKey.size ≤ maxCompactSize64) :
    checkOrdinaryContext view context = .ok () := by
  simp [checkOrdinaryContext, lengths, (checkPreviousOutputs_iff _).mpr outputs]

/-- The complete-vector guard has exactly the declared length and raw-field
domain as its successful cases. -/
theorem checkOrdinaryContext_iff (view : Zcash.Transaction.V5.View) (context : Context) :
    checkOrdinaryContext view context = .ok () ↔
      context.previousOutputs.length = view.inputs.length ∧
        ∀ output ∈ context.previousOutputs,
          I64InRange output.value ∧ output.scriptPubKey.size ≤ maxCompactSize64 := by
  by_cases lengths : context.previousOutputs.length = view.inputs.length <;>
    simp [checkOrdinaryContext, lengths, checkPreviousOutputs_iff]

/-- Every independently valid raw context reaches the tree constructor.  This
is the constructive direction needed for completeness; invalid contexts retain
their named executable refusal in `checkContext`. -/
theorem checkContext_of_valid (view : Zcash.Transaction.V5.View) (context : Context)
    (valid : ContextValid view context) : checkContext view context = .ok () := by
  cases target : context.target with
  | shielded =>
      by_cases coinbase : isCoinbase view = true
      · have empty : context.previousOutputs = [] := by
          simpa [ContextValid, target, coinbase] using valid
        simp [checkContext, target, coinbase, empty]
      · obtain ⟨lengths, outputs⟩ : context.previousOutputs.length = view.inputs.length ∧
          ∀ output ∈ context.previousOutputs,
            I64InRange output.value ∧ output.scriptPubKey.size ≤ maxCompactSize64 := by
          simpa [ContextValid, target, coinbase] using valid
        have ordinary := checkOrdinaryContext_of_valid view context lengths outputs
        simp [checkContext, target, coinbase, ordinary]
  | transparent index hashType =>
      obtain ⟨coinbase, empty, inside, legal, lengths, outputs, selectedOutput⟩ :
          isCoinbase view = false ∧ view.inputs.isEmpty = false ∧ index < view.inputs.length ∧
            LegalHashType hashType ∧ context.previousOutputs.length = view.inputs.length ∧
            (∀ output ∈ context.previousOutputs,
              I64InRange output.value ∧ output.scriptPubKey.size ≤ maxCompactSize64) ∧
            (SingleMode hashType → index < view.outputs.length) := by
        simpa [ContextValid, target] using valid
      have hashChecked := (checkHashType_iff hashType).mpr legal
      have ordinary := checkOrdinaryContext_of_valid view context lengths outputs
      by_cases single : SingleMode hashType
      · have output := selectedOutput single
        simp [checkContext, target, coinbase, empty, inside, hashChecked, ordinary, single, output]
      · simp [checkContext, target, coinbase, empty, inside, hashChecked, ordinary, single]


/-- A valid context always produces a finite pure tree.  This is constructive
completeness for the local tree constructor, independent of any BLAKE2b
provider or source decoder success. -/
theorem tree_complete {view : Zcash.Transaction.V5.View} {context : Context}
    (valid : ContextValid view context) :
    ∃ node, tree view context = .ok node := by
  have checked := checkContext_of_valid view context valid
  cases special : (isCoinbase view || view.inputs.isEmpty) with
  | true =>
      refine ⟨signatureRoot view (transparentNode view), ?_⟩
      simp [tree, checked, transparentSignatureNode, special, signatureRoot]
  | false =>
      cases target : context.target with
      | shielded =>
          let transparent := Node.parent .v5TransparentSignature (domain "ZTxIdTranspaHash")
            [prevoutsNode view.inputs,
              Node.leaf .v5Amounts (domain "ZTxTrAmountsHash") (amountsMessage context.previousOutputs),
              Node.leaf .v5ScriptPubKeys (domain "ZTxTrScriptsHash")
                (scriptPubKeysMessage context.previousOutputs),
              sequenceNode view.inputs,
              outputsNode view.bytes view.outputs,
              Node.leaf .v5SelectedInput (domain "Zcash___TxInHash") ByteArray.empty]
            (leading := hashTypePrefix 0x01)
          refine ⟨signatureRoot view transparent, ?_⟩
          simp [tree, checked, transparentSignatureNode, special,
            ordinaryTransparentSignatureNode, emptyNode, target, transparent, signatureRoot]
      | transparent index hashType =>
          have fields : isCoinbase view = false ∧ view.inputs.isEmpty = false ∧
              index < view.inputs.length ∧ LegalHashType hashType ∧
              context.previousOutputs.length = view.inputs.length ∧
              (∀ output ∈ context.previousOutputs,
                I64InRange output.value ∧ output.scriptPubKey.size ≤ maxCompactSize64) ∧
              (SingleMode hashType → index < view.outputs.length) := by
            simpa [ContextValid, target] using valid
          obtain ⟨_, _, inside, _, lengths, _, _⟩ := fields
          cases inputFound : view.inputs[index]? with
          | none =>
              exact (Nat.not_lt_of_ge (List.getElem?_eq_none_iff.mp inputFound) inside).elim
          | some input =>
              have outputInside : index < context.previousOutputs.length := by
                rw [lengths]
                exact inside
              cases outputFound : context.previousOutputs[index]? with
              | none =>
                  exact (Nat.not_lt_of_ge (List.getElem?_eq_none_iff.mp outputFound)
                    outputInside).elim
              | some output =>
                  let selected := Node.leaf .v5SelectedInput (domain "Zcash___TxInHash")
                    (appendUInt32
                      (appendVarBytes (appendI64 (appendOutPoint ByteArray.empty input.previousOutput)
                        output.value) output.scriptPubKey)
                      input.sequence)
                  let transparent := Node.parent .v5TransparentSignature (domain "ZTxIdTranspaHash")
                    [prevoutsSignatureNode view hashType,
                      amountsSignatureNode context hashType,
                      scriptsSignatureNode context hashType,
                      sequencesSignatureNode view hashType,
                      outputsSignatureNode view index hashType,
                      selected]
                    (leading := hashTypePrefix hashType)
                  refine ⟨signatureRoot view transparent, ?_⟩
                  simp [tree, checked, transparentSignatureNode, special,
                    ordinaryTransparentSignatureNode, selectedInputNode, selectedInputMessage,
                    target, inputFound, outputFound, selected, transparent, signatureRoot,
                    show ∀ n, ByteArray.emptyWithCapacity n = ByteArray.empty from fun _ => rfl]

/-- A valid source/context pair yields a digest under every ideal BLAKE2b
interpretation; no primitive reply or decoder success is assumed. -/
theorem digest_complete (hash : Interpretation) {view : Zcash.Transaction.V5.View}
    {context : Context} (valid : ContextValid view context) :
    ∃ signature, digest hash view context = .ok signature := by
  obtain ⟨node, constructed⟩ := tree_complete valid
  exact ⟨⟨Node.eval hash node⟩, by simp [digest, constructed]⟩


/-- Refinement of the checked root once the shared effect components and the
mode-selected transparent child have been read back to their independent source
relations.  The two premises are deliberately visible: neither a primitive
provider nor a manually constructed view can manufacture original-byte facts. -/
theorem tree_refines {view : Zcash.Transaction.V5.View} {context : Context}
    {transparent : Node} (valid : ContextValid view context)
    (components : ComponentsSpec view (headerNode view) (transparentNode view)
      (saplingNode view) (orchardNode view))
    (transparentSource : TransparentSignatureTree view context (transparentNode view) transparent)
    (constructed : transparentSignatureNode view context = .ok transparent) :
    tree view context = .ok (signatureRoot view transparent) ∧
      TreeSpec view context (signatureRoot view transparent) := by
  have checked := checkContext_of_valid view context valid
  constructor
  · simp [tree, checked, constructed]
  · exact ⟨headerNode view, transparentNode view, saplingNode view, orchardNode view, transparent,
      components, transparentSource, rfl⟩

/-- Pure digest refinement from a source-derived effect tree and a source-derived
mode-selected transparent child.  BLAKE2b remains the explicit supplied
interpretation. -/
theorem digest_refines (hash : Interpretation) {view : Zcash.Transaction.V5.View}
    {context : Context} {transparent : Node} (valid : ContextValid view context)
    (components : ComponentsSpec view (headerNode view) (transparentNode view)
      (saplingNode view) (orchardNode view))
    (transparentSource : TransparentSignatureTree view context (transparentNode view) transparent)
    (constructed : transparentSignatureNode view context = .ok transparent) :
    digest hash view context = .ok ⟨Node.eval hash (signatureRoot view transparent)⟩ ∧
      DigestSpec hash view context ⟨Node.eval hash (signatureRoot view transparent)⟩ := by
  obtain ⟨treeOk, source⟩ := tree_refines valid components transparentSource constructed
  constructor
  · simp [digest, treeOk]
  · exact ⟨components.1, valid, signatureRoot view transparent, source, rfl⟩

/-- Exact V5 source bytes determine the four independent effect branches; only
the independently described selected signing branch remains as a local premise. -/
theorem digest_refines_exact_source (hash : Interpretation)
    {view : Zcash.Transaction.V5.View} {context : Context} {transparent : Node}
    (wire : Zcash.Transaction.V5.ViewWireSpec view.cursor view view.next)
    (valid : ContextValid view context)
    (transparentSource : TransparentSignatureTree view context (transparentNode view) transparent)
    (constructed : transparentSignatureNode view context = .ok transparent) :
    digest hash view context = .ok ⟨Node.eval hash (signatureRoot view transparent)⟩ ∧
      DigestSpec hash view context ⟨Node.eval hash (signatureRoot view transparent)⟩ :=
  digest_refines hash valid (components_spec_of_exact_source wire) transparentSource constructed

/-- Exact independent component relations canonically fix the four effect
children of a source signature tree. -/
theorem TreeSpec.effect_canonical {view : Zcash.Transaction.V5.View} {context : Context}
    {node : Node} (source : TreeSpec view context node) :
    ∃ transparent, TransparentSignatureTree view context (transparentNode view) transparent ∧
      node = signatureRoot view transparent := by
  obtain ⟨header, effectTransparent, sapling, orchard, transparent, components,
    transparentSource, root⟩ := source
  obtain ⟨headerEq, transparentEq, saplingEq, orchardEq⟩ := components.canonical
  subst header
  subst effectTransparent
  subst sapling
  subst orchard
  exact ⟨transparent, transparentSource, root⟩


/-- Successful exact execution retains the source view returned by the bounded
V5 decoder, rather than a materialized or caller-invented transaction. -/
theorem decodeExact_source {hash : Interpretation} {cursor : Cursor} {context : Context}
    {signature : Signature} {view : Zcash.Transaction.V5.View}
    (computed : decodeExact hash cursor context = .ok (signature, view)) :
    Zcash.Transaction.V5.ViewWireSpec cursor view { cursor with position := cursor.limit } := by
  cases decoded : Zcash.Transaction.V5.decodeExact cursor with
  | error error => simp [decodeExact, decoded] at computed
  | ok actual =>
      cases signed : digest hash actual context with
      | error error => simp [decodeExact, decoded, signed] at computed
      | ok result =>
          have same : result = signature ∧ actual = view := by
            simpa [decodeExact, decoded, signed] using computed
          obtain ⟨_, viewEq⟩ := same
          subst view
          exact (Zcash.Transaction.V5.decodeExact_view_iff cursor actual).mp decoded

/-- The effect components and mode-selected transparent child that must remain
fixed when treating a change as authorization-only.  These are explicit
hypotheses, not a claim that arbitrary source mutations preserve a hash. -/
structure AuthorizationInvariant (left right : Zcash.Transaction.V5.View)
    (context : Context) : Prop where
  branch : left.branchId = right.branchId
  header : headerNode left = headerNode right
  sapling : saplingNode left = saplingNode right
  orchard : orchardNode left = orchardNode right
  transparent : transparentSignatureNode left context = transparentSignatureNode right context

/-- Under named effect and context dependencies, authorization-only changes do
not alter the constructed tree. -/
theorem AuthorizationInvariant.tree_eq {left right : Zcash.Transaction.V5.View}
    {context : Context} (leftValid : ContextValid left context) (rightValid : ContextValid right context)
    (same : AuthorizationInvariant left right context) :
    tree left context = tree right context := by
  have leftChecked := checkContext_of_valid left context leftValid
  have rightChecked := checkContext_of_valid right context rightValid
  cases transparent : transparentSignatureNode right context with
  | error error =>
      simp [tree, leftChecked, rightChecked, same.transparent, transparent]
  | ok node =>
      simp [tree, leftChecked, rightChecked, same.transparent, transparent, signatureRoot,
        same.branch, same.header, same.sapling, same.orchard]

/-- The corresponding digest invariance is purely semantic: it needs no
collision-resistance assumption because the two evaluated trees are equal. -/
theorem AuthorizationInvariant.digest_eq (hash : Interpretation)
    {left right : Zcash.Transaction.V5.View} {context : Context}
    (leftValid : ContextValid left context) (rightValid : ContextValid right context)
    (same : AuthorizationInvariant left right context) :
    digest hash left context = digest hash right context := by
  rw [digest, digest, same.tree_eq leftValid rightValid]

/-- The selected suffix is associated by original input ordinal and the raw
outpoint/sequence fields, never by a precomputed message. -/
def SelectedInputRawAgreement (left right : Zcash.Transaction.V5.View)
    (context : Context) (index : Nat) : Prop :=
  ∃ leftInput rightInput,
    left.inputs[index]? = some leftInput ∧
      right.inputs[index]? = some rightInput ∧
        leftInput.previousOutput = rightInput.previousOutput ∧
          leftInput.sequence = rightInput.sequence

theorem SelectedInputRawAgreement.node_eq {left right : Zcash.Transaction.V5.View}
    {context : Context} {index : Nat}
    (same : SelectedInputRawAgreement left right context index) :
    selectedInputNode left context index = selectedInputNode right context index := by
  obtain ⟨leftInput, rightInput, leftAt, rightAt, outpoint, sequence⟩ := same
  cases outputAt : context.previousOutputs[index]? <;>
    simp [selectedInputNode, selectedInputMessage, leftAt, rightAt, outputAt, outpoint, sequence]



/-- Raw association of selected transparent inputs permits distinct ordinals
after an insertion or reorder, while binding each input to its own resolved
output entry. -/
def SelectedInputAssociation (left right : Zcash.Transaction.V5.View)
    (leftContext rightContext : Context) (leftIndex rightIndex : Nat) : Prop :=
  ∃ leftInput rightInput leftOutput rightOutput,
    left.inputs[leftIndex]? = some leftInput ∧
      right.inputs[rightIndex]? = some rightInput ∧
        leftContext.previousOutputs[leftIndex]? = some leftOutput ∧
          rightContext.previousOutputs[rightIndex]? = some rightOutput ∧
            leftInput.previousOutput = rightInput.previousOutput ∧
              leftInput.sequence = rightInput.sequence ∧
                leftOutput.value = rightOutput.value ∧
                  leftOutput.scriptPubKey = rightOutput.scriptPubKey

theorem SelectedInputAssociation.node_eq {left right : Zcash.Transaction.V5.View}
    {leftContext rightContext : Context} {leftIndex rightIndex : Nat}
    (same : SelectedInputAssociation left right leftContext rightContext leftIndex rightIndex) :
    selectedInputNode left leftContext leftIndex =
      selectedInputNode right rightContext rightIndex := by
  obtain ⟨leftInput, rightInput, leftOutput, rightOutput, leftInputAt, rightInputAt,
    leftOutputAt, rightOutputAt, outpoint, sequence, value, scriptPubKey⟩ := same
  simp [selectedInputNode, selectedInputMessage, leftInputAt, rightInputAt,
    leftOutputAt, rightOutputAt, outpoint, sequence, value, scriptPubKey]
/-- The exact transparent leaves whose equality suffices for a selected
ZIP 244 signing mode.  The shared raw context makes amount and script leaves
identical without a separate premise. -/
structure ModeLeafAgreement (left right : Zcash.Transaction.V5.View)
    (context : Context) (index : Nat) (hashType : Int) : Prop where
  leftOrdinary : isCoinbase left = false ∧ left.inputs.isEmpty = false
  rightOrdinary : isCoinbase right = false ∧ right.inputs.isEmpty = false
  prevouts : prevoutsSignatureNode left hashType = prevoutsSignatureNode right hashType
  sequences : sequencesSignatureNode left hashType = sequencesSignatureNode right hashType
  outputs : outputsSignatureNode left index hashType = outputsSignatureNode right index hashType
  selected : SelectedInputRawAgreement left right context index

/-- Mode-specific leaf agreement constructs the same signature-transparent
branch; it does not assume equality of that enclosing branch. -/
theorem ModeLeafAgreement.transparent_eq {left right : Zcash.Transaction.V5.View}
    {context : Context} {index : Nat} {hashType : Int}
    (target : context.target = .transparent index hashType)
    (same : ModeLeafAgreement left right context index hashType) :
    transparentSignatureNode left context = transparentSignatureNode right context := by
  simp [transparentSignatureNode, same.leftOrdinary.1, same.leftOrdinary.2,
    same.rightOrdinary.1, same.rightOrdinary.2, ordinaryTransparentSignatureNode, target,
    same.prevouts, same.sequences, same.outputs, same.selected.node_eq]

/-- Conditional transparent-mode noninterference names the precise selected
ordinal and ZIP 244 tag, rather than treating an unchanged root as a premise. -/
structure ModeNoninterference (left right : Zcash.Transaction.V5.View)
    (context : Context) : Prop where
  branch : left.branchId = right.branchId
  header : headerNode left = headerNode right
  sapling : saplingNode left = saplingNode right
  orchard : orchardNode left = orchardNode right
  selection : ∃ index hashType,
    context.target = .transparent index hashType ∧
      (NoneMode hashType ∨ SingleMode hashType ∨ AnyoneCanPay hashType) ∧
        ModeLeafAgreement left right context index hashType

/-- Under independently named effect-branch and selected-mode leaf hypotheses,
the signing tree is unchanged. -/
theorem ModeNoninterference.tree_eq {left right : Zcash.Transaction.V5.View}
    {context : Context} (leftValid : ContextValid left context) (rightValid : ContextValid right context)
    (same : ModeNoninterference left right context) :
    tree left context = tree right context := by
  obtain ⟨index, hashType, target, _, leaves⟩ := same.selection
  exact AuthorizationInvariant.tree_eq leftValid rightValid
    ⟨same.branch, same.header, same.sapling, same.orchard, leaves.transparent_eq target⟩

/-- The corresponding conditional mode noninterference holds under every
ideal BLAKE2b interpretation. -/
theorem ModeNoninterference.digest_eq (hash : Interpretation)
    {left right : Zcash.Transaction.V5.View} {context : Context}
    (leftValid : ContextValid left context) (rightValid : ContextValid right context)
    (same : ModeNoninterference left right context) :
    digest hash left context = digest hash right context := by
  rw [digest, digest, same.tree_eq leftValid rightValid]

end Zcash.Transaction.SignatureDigest.V5
