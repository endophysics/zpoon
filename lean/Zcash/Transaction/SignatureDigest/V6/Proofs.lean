module
import all Init.Data.String.Defs

public import Zcash.Transaction.Digest.V6.Proofs
public import Zcash.Transaction.V5.ValueReadbackProofs
public import Zcash.Transaction.SignatureDigest.V5.Proofs
public import Zcash.Transaction.SignatureDigest.V6.Exec
public import Zcash.Transaction.V6.Proofs

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V6

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V5
open Zcash.Transaction.Transparent.Wire (OutputView)

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

private abbrev PreviousOutputsFit (context : Context) : Prop :=
  ∀ output ∈ context.previousOutputs, I64InRange output.value ∧ output.scriptPubKey.size ≤ maxCompactSize64

/-- The independent amount relation reads back exactly the checked signed-i64
preimage in supplied previous-output order. -/
theorem amountsMessage_eq_iff (outputs : List SpentOutput)
    (bounds : ∀ output ∈ outputs, I64InRange output.value) (bytes : ByteArray) :
    AmountsMessage outputs bytes ↔ bytes = amountsMessage outputs := by
  change Zcash.Transaction.SignatureDigest.V5.AmountsMessage outputs bytes ↔
    bytes = Zcash.Transaction.SignatureDigest.V5.amountsMessage outputs
  exact Zcash.Transaction.SignatureDigest.V5.amountsMessage_eq_iff outputs bounds bytes

/-- The independent script relation reads back exactly the separately framed
outer-script preimage in supplied previous-output order. -/
theorem scriptPubKeysMessage_eq_iff (outputs : List SpentOutput)
    (bounds : ∀ output ∈ outputs, output.scriptPubKey.size ≤ maxCompactSize64) (bytes : ByteArray) :
    ScriptPubKeysMessage outputs bytes ↔ bytes = scriptPubKeysMessage outputs := by
  change Zcash.Transaction.SignatureDigest.V5.ScriptPubKeysMessage outputs bytes ↔
    bytes = Zcash.Transaction.SignatureDigest.V5.scriptPubKeysMessage outputs
  exact Zcash.Transaction.SignatureDigest.V5.scriptPubKeysMessage_eq_iff outputs bounds bytes

/-- The selected V6 transparent message is the original outpoint, checked raw
signed value, framed outer script, and original sequence at one common ordinal. -/
theorem selectedInputMessage_iff {view : Zcash.Transaction.V6.View} {context : Context}
    {index : Nat} {input : Zcash.Transaction.Transparent.Wire.InputView} {output : SpentOutput}
    (inputAt : view.inputs[index]? = some input)
    (outputAt : context.previousOutputs[index]? = some output)
    (valueBound : I64InRange output.value)
    (scriptBound : output.scriptPubKey.size ≤ maxCompactSize64) (bytes : ByteArray) :
    SelectedInputMessage view context index bytes ↔
      bytes = appendUInt32
        (appendVarBytes (appendI64
          (Zcash.Transaction.SignatureDigest.V5.appendOutPoint ByteArray.empty input.previousOutput)
          output.value)
          output.scriptPubKey)
        input.sequence := by
  change view.common.inputs[index]? = some input at inputAt
  change Zcash.Transaction.SignatureDigest.V5.SelectedInputMessage view.common context index bytes ↔
    bytes = appendUInt32
      (appendVarBytes (appendI64
        (Zcash.Transaction.SignatureDigest.V5.appendOutPoint ByteArray.empty input.previousOutput)
        output.value)
        output.scriptPubKey)
      input.sequence
  exact Zcash.Transaction.SignatureDigest.V5.selectedInputMessage_iff
    (view := view.common) (context := context) inputAt outputAt valueBound scriptBound bytes

/-- The runtime guard accepts precisely the six ZIP 244 tags before narrowing. -/
theorem checkHashType_iff (hashType : Int) :
    checkHashType hashType = .ok () ↔ LegalHashType hashType := by
  simp [checkHashType]

/-- The complete supplied vector is checked even when ANYONECANPAY later omits
its aggregate leaves. -/
theorem checkPreviousOutputs_iff (outputs : List SpentOutput) :
    checkPreviousOutputs outputs = .ok () ↔
      ∀ output ∈ outputs, I64InRange output.value ∧ output.scriptPubKey.size ≤ maxCompactSize64 := by
  induction outputs with
  | nil => simp [checkPreviousOutputs]
  | cons output outputs ih =>
      by_cases value : I64InRange output.value <;>
        by_cases script : output.scriptPubKey.size ≤ maxCompactSize64 <;>
        simp [checkPreviousOutputs, value, script, ih]

theorem checkOrdinaryContext_of_valid (view : Zcash.Transaction.V6.View) (context : Context)
    (lengths : context.previousOutputs.length = view.inputs.length)
    (outputs : ∀ output ∈ context.previousOutputs,
      I64InRange output.value ∧ output.scriptPubKey.size ≤ maxCompactSize64) :
    checkOrdinaryContext view context = .ok () := by
  simp [checkOrdinaryContext, lengths, (checkPreviousOutputs_iff _).mpr outputs]

theorem checkOrdinaryContext_iff (view : Zcash.Transaction.V6.View) (context : Context) :
    checkOrdinaryContext view context = .ok () ↔
      context.previousOutputs.length = view.inputs.length ∧
        ∀ output ∈ context.previousOutputs,
          I64InRange output.value ∧ output.scriptPubKey.size ≤ maxCompactSize64 := by
  by_cases lengths : context.previousOutputs.length = view.inputs.length <;>
    simp [checkOrdinaryContext, lengths, checkPreviousOutputs_iff]

/-- Every valid V6 explicit context reaches the checked tree constructor. -/
theorem checkContext_of_valid (view : Zcash.Transaction.V6.View) (context : Context)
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

/-- The executable context guard and declarative V6 context relation coincide. -/
theorem checkContext_valid_iff (view : Zcash.Transaction.V6.View) (context : Context) :
    checkContext view context = .ok () ↔ ContextValid view context := by
  refine ⟨?_, checkContext_of_valid view context⟩
  intro checked
  cases target : context.target with
  | shielded =>
    by_cases coinbase : isCoinbase view = true
    · simpa [ContextValid, checkContext, target, coinbase] using checked
    · have ordinary : checkOrdinaryContext view context = .ok () := by
        simpa [checkContext, target, coinbase] using checked
      simpa [ContextValid, target, coinbase] using (checkOrdinaryContext_iff view context).mp ordinary
  | transparent index hashType =>
    cases coinbase : isCoinbase view with
    | true => simp [checkContext, target, coinbase] at checked
    | false =>
      cases empty : view.inputs.isEmpty with
      | true => simp [checkContext, target, coinbase, empty] at checked
      | false =>
        by_cases inside : index < view.inputs.length
        · cases hashCheck : checkHashType hashType with
          | error error => simp [checkContext, target, coinbase, empty, inside, hashCheck] at checked
          | ok checkedUnit =>
            cases checkedUnit
            have legal := (checkHashType_iff hashType).mp hashCheck
            cases previous : checkOrdinaryContext view context with
            | error error =>
                simp [checkContext, target, coinbase, empty, inside, hashCheck, previous] at checked
            | ok checkedUnit =>
              cases checkedUnit
              obtain ⟨length, bounds⟩ := (checkOrdinaryContext_iff view context).mp previous
              have single : SingleMode hashType → index < view.outputs.length := by
                intro mode
                by_cases outputInside : index < view.outputs.length
                · exact outputInside
                · simp [checkContext, target, coinbase, empty, inside, hashCheck, previous,
                    mode, outputInside] at checked
              simp only [ContextValid, target]
              exact ⟨coinbase, empty, inside, legal, length, bounds, single⟩
        · simp [checkContext, target, coinbase, empty, inside] at checked

/-- The V6 source relation retains transparent-output representability through
the physical common front without asserting that front satisfies V5 selection. -/
theorem output_bounds {cursor next : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next) :
    ∀ output ∈ view.outputs, (OutputView.materialize view.bytes output).WellFormed := by
  obtain ⟨middle, front⟩ := wire.front_source
  intro output present
  exact front.materialize_frontWellFormed.2.2.2.2.1 _
    (List.mem_map.mpr ⟨output, present, rfl⟩)

private theorem prevouts_iff (view : Zcash.Transaction.V6.View) (tag : Int) (node : Node) :
    PrevoutsSignatureNodeSpec view.inputs tag node ↔ node = prevoutsSignatureNode view tag := by
  by_cases acp : AnyoneCanPay tag <;>
    simp [PrevoutsSignatureNodeSpec, prevoutsSignatureNode, acp, emptyNode,
      Zcash.Transaction.Digest.V5.prevoutsNode_spec_iff]

private theorem amounts_iff (context : Context) (tag : Int) (node : Node)
    (bounds : PreviousOutputsFit context) :
    AmountsSignatureNodeSpec context tag node ↔ node = amountsSignatureNode context tag := by
  by_cases acp : AnyoneCanPay tag <;>
    simp [AmountsSignatureNodeSpec, amountsSignatureNode, acp,
      amountsMessage_eq_iff context.previousOutputs (fun output present => (bounds output present).1)]

private theorem scripts_iff (context : Context) (tag : Int) (node : Node)
    (bounds : PreviousOutputsFit context) :
    ScriptPubKeysSignatureNodeSpec context tag node ↔ node = scriptsSignatureNode context tag := by
  by_cases acp : AnyoneCanPay tag <;>
    simp [ScriptPubKeysSignatureNodeSpec, scriptsSignatureNode, acp,
      scriptPubKeysMessage_eq_iff context.previousOutputs (fun output present => (bounds output present).2)]

private theorem sequences_iff (view : Zcash.Transaction.V6.View) (tag : Int) (node : Node) :
    SequenceSignatureNodeSpec view.inputs tag node ↔ node = sequencesSignatureNode view tag := by
  by_cases acp : AnyoneCanPay tag <;>
    simp [SequenceSignatureNodeSpec, sequencesSignatureNode, anyoneCanPay, acp, emptyNode,
      Zcash.Transaction.Digest.V5.sequenceNode_spec_iff]

private theorem outputs_iff {cursor next : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next) (index : Nat) (tag : Int)
    (node : Node) :
    OutputsSignatureNodeSpec view index tag node ↔ node = outputsSignatureNode view index tag := by
  by_cases noneMode : NoneMode tag
  · simp [OutputsSignatureNodeSpec, outputsSignatureNode, noneMode, emptyNode]
  · by_cases single : SingleMode tag
    · cases found : view.outputs[index]? with
      | none => simp [OutputsSignatureNodeSpec, outputsSignatureNode, noneMode, single, found, emptyNode]
      | some output =>
        have bound : ∀ o ∈ [output], (OutputView.materialize view.bytes o).WellFormed := by
          intro o present
          have same : o = output := by simpa using present
          subst o
          exact output_bounds wire output (List.mem_of_getElem? found)
        simpa [OutputsSignatureNodeSpec, outputsSignatureNode, noneMode, single, found] using
          Zcash.Transaction.Digest.V5.outputsNode_spec_iff view.bytes [output] node bound
    · simpa [OutputsSignatureNodeSpec, outputsSignatureNode, noneMode, single] using
      Zcash.Transaction.Digest.V5.outputsNode_spec_iff view.bytes view.outputs node (output_bounds wire)

private theorem selected_iff (view : Zcash.Transaction.V6.View) (context : Context) (index : Nat)
    (tag : Int) (node : Node) (bounds : PreviousOutputsFit context) :
    SelectedInputSignatureNodeSpec view context (.transparent index tag) node ↔
      selectedInputNode view context index = .ok node := by
  cases inputAt : view.inputs[index]? with
  | none =>
      change view.common.inputs[index]? = none at inputAt
      simp [SelectedInputSignatureNodeSpec, SelectedInputMessage,
        Zcash.Transaction.SignatureDigest.V5.SelectedInputMessage, selectedInputNode,
        selectedInputMessage, Zcash.Transaction.SignatureDigest.V5.selectedInputMessage, inputAt]
  | some input =>
    change view.common.inputs[index]? = some input at inputAt
    cases outputAt : context.previousOutputs[index]? with
    | none =>
        simp [SelectedInputSignatureNodeSpec, SelectedInputMessage,
          Zcash.Transaction.SignatureDigest.V5.SelectedInputMessage, selectedInputNode,
          selectedInputMessage, Zcash.Transaction.SignatureDigest.V5.selectedInputMessage,
          inputAt, outputAt]
    | some output =>
      have valid := bounds output (List.mem_of_getElem? outputAt)
      let message := appendUInt32
        (appendVarBytes (appendI64
          (Zcash.Transaction.SignatureDigest.V5.appendOutPoint ByteArray.empty input.previousOutput)
          output.value)
          output.scriptPubKey)
        input.sequence
      have source : SelectedInputMessage view context index message :=
        (selectedInputMessage_iff inputAt outputAt valid.1 valid.2 message).mpr rfl
      constructor
      · rintro ⟨other, described, nodeEq⟩
        have same : other = message :=
          (selectedInputMessage_iff inputAt outputAt valid.1 valid.2 other).mp described
        subst other
        simp [selectedInputNode, selectedInputMessage,
          Zcash.Transaction.SignatureDigest.V5.selectedInputMessage, inputAt, outputAt, nodeEq, message,
          show ∀ n, ByteArray.emptyWithCapacity n = ByteArray.empty from fun _ => rfl]
      · intro computed
        have nodeEq : Node.leaf .v5SelectedInput (domain "Zcash___TxInHash") message = node := by
          simpa [selectedInputNode, selectedInputMessage,
            Zcash.Transaction.SignatureDigest.V5.selectedInputMessage, inputAt, outputAt, message,
            show ∀ n, ByteArray.emptyWithCapacity n = ByteArray.empty from fun _ => rfl] using computed
        exact ⟨message, source, nodeEq.symm⟩

/-- Checked transparent selection refines the independent six-child relation,
including the V6 coinbase/input-free branch and each personalized empty leaf. -/
theorem transparentSignatureNode_iff {cursor next : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view next) {context : Context}
    (valid : ContextValid view context) (node : Node) :
    TransparentSignatureTree view context (Zcash.Transaction.Digest.V6.transparentNode view) node ↔
      transparentSignatureNode view context = .ok node := by
  cases special : (isCoinbase view || view.inputs.isEmpty) with
  | true => simp [TransparentSignatureTree, transparentSignatureNode, special, eq_comm]
  | false =>
    cases target : context.target with
    | shielded =>
      have noncoinbase : isCoinbase view = false := (Bool.or_eq_false_iff.mp special).1
      obtain ⟨_, bounds⟩ : context.previousOutputs.length = view.inputs.length ∧
          PreviousOutputsFit context := by
        simpa [ContextValid, target, noncoinbase] using valid
      simp [TransparentSignatureTree, transparentSignatureNode, special, target, prevouts_iff,
        fun n => amounts_iff context 1 n bounds, fun n => scripts_iff context 1 n bounds, sequences_iff,
        fun n => outputs_iff wire 0 1 n, SelectedInputSignatureNodeSpec,
        ordinaryTransparentSignatureNode, prevoutsSignatureNode, amountsSignatureNode,
        scriptsSignatureNode, sequencesSignatureNode, outputsSignatureNode, anyoneCanPay,
        AnyoneCanPay, NoneMode, SingleMode, emptyNode, hashTypePrefix, hashTypeByte] <;>
        constructor <;> intro equality <;> exact equality.symm
    | transparent index tag =>
      have bounds : PreviousOutputsFit context := by
        simp only [ContextValid, target] at valid
        exact valid.2.2.2.2.2.1
      cases selected : selectedInputNode view context index with
      | error error =>
          simp [TransparentSignatureTree, transparentSignatureNode, special, target, prevouts_iff,
            fun n => amounts_iff context tag n bounds, fun n => scripts_iff context tag n bounds,
            sequences_iff, fun n => outputs_iff wire index tag n,
            fun n => selected_iff view context index tag n bounds,
            ordinaryTransparentSignatureNode, selected]
      | ok chosen =>
          simp [TransparentSignatureTree, transparentSignatureNode, special, target, prevouts_iff,
            fun n => amounts_iff context tag n bounds, fun n => scripts_iff context tag n bounds,
            sequences_iff, fun n => outputs_iff wire index tag n,
            fun n => selected_iff view context index tag n bounds,
            ordinaryTransparentSignatureNode, selected, hashTypePrefix, hashTypeByte] <;>
            constructor <;> intro equality <;> exact equality.symm

/-- A checked ordinary transparent parent contains one tag byte followed by six
32-byte child digests. -/
theorem ordinaryTransparentMessage_size (tag : UInt8) (prevouts amounts scripts sequences outputs selected : Digest) :
    (message (ByteArray.empty.push tag) [prevouts, amounts, scripts, sequences, outputs, selected]
      ByteArray.empty).size = 193 := by
  simp [message, ByteArray.size_append, prevouts.property, amounts.property, scripts.property,
    sequences.property, outputs.property, selected.property]

/-- Every V6 root has five raw 32-byte child slots, hence its exact 160-byte
preimage. -/
theorem signatureRootMessage_size (header transparent sapling orchard ironwood : Digest) :
    (message ByteArray.empty [header, transparent, sapling, orchard, ironwood] ByteArray.empty).size = 160 := by
  simp [message, ByteArray.size_append, header.property, transparent.property, sapling.property,
    orchard.property, ironwood.property]

/-- The executable V6 signature root has exactly the specified five children
and therefore a 160-byte parent preimage. -/
theorem signatureRoot_preimage_size (hash : Interpretation) (view : Zcash.Transaction.V6.View)
    (transparent : Node) :
    (message ByteArray.empty
      [Node.eval hash (Zcash.Transaction.Digest.V6.headerNode view), Node.eval hash transparent,
        Node.eval hash (Zcash.Transaction.Digest.V6.saplingNode view),
        Node.eval hash (Zcash.Transaction.Digest.V6.orchardNode view),
        Node.eval hash (Zcash.Transaction.Digest.V6.ironwoodNode view)]
      ByteArray.empty).size = 160 := by
  simp [message, ByteArray.size_append,
    (Node.eval hash (Zcash.Transaction.Digest.V6.headerNode view)).property,
    (Node.eval hash transparent).property,
    (Node.eval hash (Zcash.Transaction.Digest.V6.saplingNode view)).property,
    (Node.eval hash (Zcash.Transaction.Digest.V6.orchardNode view)).property,
    (Node.eval hash (Zcash.Transaction.Digest.V6.ironwoodNode view)).property]

/-- A valid explicit context always produces a finite V6 tree independently of
any primitive provider. -/
theorem tree_complete {view : Zcash.Transaction.V6.View} {context : Context}
    (valid : ContextValid view context) : ∃ node, tree view context = .ok node := by
  have checked := checkContext_of_valid view context valid
  cases special : (isCoinbase view || view.inputs.isEmpty) with
  | true =>
      refine ⟨signatureRoot view (Zcash.Transaction.Digest.V6.transparentNode view), ?_⟩
      simp [tree, checked, transparentSignatureNode, special, signatureRoot]
  | false =>
    cases target : context.target with
    | shielded =>
        let transparent := Node.parent .v5TransparentSignature (domain "ZTxIdTranspaHash")
          [Zcash.Transaction.Digest.V5.prevoutsNode view.inputs,
            Node.leaf .v5Amounts (domain "ZTxTrAmountsHash")
              (amountsMessage context.previousOutputs),
            Node.leaf .v5ScriptPubKeys (domain "ZTxTrScriptsHash")
              (scriptPubKeysMessage context.previousOutputs),
            Zcash.Transaction.Digest.V5.sequenceNode view.inputs,
            Zcash.Transaction.Digest.V5.outputsNode view.bytes view.outputs,
            emptyNode .v5SelectedInput (domain "Zcash___TxInHash")]
          (leading := hashTypePrefix 0x01)
        refine ⟨signatureRoot view transparent, ?_⟩
        simp [tree, checked, transparentSignatureNode, special,
          ordinaryTransparentSignatureNode, emptyNode, target, transparent, signatureRoot]
    | transparent index hashType =>
        have fields : isCoinbase view = false ∧ view.inputs.isEmpty = false ∧
            index < view.inputs.length ∧ LegalHashType hashType ∧
            context.previousOutputs.length = view.inputs.length ∧ PreviousOutputsFit context ∧
            (SingleMode hashType → index < view.outputs.length) := by
          simpa [ContextValid, target] using valid
        obtain ⟨_, _, inside, _, lengths, _, _⟩ := fields
        cases inputFound : view.inputs[index]? with
        | none => exact (Nat.not_lt_of_ge (List.getElem?_eq_none_iff.mp inputFound) inside).elim
        | some input =>
          change view.common.inputs[index]? = some input at inputFound
          have outputInside : index < context.previousOutputs.length := by
            rw [lengths]
            exact inside
          cases outputFound : context.previousOutputs[index]? with
          | none => exact (Nat.not_lt_of_ge (List.getElem?_eq_none_iff.mp outputFound) outputInside).elim
          | some output =>
            let selected := Node.leaf .v5SelectedInput (domain "Zcash___TxInHash")
              (appendUInt32
                (appendVarBytes (appendI64
                  (Zcash.Transaction.SignatureDigest.V5.appendOutPoint ByteArray.empty input.previousOutput)
                  output.value) output.scriptPubKey)
                input.sequence)
            let transparent := Node.parent .v5TransparentSignature (domain "ZTxIdTranspaHash")
              [prevoutsSignatureNode view hashType, amountsSignatureNode context hashType,
                scriptsSignatureNode context hashType, sequencesSignatureNode view hashType,
                outputsSignatureNode view index hashType, selected]
              (leading := hashTypePrefix hashType)
            refine ⟨signatureRoot view transparent, ?_⟩
            simp [tree, checked, transparentSignatureNode, special,
              ordinaryTransparentSignatureNode, selectedInputNode, selectedInputMessage,
              Zcash.Transaction.SignatureDigest.V5.selectedInputMessage,
              target, inputFound, outputFound, selected, transparent, signatureRoot,
              show ∀ n, ByteArray.emptyWithCapacity n = ByteArray.empty from fun _ => rfl]

/-- Every valid source/context pair yields a pure V6 digest under any supplied
BLAKE2b interpretation. -/
theorem digest_complete (hash : Interpretation) {view : Zcash.Transaction.V6.View}
    {context : Context} (valid : ContextValid view context) :
    ∃ signature, digest hash view context = .ok signature := by
  obtain ⟨node, constructed⟩ := tree_complete valid
  exact ⟨⟨Node.eval hash node⟩, by simp [digest, constructed]⟩

/-- Checked construction refines the independent V6 root once source-derived
effect children and a source-derived transparent child are supplied. -/
theorem tree_refines {view : Zcash.Transaction.V6.View} {context : Context}
    {transparent : Node} (valid : ContextValid view context)
    (components : Zcash.Transaction.Digest.V6.ComponentsSpec view
      (Zcash.Transaction.Digest.V6.headerNode view) (Zcash.Transaction.Digest.V6.transparentNode view)
      (Zcash.Transaction.Digest.V6.saplingNode view) (Zcash.Transaction.Digest.V6.orchardNode view)
      (Zcash.Transaction.Digest.V6.ironwoodNode view))
    (transparentSource : TransparentSignatureTree view context
      (Zcash.Transaction.Digest.V6.transparentNode view) transparent)
    (constructed : transparentSignatureNode view context = .ok transparent) :
    tree view context = .ok (signatureRoot view transparent) ∧
      TreeSpec view context (signatureRoot view transparent) := by
  have checked := checkContext_of_valid view context valid
  constructor
  · simp [tree, checked, constructed]
  · exact ⟨Zcash.Transaction.Digest.V6.headerNode view, Zcash.Transaction.Digest.V6.transparentNode view,
      Zcash.Transaction.Digest.V6.saplingNode view, Zcash.Transaction.Digest.V6.orchardNode view,
      Zcash.Transaction.Digest.V6.ironwoodNode view, transparent, components, transparentSource, rfl⟩

/-- Pure digest refinement keeps the BLAKE2b interpretation explicit. -/
theorem digest_refines (hash : Interpretation) {view : Zcash.Transaction.V6.View}
    {context : Context} {transparent : Node} (valid : ContextValid view context)
    (components : Zcash.Transaction.Digest.V6.ComponentsSpec view
      (Zcash.Transaction.Digest.V6.headerNode view) (Zcash.Transaction.Digest.V6.transparentNode view)
      (Zcash.Transaction.Digest.V6.saplingNode view) (Zcash.Transaction.Digest.V6.orchardNode view)
      (Zcash.Transaction.Digest.V6.ironwoodNode view))
    (transparentSource : TransparentSignatureTree view context
      (Zcash.Transaction.Digest.V6.transparentNode view) transparent)
    (constructed : transparentSignatureNode view context = .ok transparent) :
    digest hash view context = .ok ⟨Node.eval hash (signatureRoot view transparent)⟩ ∧
      DigestSpec hash view context ⟨Node.eval hash (signatureRoot view transparent)⟩ := by
  obtain ⟨treeOk, source⟩ := tree_refines valid components transparentSource constructed
  constructor
  · simp [digest, treeOk]
  · exact ⟨components.1, valid, signatureRoot view transparent, source, rfl⟩

/-- Exact V6 source bytes determine all five V6 effect children; the selected
transparent signing child remains the local explicit-context premise. -/
theorem digest_refines_exact_source (hash : Interpretation)
    {view : Zcash.Transaction.V6.View} {context : Context} {transparent : Node}
    (wire : Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next)
    (valid : ContextValid view context)
    (transparentSource : TransparentSignatureTree view context
      (Zcash.Transaction.Digest.V6.transparentNode view) transparent)
    (constructed : transparentSignatureNode view context = .ok transparent) :
    digest hash view context = .ok ⟨Node.eval hash (signatureRoot view transparent)⟩ ∧
      DigestSpec hash view context ⟨Node.eval hash (signatureRoot view transparent)⟩ :=
  digest_refines hash valid (Zcash.Transaction.Digest.V6.components_spec wire)
    transparentSource constructed

/-- An independently described V6 source tree has the one checked root selected
by the explicit context; this is tree-structure uniqueness, not a hash
collision claim. -/
theorem TreeSpec.canonical {view : Zcash.Transaction.V6.View} {context : Context}
    {node : Node} (wire : Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next)
    (valid : ContextValid view context) (source : TreeSpec view context node) :
    ∃ transparent, transparentSignatureNode view context = .ok transparent ∧
      node = signatureRoot view transparent := by
  obtain ⟨header, effectTransparent, sapling, orchard, ironwood, transparent, components,
    transparentSource, root⟩ := source
  obtain ⟨headerEq, transparentEq, saplingEq, orchardEq, ironwoodEq⟩ := components.canonical
  subst header
  subst effectTransparent
  subst sapling
  subst orchard
  subst ironwood
  exact ⟨transparent, (transparentSignatureNode_iff wire valid transparent).mp transparentSource, root⟩

/-- Checked tree execution and the independent V6 tree relation coincide on
the valid source/context domain.  This gives soundness and uniqueness of the
constructed tree without treating a digest equality as a tree premise. -/
theorem tree_independent_iff {view : Zcash.Transaction.V6.View} {context : Context}
    (wire : Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next) (node : Node) :
    tree view context = .ok node ↔ ContextValid view context ∧ TreeSpec view context node := by
  constructor
  · intro built
    cases checked : checkContext view context with
    | error error => simp [tree, checked] at built
    | ok checkedUnit =>
      cases checkedUnit
      have valid := (checkContext_valid_iff view context).mp checked
      cases transparent : transparentSignatureNode view context with
      | error error => simp [tree, checked, transparent] at built
      | ok selected =>
        have selectedSource := (transparentSignatureNode_iff wire valid selected).mpr transparent
        have related := tree_refines valid (Zcash.Transaction.Digest.V6.components_spec wire)
          selectedSource transparent
        have root : signatureRoot view selected = node := by
          simpa [tree, checked, transparent] using built
        subst node
        exact ⟨valid, related.2⟩
  · rintro ⟨valid, source⟩
    obtain ⟨transparent, built, root⟩ := TreeSpec.canonical wire valid source
    rw [root]
    simp [tree, checkContext_of_valid view context valid, built]

/-- Independent source and executable digest semantics coincide on the checked
V6 source/context domain. -/
theorem digest_independent_iff (hash : Interpretation) {view : Zcash.Transaction.V6.View}
    (context : Context) (wire : Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next)
    (signature : Signature) :
    digest hash view context = .ok signature ↔ DigestSpec hash view context signature := by
  constructor
  · intro observed
    cases checked : checkContext view context with
    | error error => simp [digest, tree, checked] at observed
    | ok checkedUnit =>
      cases checkedUnit
      have valid := (checkContext_valid_iff view context).mp checked
      cases built : transparentSignatureNode view context with
      | error error => simp [digest, tree, checked, built] at observed
      | ok transparent =>
        have source := (transparentSignatureNode_iff wire valid transparent).mpr built
        have related := (digest_refines_exact_source hash wire valid source built).2
        simp [digest, tree, checked, built] at observed
        cases observed
        exact related
  · rintro ⟨_, valid, root, source, raw⟩
    obtain ⟨transparent, chosen, shaped⟩ := TreeSpec.canonical wire valid source
    subst root
    have calculated := (digest_refines_exact_source hash wire valid
      ((transparentSignatureNode_iff wire valid transparent).mpr chosen) chosen).1
    cases signature
    cases raw
    exact calculated

/-- Every exact V6 source and valid explicit context has a checked digest with
the independent source-and-tree meaning. -/
theorem digest_spec (hash : Interpretation) {view : Zcash.Transaction.V6.View}
    {context : Context} (wire : Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next)
    (valid : ContextValid view context) :
    ∃ signature, digest hash view context = .ok signature ∧ DigestSpec hash view context signature := by
  obtain ⟨signature, calculated⟩ := digest_complete hash valid
  exact ⟨signature, calculated, (digest_independent_iff hash context wire signature).mp calculated⟩
/-- Successful exact signing is tied to the V6 decoder's original source span. -/
theorem decodeExact_source {hash : Interpretation} {cursor : Cursor} {context : Context}
    {signature : Signature} {view : Zcash.Transaction.V6.View}
    (computed : decodeExact hash cursor context = .ok (signature, view)) :
    Zcash.Transaction.V6.ViewWireSpec cursor view { cursor with position := cursor.limit } := by
  cases decoded : Zcash.Transaction.V6.decodeExact cursor with
  | error error => simp [decodeExact, decoded] at computed
  | ok actual =>
      cases signed : digest hash actual context with
      | error error => simp [decodeExact, decoded, signed] at computed
      | ok result =>
          have same : result = signature ∧ actual = view := by
            simpa [decodeExact, decoded, signed] using computed
          obtain ⟨_, viewEq⟩ := same
          subst view
          exact (Zcash.Transaction.V6.decodeExact_view_iff cursor actual).mp decoded

private theorem viewSource_of_exact {cursor : Cursor} {view : Zcash.Transaction.V6.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec cursor view
      { cursor with position := cursor.limit }) :
    Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next := by
  obtain ⟨cursorEq, start, middle, front, selected, ironwood, stop⟩ := wire
  subst cursor
  simpa [Zcash.Transaction.V6.View.next, stop] using
    ⟨rfl, start, middle, front, selected, ironwood, stop⟩

/-- Exact signing retains the one bounded original V6 interval and succeeds
precisely for its independently specified checked result. -/
theorem decodeExact_independent_iff (hash : Interpretation) (cursor : Cursor) (context : Context)
    (view : Zcash.Transaction.V6.View) (signature : Signature) :
    decodeExact hash cursor context = .ok (signature, view) ↔
      Zcash.Transaction.V6.ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
        DigestSpec hash view context signature := by
  constructor
  · intro accepted
    have wire := decodeExact_source accepted
    have parsed := (Zcash.Transaction.V6.decodeExact_view_iff _ _).mpr wire
    refine ⟨wire, (digest_independent_iff hash context (viewSource_of_exact wire) signature).mp ?_⟩
    cases signed : digest hash view context with
    | error error => simp [decodeExact, parsed, signed] at accepted
    | ok result =>
      have agrees : result = signature := by simpa [decodeExact, parsed, signed] using accepted
      simp [agrees]
  · rintro ⟨wire, semantic⟩
    have parsed := (Zcash.Transaction.V6.decodeExact_view_iff _ _).mpr wire
    have computed := (digest_independent_iff hash context (viewSource_of_exact wire) signature).mpr semantic
    simp [decodeExact, parsed, computed]


end Zcash.Transaction.SignatureDigest.V6
