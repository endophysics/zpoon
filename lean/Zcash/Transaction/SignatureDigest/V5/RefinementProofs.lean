module

public import Zcash.Transaction.SignatureDigest.V5.Proofs

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V5

open Zcash.Encoding.Fields Zcash.Primitives.Blake2b256 Zcash.Transaction.Digest.V5
open Zcash.Transaction.Transparent.Wire (OutputView)

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure Except.mapError

private abbrev PreviousOutputsFit (context : Context) : Prop :=
  ∀ output ∈ context.previousOutputs, I64InRange output.value ∧ output.scriptPubKey.size ≤ maxCompactSize64

/-- The executable checks admit just the declared original-ordinal, mode and
complete-vector domain. This does not check Script or the caller's UTXOs. -/
theorem checkContext_valid_iff (view : Zcash.Transaction.V5.View) (context : Context) :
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
            cases prevCheck : checkOrdinaryContext view context with
            | error error => simp [checkContext, target, coinbase, empty, inside, hashCheck, prevCheck] at checked
            | ok checkedUnit =>
              cases checkedUnit
              obtain ⟨length, bounds⟩ := (checkOrdinaryContext_iff view context).mp prevCheck
              have single : SingleMode hashType → index < view.outputs.length := by
                intro mode
                by_cases outputInside : index < view.outputs.length
                · exact outputInside
                · simp [checkContext, target, coinbase, empty, inside, hashCheck, prevCheck, mode, outputInside] at checked
              simp only [ContextValid, target]
              exact ⟨coinbase, empty, inside, legal, length, bounds, single⟩
        · simp [checkContext, target, coinbase, empty, inside] at checked

private theorem prevouts_iff (view : Zcash.Transaction.V5.View) (tag : Int) (node : Node) :
    PrevoutsSignatureNodeSpec view.inputs tag node ↔ node = prevoutsSignatureNode view tag := by
  by_cases acp : AnyoneCanPay tag <;>
    simp [PrevoutsSignatureNodeSpec, prevoutsSignatureNode, acp, emptyNode, prevoutsNode_spec_iff]

private theorem amounts_iff (context : Context) (tag : Int) (node : Node) (bounds : PreviousOutputsFit context) :
    AmountsSignatureNodeSpec context tag node ↔ node = amountsSignatureNode context tag := by
  by_cases acp : AnyoneCanPay tag <;>
    simp [AmountsSignatureNodeSpec, amountsSignatureNode, acp,
      amountsMessage_eq_iff context.previousOutputs (fun output present => (bounds output present).1)]

private theorem scripts_iff (context : Context) (tag : Int) (node : Node) (bounds : PreviousOutputsFit context) :
    ScriptPubKeysSignatureNodeSpec context tag node ↔ node = scriptsSignatureNode context tag := by
  by_cases acp : AnyoneCanPay tag <;>
    simp [ScriptPubKeysSignatureNodeSpec, scriptsSignatureNode, acp,
      scriptPubKeysMessage_eq_iff context.previousOutputs (fun output present => (bounds output present).2)]

private theorem sequences_iff (view : Zcash.Transaction.V5.View) (tag : Int) (node : Node) :
    SequenceSignatureNodeSpec view.inputs tag node ↔ node = sequencesSignatureNode view tag := by
  by_cases acp : AnyoneCanPay tag <;>
    simp [SequenceSignatureNodeSpec, sequencesSignatureNode, anyoneCanPay, acp, emptyNode, sequenceNode_spec_iff]

private theorem outputs_iff {cursor next : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec cursor view next) (index : Nat) (tag : Int) (node : Node) :
    OutputsSignatureNodeSpec view index tag node ↔ node = outputsSignatureNode view index tag := by
  by_cases noneMode : NoneMode tag
  · simp [OutputsSignatureNodeSpec, outputsSignatureNode, noneMode, emptyNode]
  · by_cases single : SingleMode tag
    · cases found : view.outputs[index]? with
      | none => simp [OutputsSignatureNodeSpec, outputsSignatureNode, noneMode, single, found, emptyNode]
      | some output =>
        have bound : ∀ o ∈ [output], (OutputView.materialize view.bytes o).WellFormed := by
          intro o present
          have s : o = output := by simpa using present
          subst o
          exact output_bounds wire output (List.mem_of_getElem? found)
        simpa [OutputsSignatureNodeSpec, outputsSignatureNode, noneMode, single, found] using
          outputsNode_spec_iff view.bytes [output] node bound
    · simpa [OutputsSignatureNodeSpec, outputsSignatureNode, noneMode, single] using
        outputsNode_spec_iff view.bytes view.outputs node (output_bounds wire)

private theorem selected_iff (view : Zcash.Transaction.V5.View) (context : Context) (index : Nat)
    (tag : Int) (node : Node) (bounds : PreviousOutputsFit context) :
    SelectedInputSignatureNodeSpec view context (.transparent index tag) node ↔
      selectedInputNode view context index = .ok node := by
  cases inputAt : view.inputs[index]? with
  | none => simp [SelectedInputSignatureNodeSpec, SelectedInputMessage, selectedInputNode, selectedInputMessage, inputAt]
  | some input =>
    cases outputAt : context.previousOutputs[index]? with
    | none => simp [SelectedInputSignatureNodeSpec, SelectedInputMessage, selectedInputNode, selectedInputMessage,
        inputAt, outputAt]
    | some output =>
      have valid := bounds output (List.mem_of_getElem? outputAt)
      simp [SelectedInputSignatureNodeSpec, selectedInputNode, selectedInputMessage, inputAt, outputAt,
        selectedInputMessage_iff inputAt outputAt valid.1 valid.2, eq_comm,
        show ∀ n, ByteArray.emptyWithCapacity n = ByteArray.empty from fun _ => rfl]

/-- The checked selection and the independent source relation coincide for
all six children, including the personalized-empty and coinbase branches. -/
theorem transparentSignatureNode_iff {cursor next : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec cursor view next) {context : Context} (valid : ContextValid view context)
    (node : Node) : TransparentSignatureTree view context (transparentNode view) node ↔
      transparentSignatureNode view context = .ok node := by
  cases special : (isCoinbase view || view.inputs.isEmpty) with
  | true => simp [TransparentSignatureTree, transparentSignatureNode, special, eq_comm]
  | false =>
    cases target : context.target with
    | shielded =>
      have noncoinbase : isCoinbase view = false := (Bool.or_eq_false_iff.mp special).1
      obtain ⟨_, bounds⟩ : context.previousOutputs.length = view.inputs.length ∧ PreviousOutputsFit context := by
        simpa [ContextValid, target, noncoinbase] using valid
      simp [TransparentSignatureTree, transparentSignatureNode, special, target, prevouts_iff,
        fun n => amounts_iff context 1 n bounds, fun n => scripts_iff context 1 n bounds, sequences_iff,
        fun n => outputs_iff wire 0 1 n, SelectedInputSignatureNodeSpec, ordinaryTransparentSignatureNode,
        prevoutsSignatureNode, amountsSignatureNode, scriptsSignatureNode, sequencesSignatureNode,
        outputsSignatureNode, anyoneCanPay, AnyoneCanPay, NoneMode, SingleMode, emptyNode, hashTypePrefix, hashTypeByte,
        eq_comm]
    | transparent index tag =>
      have bounds : PreviousOutputsFit context := by
        simp only [ContextValid, target] at valid
        exact valid.2.2.2.2.2.1
      cases selected : selectedInputNode view context index with
      | error error =>
        simp [TransparentSignatureTree, transparentSignatureNode, special, target, prevouts_iff,
          fun n => amounts_iff context tag n bounds, fun n => scripts_iff context tag n bounds, sequences_iff,
          fun n => outputs_iff wire index tag n, fun n => selected_iff view context index tag n bounds,
          ordinaryTransparentSignatureNode, selected]
      | ok chosen =>
        simp [TransparentSignatureTree, transparentSignatureNode, special, target, prevouts_iff,
          fun n => amounts_iff context tag n bounds, fun n => scripts_iff context tag n bounds, sequences_iff,
          fun n => outputs_iff wire index tag n, fun n => selected_iff view context index tag n bounds,
          ordinaryTransparentSignatureNode, selected, hashTypePrefix, hashTypeByte, eq_comm]

theorem digest_independent_iff (hash : Interpretation) {view : Zcash.Transaction.V5.View} (context : Context)
    (wire : Zcash.Transaction.V5.ViewWireSpec view.cursor view view.next) (signature : Signature) :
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
    obtain ⟨transparent, chosen, shaped⟩ := source.effect_canonical
    subst root
    have constructed := (transparentSignatureNode_iff wire valid transparent).mp chosen
    have calculated := (digest_refines_exact_source hash wire valid chosen constructed).1
    cases signature
    cases raw
    exact calculated

private theorem viewSource_of_exact {cursor : Cursor} {view : Zcash.Transaction.V5.View}
    (wire : Zcash.Transaction.V5.ViewWireSpec cursor view { cursor with position := cursor.limit }) :
    Zcash.Transaction.V5.ViewWireSpec view.cursor view view.next := by
  obtain ⟨cursorEq, start, stop, grammar⟩ := wire
  subst cursor
  simpa [Zcash.Transaction.V5.View.next, stop] using ⟨rfl, start, stop, grammar⟩

/-- Exact signing succeeds precisely for a well-framed original V5 interval
and an independently specified result on the checked raw signing domain. -/
theorem decodeExact_independent_iff (hash : Interpretation) (cursor : Cursor) (context : Context)
    (view : Zcash.Transaction.V5.View) (signature : Signature) :
    decodeExact hash cursor context = .ok (signature, view) ↔
      Zcash.Transaction.V5.ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
      DigestSpec hash view context signature := by
  constructor
  · intro accepted
    have wire := decodeExact_source accepted
    have parsed := (Zcash.Transaction.V5.decodeExact_view_iff _ _).mpr wire
    refine ⟨wire, (digest_independent_iff hash context (viewSource_of_exact wire) signature).mp ?_⟩
    cases signed : digest hash view context with
    | error error => simp [decodeExact, parsed, signed] at accepted
    | ok result =>
      have agrees : result = signature := by simpa [decodeExact, parsed, signed] using accepted
      simp [agrees]
  · rintro ⟨wire, semantic⟩
    have parsed := (Zcash.Transaction.V5.decodeExact_view_iff _ _).mpr wire
    have computed := (digest_independent_iff hash context (viewSource_of_exact wire) signature).mpr semantic
    simp [decodeExact, parsed, computed]

end Zcash.Transaction.SignatureDigest.V5
