module

public import Zcash.Transaction.Identity.V5.Properties
public import Zcash.Transaction.SignatureDigest.V5.RefinementProofs

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V5

open Zcash.Encoding.Fields Zcash.Primitives.Blake2b256 Zcash.Transaction.Digest.V5 Zcash.Types
open Zcash.Transaction.Transparent.Wire (InputView OutputView)

/-- Ordered original signing fields; a change to scriptSig need not preserve
its source coordinates or the surrounding Script request. -/
def inputEffects (view : Zcash.Transaction.V5.View) :=
  view.inputs.map fun input => (input.previousOutput, input.sequence)

def outputEffects (view : Zcash.Transaction.V5.View) :=
  view.outputs.map (OutputView.materialize view.bytes)

private theorem by_prevouts {left right : Zcash.Transaction.V5.View}
    (inputs : inputEffects left = inputEffects right) : prevoutsNode left.inputs = prevoutsNode right.inputs := by
  have points : left.inputs.map InputView.previousOutput = right.inputs.map InputView.previousOutput := by
    simpa [inputEffects, List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) inputs
  simp only [prevoutsNode, prevouts_message_eq_of_inputs points]

private theorem by_sequences {left right : Zcash.Transaction.V5.View}
    (inputs : inputEffects left = inputEffects right) : sequenceNode left.inputs = sequenceNode right.inputs := by
  have sequences : left.inputs.map InputView.sequence = right.inputs.map InputView.sequence := by
    simpa [inputEffects, List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) inputs
  simp only [sequenceNode, sequence_message_eq_of_inputs sequences]

private theorem by_outputs {left right : Zcash.Transaction.V5.View}
    (outputs : outputEffects left = outputEffects right) :
    outputsNode left.bytes left.outputs = outputsNode right.bytes right.outputs := by
  simp only [outputsNode, outputs_message_eq_of_outputs outputs]

/-- The selected indices may differ after input/output insertion or reordering.
Unselected inputs and resolved coins agree only without ANYONECANPAY. NONE has
no output premise; SINGLE retains just the corresponding source output. -/
structure RawModeAgreement (left right : Zcash.Transaction.V5.View) (leftContext rightContext : Context)
    (leftIndex rightIndex : Nat) (tag : Int) : Prop where
  selected : SelectedInputAssociation left right leftContext rightContext leftIndex rightIndex
  inputs : ¬AnyoneCanPay tag → inputEffects left = inputEffects right
  previous : ¬AnyoneCanPay tag → leftContext.previousOutputs = rightContext.previousOutputs
  outputs : ¬NoneMode tag →
    if SingleMode tag then (outputEffects left)[leftIndex]? = (outputEffects right)[rightIndex]?
    else outputEffects left = outputEffects right

private theorem outputs_by_mode {left right : Zcash.Transaction.V5.View} {li ri : Nat} {tag : Int}
    (same : ¬NoneMode tag → if SingleMode tag then (outputEffects left)[li]? = (outputEffects right)[ri]?
      else outputEffects left = outputEffects right) :
    outputsSignatureNode left li tag = outputsSignatureNode right ri tag := by
  by_cases noneMode : NoneMode tag
  · simp [outputsSignatureNode, noneMode]
  · have agreed := same noneMode
    by_cases single : SingleMode tag
    · simp only [single, ite_true, outputEffects, List.getElem?_map] at agreed
      cases lp : left.outputs[li]? <;> cases rp : right.outputs[ri]? <;> simp [lp, rp] at agreed
      · simp [outputsSignatureNode, noneMode, single, lp, rp]
      · rename_i l r
        have matched : [l].map (OutputView.materialize left.bytes) = [r].map (OutputView.materialize right.bytes) := by
          simp [agreed]
        have msg := outputs_message_eq_of_outputs matched
        simp [outputsSignatureNode, noneMode, single, lp, rp, outputsNode, msg]
    · have outputs : outputEffects left = outputEffects right := by simpa [single] using agreed
      simp [outputsSignatureNode, noneMode, single, by_outputs outputs]

private theorem ordinary_domain {view : Zcash.Transaction.V5.View} {context : Context} {i : Nat} {tag : Int}
    (valid : ContextValid view context) (target : context.target = .transparent i tag) :
    (isCoinbase view || view.inputs.isEmpty) = false := by
  simp only [ContextValid, target] at valid
  simp [valid.1, valid.2.1]

private theorem RawModeAgreement.transparent_eq {left right : Zcash.Transaction.V5.View}
    {leftContext rightContext : Context} {li ri : Nat} {tag : Int}
    (same : RawModeAgreement left right leftContext rightContext li ri tag)
    (lv : ContextValid left leftContext) (rv : ContextValid right rightContext)
    (lt : leftContext.target = .transparent li tag) (rt : rightContext.target = .transparent ri tag) :
    transparentSignatureNode left leftContext = transparentSignatureNode right rightContext := by
  have selected := same.selected.node_eq
  have outputs := outputs_by_mode same.outputs
  by_cases acp : AnyoneCanPay tag
  · simp [transparentSignatureNode, ordinary_domain lv lt, ordinary_domain rv rt,
      ordinaryTransparentSignatureNode, lt, rt, selected, outputs, prevoutsSignatureNode,
      sequencesSignatureNode, amountsSignatureNode, scriptsSignatureNode, anyoneCanPay, acp]
  · have points := by_prevouts (same.inputs acp)
    have seqs := by_sequences (same.inputs acp)
    simp [transparentSignatureNode, ordinary_domain lv lt, ordinary_domain rv rt,
      ordinaryTransparentSignatureNode, lt, rt, selected, outputs, prevoutsSignatureNode,
      sequencesSignatureNode, amountsSignatureNode, scriptsSignatureNode, anyoneCanPay, acp,
      points, seqs, same.previous acp]

/-- Precise NONE/SINGLE/ANYONECANPAY noninterference of the whole signed tree,
under equal header/shielded dependencies and checked ordinary signing contexts. -/
theorem RawModeAgreement.digest_eq (hash : Interpretation) {left right : Zcash.Transaction.V5.View}
    {leftContext rightContext : Context} {li ri : Nat} {tag : Int}
    (same : RawModeAgreement left right leftContext rightContext li ri tag)
    (lv : ContextValid left leftContext) (rv : ContextValid right rightContext)
    (lt : leftContext.target = .transparent li tag) (rt : rightContext.target = .transparent ri tag)
    (branch : left.branchId = right.branchId) (header : headerNode left = headerNode right)
    (sapling : saplingNode left = saplingNode right) (orchard : orchardNode left = orchardNode right) :
    digest hash left leftContext = digest hash right rightContext := by
  simp [digest, tree, checkContext_of_valid _ _ lv, checkContext_of_valid _ _ rv,
    same.transparent_eq lv rv lt rt, signatureRoot, branch, header, sapling, orchard]

private def coinbasePoints : List OutPoint → Bool
  | [point] => point.isNull
  | _ => false

private theorem coinbase_from_points (view : Zcash.Transaction.V5.View) :
    isCoinbase view = coinbasePoints (view.inputs.map InputView.previousOutput) := by
  cases xs : view.inputs with
  | nil => simp [isCoinbase, coinbasePoints, xs]
  | cons input rest => cases rest <;> simp [isCoinbase, coinbasePoints, xs]

private theorem transparent_eq_of_fields {left right : Zcash.Transaction.V5.View} {context : Context}
    (lv : ContextValid left context) (rv : ContextValid right context)
    (payload : Fields.effectPayload left = Fields.effectPayload right) :
    transparentSignatureNode left context = transparentSignatureNode right context := by
  have inputs : inputEffects left = inputEffects right := by
    simpa [inputEffects, Fields.effectPayload, List.map_map, Function.comp_def] using
      congrArg (List.map (fun x : Fields.TransparentInputEffect => (x.previousOutput, x.sequence)))
        (congrArg Fields.EffectPayload.inputs payload)
  have outputs : outputEffects left = outputEffects right := congrArg Fields.EffectPayload.outputs payload
  have points : left.inputs.map InputView.previousOutput = right.inputs.map InputView.previousOutput := by
    simpa [inputEffects, List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) inputs
  have coinbase : isCoinbase left = isCoinbase right := by rw [coinbase_from_points, coinbase_from_points, points]
  have empty : left.inputs.isEmpty = right.inputs.isEmpty := by
    simpa [inputEffects] using congrArg List.isEmpty inputs
  cases special : (isCoinbase right || right.inputs.isEmpty) with
  | true => simp [transparentSignatureNode, coinbase, empty, special, transparentNode_eq_of_effectPayload payload]
  | false =>
    cases target : context.target with
    | shielded =>
      simp [transparentSignatureNode, coinbase, empty, special, ordinaryTransparentSignatureNode, target,
        by_prevouts inputs, by_sequences inputs, by_outputs outputs]
    | transparent index tag =>
      have inside : index < left.inputs.length ∧ context.previousOutputs.length = left.inputs.length := by
        simp only [ContextValid, target] at lv
        exact ⟨lv.2.2.1, lv.2.2.2.2.1⟩
      have indexed : (inputEffects left)[index]? = (inputEffects right)[index]? := congrArg (·[index]?) inputs
      let leftInput := left.inputs[index]
      have leftAt : left.inputs[index]? = some leftInput := List.getElem?_eq_some_iff.mpr ⟨inside.1, rfl⟩
      cases rightAt : right.inputs[index]? with
      | none => simp [inputEffects, List.getElem?_map, leftAt, rightAt] at indexed
      | some rightInput =>
        have selected : leftInput.previousOutput = rightInput.previousOutput ∧ leftInput.sequence = rightInput.sequence := by
          simpa [inputEffects, List.getElem?_map, leftAt, rightAt] using indexed
        have previousInside : index < context.previousOutputs.length := inside.2.symm ▸ inside.1
        let previous := context.previousOutputs[index]
        have previousAt : context.previousOutputs[index]? = some previous := List.getElem?_eq_some_iff.mpr ⟨previousInside, rfl⟩
        have agreement : RawModeAgreement left right context context index index tag := by
          refine ⟨⟨leftInput, rightInput, previous, previous, leftAt, rightAt, previousAt, previousAt,
            selected.1, selected.2, rfl, rfl⟩, fun _ => inputs, fun _ => rfl, ?_⟩
          intro _
          rw [outputs]
          split <;> rfl
        exact agreement.transparent_eq lv rv target target

/-- Retaining the selected V5 effect fields and the entire checked signing
context preserves the digest even if excluded authorization bytes change. -/
theorem digest_eq_of_effectPayload (hash : Interpretation) {lc ln rc rn : Cursor}
    {left right : Zcash.Transaction.V5.View} {context : Context}
    (leftWire : Zcash.Transaction.V5.ViewWireSpec lc left ln)
    (rightWire : Zcash.Transaction.V5.ViewWireSpec rc right rn)
    (lv : ContextValid left context) (rv : ContextValid right context)
    (same : Fields.effectPayload left = Fields.effectPayload right) :
    digest hash left context = digest hash right context := by
  exact AuthorizationInvariant.digest_eq hash lv rv
    ⟨congrArg Fields.EffectPayload.branchId same, headerNode_eq_of_effectPayload same,
      saplingNode_eq_of_effectPayload same, orchardNode_eq_of_effectPayload leftWire rightWire same,
      transparent_eq_of_fields lv rv same⟩

end Zcash.Transaction.SignatureDigest.V5
