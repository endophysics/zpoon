module

public import Zcash.Transaction.SignatureDigest.V6.Proofs
public import Zcash.Transaction.Identity.V6.Exec

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V6

open Zcash.Encoding.Fields
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V5
open Zcash.Transaction.Transparent.Wire (InputView OutputView)

/-- Ordered original transparent fields relevant to the aggregate prevout and
sequence leaves.  Script signatures and their source coordinates are excluded. -/
def inputEffects (view : Zcash.Transaction.V6.View) :=
  view.inputs.map fun input => (input.previousOutput, input.sequence)

/-- Materialized transparent outputs preserve the raw signed amount and outer
script framing source, including negative but representable raw values. -/
def outputEffects (view : Zcash.Transaction.V6.View) :=
  view.outputs.map (OutputView.materialize view.bytes)

private theorem by_prevouts {left right : Zcash.Transaction.V6.View}
    (inputs : inputEffects left = inputEffects right) :
    Zcash.Transaction.Digest.V5.prevoutsNode left.inputs =
      Zcash.Transaction.Digest.V5.prevoutsNode right.inputs := by
  have points : left.inputs.map InputView.previousOutput = right.inputs.map InputView.previousOutput := by
    simpa [inputEffects, List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) inputs
  simp only [Zcash.Transaction.Digest.V5.prevoutsNode,
    Zcash.Transaction.Digest.V5.prevouts_message_eq_of_inputs points]

private theorem by_sequences {left right : Zcash.Transaction.V6.View}
    (inputs : inputEffects left = inputEffects right) :
    Zcash.Transaction.Digest.V5.sequenceNode left.inputs =
      Zcash.Transaction.Digest.V5.sequenceNode right.inputs := by
  have sequences : left.inputs.map InputView.sequence = right.inputs.map InputView.sequence := by
    simpa [inputEffects, List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) inputs
  simp only [Zcash.Transaction.Digest.V5.sequenceNode,
    Zcash.Transaction.Digest.V5.sequence_message_eq_of_inputs sequences]

private theorem by_outputs {left right : Zcash.Transaction.V6.View}
    (outputs : outputEffects left = outputEffects right) :
    Zcash.Transaction.Digest.V5.outputsNode left.bytes left.outputs =
      Zcash.Transaction.Digest.V5.outputsNode right.bytes right.outputs := by
  simp only [Zcash.Transaction.Digest.V5.outputsNode,
    Zcash.Transaction.Digest.V5.outputs_message_eq_of_outputs outputs]

/-- This premise transports the selected transparent ordinal across insertion or
reordering.  It is distinct from hash-mode selection and binds each side to its
own complete resolved-output vector. -/
structure OrdinalTransport (left right : Zcash.Transaction.V6.View)
    (leftContext rightContext : Context) (leftIndex rightIndex : Nat) (tag : Int) : Prop where
  leftTarget : leftContext.target = .transparent leftIndex tag
  rightTarget : rightContext.target = .transparent rightIndex tag
  selected : ∃ leftInput rightInput leftOutput rightOutput,
    left.inputs[leftIndex]? = some leftInput ∧
      right.inputs[rightIndex]? = some rightInput ∧
        leftContext.previousOutputs[leftIndex]? = some leftOutput ∧
          rightContext.previousOutputs[rightIndex]? = some rightOutput ∧
            leftInput.previousOutput = rightInput.previousOutput ∧
              leftInput.sequence = rightInput.sequence ∧
                leftOutput.value = rightOutput.value ∧
                  leftOutput.scriptPubKey = rightOutput.scriptPubKey

/-- A transported selected input determines the same selected-input leaf even
when its ordinal differs between the two original transactions. -/
theorem OrdinalTransport.selectedInputNode_eq {left right : Zcash.Transaction.V6.View}
    {leftContext rightContext : Context} {leftIndex rightIndex : Nat} {tag : Int}
    (transport : OrdinalTransport left right leftContext rightContext leftIndex rightIndex tag) :
    selectedInputNode left leftContext leftIndex =
      selectedInputNode right rightContext rightIndex := by
  obtain ⟨leftInput, rightInput, leftOutput, rightOutput, leftInputAt, rightInputAt,
    leftOutputAt, rightOutputAt, outpoint, sequence, value, scriptPubKey⟩ := transport.selected
  change left.common.inputs[leftIndex]? = some leftInput at leftInputAt
  change right.common.inputs[rightIndex]? = some rightInput at rightInputAt
  simp [selectedInputNode, selectedInputMessage,
    Zcash.Transaction.SignatureDigest.V5.selectedInputMessage, leftInputAt, rightInputAt,
    leftOutputAt, rightOutputAt, outpoint, sequence, value, scriptPubKey]

/-- Exact leaf agreement for a transported ordinary transparent signing request.
The `inputs` premise is deliberately retained for NONE and SINGLE: those modes
do not suppress aggregate sequences. -/
structure RawModeAgreement (left right : Zcash.Transaction.V6.View)
    (leftContext rightContext : Context) (leftIndex rightIndex : Nat) (tag : Int) : Prop where
  leftOrdinary : isCoinbase left = false ∧ left.inputs.isEmpty = false
  rightOrdinary : isCoinbase right = false ∧ right.inputs.isEmpty = false
  ordinal : OrdinalTransport left right leftContext rightContext leftIndex rightIndex tag
  inputs : ¬AnyoneCanPay tag → inputEffects left = inputEffects right
  previous : ¬AnyoneCanPay tag → leftContext.previousOutputs = rightContext.previousOutputs
  outputs : ¬NoneMode tag →
    if SingleMode tag then (outputEffects left)[leftIndex]? = (outputEffects right)[rightIndex]?
    else outputEffects left = outputEffects right

private theorem outputs_by_mode {left right : Zcash.Transaction.V6.View} {leftIndex rightIndex : Nat}
    {tag : Int}
    (same : ¬NoneMode tag →
      if SingleMode tag then (outputEffects left)[leftIndex]? = (outputEffects right)[rightIndex]?
      else outputEffects left = outputEffects right) :
    outputsSignatureNode left leftIndex tag = outputsSignatureNode right rightIndex tag := by
  by_cases noneMode : NoneMode tag
  · simp [outputsSignatureNode, noneMode]
  · have agreed := same noneMode
    by_cases single : SingleMode tag
    · simp only [single, ite_true, outputEffects, List.getElem?_map] at agreed
      cases leftAt : left.outputs[leftIndex]? <;> cases rightAt : right.outputs[rightIndex]? <;>
        simp [leftAt, rightAt] at agreed
      · simp [outputsSignatureNode, noneMode, single, leftAt, rightAt]
      · rename_i leftOutput rightOutput
        have matched : [leftOutput].map (OutputView.materialize left.bytes) =
            [rightOutput].map (OutputView.materialize right.bytes) := by
          simp [agreed]
        have message := Zcash.Transaction.Digest.V5.outputs_message_eq_of_outputs matched
        simp [outputsSignatureNode, noneMode, single, leftAt, rightAt,
          Zcash.Transaction.Digest.V5.outputsNode, message]
    · have outputs : outputEffects left = outputEffects right := by simpa [single] using agreed
      simp [outputsSignatureNode, noneMode, single, by_outputs outputs]

/-- Precise context-preserving mode selection gives the same context-selected
transparent child.  Under ANYONECANPAY the complete vector is still checked,
but only the transported selected entry reaches this branch. -/
theorem RawModeAgreement.transparent_eq {left right : Zcash.Transaction.V6.View}
    {leftContext rightContext : Context} {leftIndex rightIndex : Nat} {tag : Int}
    (same : RawModeAgreement left right leftContext rightContext leftIndex rightIndex tag) :
    transparentSignatureNode left leftContext = transparentSignatureNode right rightContext := by
  have selected := same.ordinal.selectedInputNode_eq
  have outputs := outputs_by_mode same.outputs
  by_cases acp : AnyoneCanPay tag
  · simp [transparentSignatureNode, same.leftOrdinary.1, same.leftOrdinary.2,
      same.rightOrdinary.1, same.rightOrdinary.2, ordinaryTransparentSignatureNode,
      same.ordinal.leftTarget, same.ordinal.rightTarget, selected, outputs,
      prevoutsSignatureNode, sequencesSignatureNode, amountsSignatureNode, scriptsSignatureNode,
      anyoneCanPay, acp]
  · have points := by_prevouts (same.inputs acp)
    have sequences := by_sequences (same.inputs acp)
    simp [transparentSignatureNode, same.leftOrdinary.1, same.leftOrdinary.2,
      same.rightOrdinary.1, same.rightOrdinary.2, ordinaryTransparentSignatureNode,
      same.ordinal.leftTarget, same.ordinal.rightTarget, selected, outputs,
      prevoutsSignatureNode, sequencesSignatureNode, amountsSignatureNode, scriptsSignatureNode,
      anyoneCanPay, acp, points, sequences, same.previous acp]

private theorem coinbase_from_effects (view : Zcash.Transaction.V6.View) :
    isCoinbase view = (match inputEffects view with
      | [effect] => effect.1.isNull
      | _ => false) := by
  cases inputs : view.inputs with
  | nil => simp [isCoinbase, inputEffects, inputs]
  | cons input rest => cases rest <;> simp [isCoinbase, inputEffects, inputs]

private theorem sameCoinbase {left right : Zcash.Transaction.V6.View}
    (inputs : inputEffects left = inputEffects right) : isCoinbase left = isCoinbase right := by
  rw [coinbase_from_effects left, coinbase_from_effects right, inputs]

/-- Original outpoints and effect-vector lengths determine eligibility for a
fixed context independently of original signature bytes or source coordinates. -/
theorem contextValid_of_sameEffects {left right : Zcash.Transaction.V6.View} {context : Context}
    (inputs : inputEffects left = inputEffects right) (outputs : outputEffects left = outputEffects right)
    (valid : ContextValid left context) : ContextValid right context := by
  have inputLen : left.inputs.length = right.inputs.length := by
    simpa [inputEffects] using congrArg List.length inputs
  have outputLen : left.outputs.length = right.outputs.length := by
    simpa [outputEffects] using congrArg List.length outputs
  have empty : left.inputs.isEmpty = right.inputs.isEmpty := by
    simpa [inputEffects] using congrArg List.isEmpty inputs
  simpa only [ContextValid, sameCoinbase inputs, inputLen, outputLen, empty] using valid

/-- The context-selected transparent child is fixed by the ordered wire effects
and one checked context. For SINGLE the output still belongs to that input
ordinal; for ACP only the selected entry is used. -/
theorem transparent_eq_of_sameEffects {left right : Zcash.Transaction.V6.View} {context : Context}
    (inputs : inputEffects left = inputEffects right) (outputs : outputEffects left = outputEffects right)
    (effects : Zcash.Transaction.Digest.V6.transparentNode left = Zcash.Transaction.Digest.V6.transparentNode right)
    (valid : ContextValid left context) :
    transparentSignatureNode left context = transparentSignatureNode right context := by
  have rightValid := contextValid_of_sameEffects inputs outputs valid
  cases target : context.target with
  | shielded =>
      have empty : left.inputs.isEmpty = right.inputs.isEmpty := by
        simpa [inputEffects] using congrArg List.isEmpty inputs
      have special : (isCoinbase left || left.inputs.isEmpty) = (isCoinbase right || right.inputs.isEmpty) := by
        rw [sameCoinbase inputs, empty]
      by_cases useEffect : (isCoinbase right || right.inputs.isEmpty) = true
      · simp [transparentSignatureNode, special, useEffect, effects]
      · simp [transparentSignatureNode, special, useEffect, ordinaryTransparentSignatureNode,
          target, by_prevouts inputs, by_sequences inputs, by_outputs outputs]
  | transparent index tag =>
      simp only [ContextValid, target] at valid rightValid
      obtain ⟨leftCoinbase, leftEmpty, leftBound, _, vectorLength, _, _⟩ := valid
      obtain ⟨rightCoinbase, rightEmpty, rightBound, _, _, _, _⟩ := rightValid
      have previousBound : index < context.previousOutputs.length := vectorLength ▸ leftBound
      let a := left.inputs[index]
      let b := right.inputs[index]
      let previous := context.previousOutputs[index]
      have leftAt : left.inputs[index]? = some a := List.getElem?_eq_getElem leftBound
      have rightAt : right.inputs[index]? = some b := List.getElem?_eq_getElem rightBound
      have previousAt : context.previousOutputs[index]? = some previous := List.getElem?_eq_getElem previousBound
      have fields : a.previousOutput = b.previousOutput ∧ a.sequence = b.sequence := by
        have matched := congrArg (fun values => values[index]?) inputs
        simpa only [inputEffects, List.getElem?_map, leftAt, rightAt, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] using matched
      have agreement : RawModeAgreement left right context context index index tag := {
        leftOrdinary := ⟨leftCoinbase, leftEmpty⟩
        rightOrdinary := ⟨rightCoinbase, rightEmpty⟩
        ordinal := ⟨target, target, ⟨a, b, previous, previous, leftAt, rightAt, previousAt, previousAt,
          fields.1, fields.2, rfl, rfl⟩⟩
        inputs := fun _ => inputs
        previous := fun _ => rfl
        outputs := fun _ => by rw [outputs]; split <;> rfl }
      exact agreement.transparent_eq

/-- The V6 effect dependencies which must remain fixed.  Ironwood is explicit,
so transparent hash modes cannot opt out of any V6 shielded pool. -/
structure EffectAgreement (left right : Zcash.Transaction.V6.View) : Prop where
  branch : left.branchId = right.branchId
  header : Zcash.Transaction.Digest.V6.headerNode left = Zcash.Transaction.Digest.V6.headerNode right
  sapling : Zcash.Transaction.Digest.V6.saplingNode left = Zcash.Transaction.Digest.V6.saplingNode right
  orchard : Zcash.Transaction.Digest.V6.orchardNode left = Zcash.Transaction.Digest.V6.orchardNode right
  ironwood : Zcash.Transaction.Digest.V6.ironwoodNode left = Zcash.Transaction.Digest.V6.ironwoodNode right

/-- Authorization-only variation preserves a signature tree only under fixed
checked contexts and named V6 effect dependencies. -/
structure AuthorizationInvariant (left right : Zcash.Transaction.V6.View)
    (leftContext rightContext : Context) : Prop where
  effects : EffectAgreement left right
  transparent : transparentSignatureNode left leftContext =
    transparentSignatureNode right rightContext

/-- Equality of named V6 dependencies gives syntactic tree equality; no
collision-resistance premise is used. -/
theorem AuthorizationInvariant.tree_eq {left right : Zcash.Transaction.V6.View}
    {leftContext rightContext : Context} (leftValid : ContextValid left leftContext)
    (rightValid : ContextValid right rightContext)
    (same : AuthorizationInvariant left right leftContext rightContext) :
    tree left leftContext = tree right rightContext := by
  have leftChecked := checkContext_of_valid left leftContext leftValid
  have rightChecked := checkContext_of_valid right rightContext rightValid
  cases transparent : transparentSignatureNode right rightContext with
  | error error =>
      have leftFailed : transparentSignatureNode left leftContext = .error error :=
        same.transparent.trans transparent
      simp [tree, leftChecked, rightChecked, leftFailed, transparent, Except.bind, Except.map, Functor.map]
  | ok node =>
      simp [tree, leftChecked, rightChecked, same.transparent, transparent, signatureRoot,
        same.effects.branch, same.effects.header, same.effects.sapling, same.effects.orchard,
        same.effects.ironwood]

/-- Authorization-only signature-digest invariance is semantic equality of the
constructed V6 trees, not a cryptographic assumption. -/
theorem AuthorizationInvariant.digest_eq (hash : Interpretation)
    {left right : Zcash.Transaction.V6.View} {leftContext rightContext : Context}
    (leftValid : ContextValid left leftContext) (rightValid : ContextValid right rightContext)
    (same : AuthorizationInvariant left right leftContext rightContext) :
    digest hash left leftContext = digest hash right rightContext := by
  rw [digest, digest, same.tree_eq leftValid rightValid]

/-- Mode-specific noninterference makes the ordinary classification, checked
contexts, transported ordinal, and selected mode visible rather than treating
a final digest equality as a premise. -/
structure ModeNoninterference (left right : Zcash.Transaction.V6.View)
    (leftContext rightContext : Context) : Prop where
  effects : EffectAgreement left right
  selection : ∃ leftIndex rightIndex tag,
    (NoneMode tag ∨ SingleMode tag ∨ AnyoneCanPay tag) ∧
      RawModeAgreement left right leftContext rightContext leftIndex rightIndex tag

/-- NONE, SINGLE, and ANYONECANPAY each preserve the V6 signing tree under the
precise leaf and ordinal-transport hypotheses in `ModeNoninterference`. -/
theorem ModeNoninterference.tree_eq {left right : Zcash.Transaction.V6.View}
    {leftContext rightContext : Context} (leftValid : ContextValid left leftContext)
    (rightValid : ContextValid right rightContext)
    (same : ModeNoninterference left right leftContext rightContext) :
    tree left leftContext = tree right rightContext := by
  obtain ⟨_, _, _, _, leaves⟩ := same.selection
  exact AuthorizationInvariant.tree_eq leftValid rightValid
    ⟨same.effects, leaves.transparent_eq⟩

/-- The corresponding mode-specific noninterference result holds under every
supplied ideal BLAKE2b interpretation. -/
theorem ModeNoninterference.digest_eq (hash : Interpretation)
    {left right : Zcash.Transaction.V6.View} {leftContext rightContext : Context}
    (leftValid : ContextValid left leftContext) (rightValid : ContextValid right rightContext)
    (same : ModeNoninterference left right leftContext rightContext) :
    digest hash left leftContext = digest hash right rightContext := by
  rw [digest, digest, same.tree_eq leftValid rightValid]

/-- Shielded signing of a full-null coinbase or input-free V6 transaction uses
the TxID-equivalent transparent effect child, retaining any transparent outputs.
No transparent spend target can be valid for either classification. -/
theorem shielded_special_transparent {view : Zcash.Transaction.V6.View} {context : Context}
    (valid : ContextValid view context) (target : context.target = .shielded)
    (special : isCoinbase view || view.inputs.isEmpty) :
    transparentSignatureNode view context = .ok (Zcash.Transaction.Digest.V6.transparentNode view) := by
  simp [transparentSignatureNode, special]

theorem transparent_target_invalid_for_special {view : Zcash.Transaction.V6.View} {context : Context}
    {index : Nat} {tag : Int} (target : context.target = .transparent index tag)
    (special : isCoinbase view || view.inputs.isEmpty) :
    ¬ ContextValid view context := by
  intro valid
  simp only [ContextValid, target] at valid
  obtain ⟨notCoinbase, nonempty, _, _, _, _, _⟩ := valid
  simp [notCoinbase, nonempty] at special

/-- Coinbase and input-free shielded signing compute the V6 TxID bytes, not
an authorization commitment. Distinct transport role tags do not enter a
BLAKE2b preimage. -/
theorem shielded_special_digest_eq_txid (hash : Interpretation) {view : Zcash.Transaction.V6.View}
    {context : Context} (valid : ContextValid view context) (target : context.target = .shielded)
    (special : isCoinbase view || view.inputs.isEmpty) :
    digest hash view context = .ok ⟨(Zcash.Transaction.Identity.V6.digest hash view).raw⟩ := by
  have checked := checkContext_of_valid view context valid
  have transparent := shielded_special_transparent valid target special
  have built : tree view context = .ok (signatureRoot view (Zcash.Transaction.Digest.V6.transparentNode view)) := by
    simp [tree, checked, transparent, bind, Except.bind, pure, Except.pure]
  simp [digest, built, bind, Except.bind, pure, Except.pure]
  rfl

end Zcash.Transaction.SignatureDigest.V6
