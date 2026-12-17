module
import all Init.Data.String.Defs

public import Zcash.Transaction.Digest.V6.FieldsReconstruction
public import Zcash.Transaction.Identity.V6.Proofs

@[expose] public section

namespace Zcash.Transaction.Digest.V6.Fields

open Zcash.Encoding.Fields

/-- The explicit hypothesis needed when reanchoring a V6 source: all selected
effects remain fixed. It deliberately says nothing about proof validity or
authorization admissibility of the replacement. -/
def EffectPreservingReanchoring (left right : Zcash.Transaction.V6.View) : Prop :=
  effectPayload left = effectPayload right
/-- Equality of selected V6 effects fixes the original header words used by
the effect-root personalization and header message. -/
theorem header_eq_of_effectPayload {left right : Zcash.Transaction.V6.View}
    (same : effectPayload left = effectPayload right) :
    left.version = right.version ∧ left.groupId = right.groupId ∧
      left.branchId = right.branchId ∧ left.lockTime = right.lockTime ∧
        left.expiryHeight = right.expiryHeight := by
  exact ⟨congrArg EffectPayload.version same, congrArg EffectPayload.groupId same,
    congrArg EffectPayload.branchId same, congrArg EffectPayload.lockTime same,
    congrArg EffectPayload.expiryHeight same⟩

/-- Equality of selected effects fixes both transparent effect vectors. -/
theorem transparent_eq_of_effectPayload {left right : Zcash.Transaction.V6.View}
    (same : effectPayload left = effectPayload right) :
    (left.inputs.map fun input => (⟨input.previousOutput, input.sequence⟩ : TransparentInputEffect)) =
        (right.inputs.map fun input => (⟨input.previousOutput, input.sequence⟩ : TransparentInputEffect)) ∧
      left.outputs.map (Zcash.Transaction.Transparent.Wire.OutputView.materialize left.bytes) =
        right.outputs.map (Zcash.Transaction.Transparent.Wire.OutputView.materialize right.bytes) := by
  change
    (effectPayload left).inputs = (effectPayload right).inputs ∧
      (effectPayload left).outputs = (effectPayload right).outputs
  exact ⟨congrArg EffectPayload.inputs same, congrArg EffectPayload.outputs same⟩

/-- Equality of selected effects fixes Sapling's complete effect data while
leaving its authorization-side anchor outside this record. -/
theorem sapling_eq_of_effectPayload {left right : Zcash.Transaction.V6.View}
    (same : effectPayload left = effectPayload right) :
    left.sapling.spends.map (Zcash.Pools.Sapling.WireV5.Spend.View.materialize left.bytes) =
        right.sapling.spends.map (Zcash.Pools.Sapling.WireV5.Spend.View.materialize right.bytes) ∧
      left.sapling.outputs.map (Zcash.Pools.Sapling.WireV5.Output.View.materialize left.bytes) =
        right.sapling.outputs.map (Zcash.Pools.Sapling.WireV5.Output.View.materialize right.bytes) ∧
        left.sapling.balance.map Prod.fst = right.sapling.balance.map Prod.fst := by
  exact ⟨congrArg (fun payload : EffectPayload => payload.sapling.spends) same,
    congrArg (fun payload : EffectPayload => payload.sapling.outputs) same,
    congrArg (fun payload : EffectPayload => payload.sapling.balance) same⟩

/-- The conditional Sapling authorization anchor is selected exactly by the
nonempty-spends condition, which is itself fixed by the effect payload. -/
theorem saplingSpendsEmpty_eq_of_effectPayload {left right : Zcash.Transaction.V6.View}
    (same : effectPayload left = effectPayload right) :
    (left.sapling.spends = []) = (right.sapling.spends = []) := by
  obtain ⟨spends, _, _⟩ := sapling_eq_of_effectPayload same
  simpa only [List.map_eq_nil_iff] using congrArg (· = []) spends

/-- Equality of selected effects fixes the named Orchard and Ironwood effect
data independently; neither conclusion contains an authorization anchor. -/
theorem actionPools_eq_of_effectPayload {left right : Zcash.Transaction.V6.View}
    (same : effectPayload left = effectPayload right) :
    (left.orchard.actions.map (Zcash.Pools.Orchard.WireV5.Action.View.materialize left.bytes) =
        right.orchard.actions.map (Zcash.Pools.Orchard.WireV5.Action.View.materialize right.bytes) ∧
      (left.orchard.tail.map fun tail => (⟨tail.flags, tail.balance⟩ : ActionEffectTail)) =
        (right.orchard.tail.map fun tail => (⟨tail.flags, tail.balance⟩ : ActionEffectTail))) ∧
      left.ironwood.actions.map (Zcash.Pools.Orchard.WireV5.Action.View.materialize left.bytes) =
        right.ironwood.actions.map (Zcash.Pools.Orchard.WireV5.Action.View.materialize right.bytes) ∧
      (left.ironwood.tail.map fun tail => (⟨tail.flags, tail.balance⟩ : ActionEffectTail)) =
        (right.ironwood.tail.map fun tail => (⟨tail.flags, tail.balance⟩ : ActionEffectTail)) := by
  change
    ((effectPayload left).orchard.actions = (effectPayload right).orchard.actions ∧
      (effectPayload left).orchard.tail = (effectPayload right).orchard.tail) ∧
      (effectPayload left).ironwood.actions = (effectPayload right).ironwood.actions ∧
        (effectPayload left).ironwood.tail = (effectPayload right).ironwood.tail
  exact ⟨⟨congrArg (fun payload : EffectPayload => payload.orchard.actions) same,
      congrArg (fun payload : EffectPayload => payload.orchard.tail) same⟩,
    congrArg (fun payload : EffectPayload => payload.ironwood.actions) same,
    congrArg (fun payload : EffectPayload => payload.ironwood.tail) same⟩

/-- Agreement on the original header-and-shielded source projection fixes the
five original header words used by the V6 effect roots. -/
theorem header_eq_of_originalHeaderShieldedEffectAgreement
    {left right : Zcash.Transaction.V6.View}
    (same : OriginalHeaderShieldedEffectAgreement left right) :
    left.version = right.version ∧ left.groupId = right.groupId ∧
      left.branchId = right.branchId ∧ left.lockTime = right.lockTime ∧
        left.expiryHeight = right.expiryHeight := by
  exact ⟨congrArg OriginalHeaderShieldedEffectPayload.version same,
    congrArg OriginalHeaderShieldedEffectPayload.groupId same,
    congrArg OriginalHeaderShieldedEffectPayload.branchId same,
    congrArg OriginalHeaderShieldedEffectPayload.lockTime same,
    congrArg OriginalHeaderShieldedEffectPayload.expiryHeight same⟩

/-- Agreement on the original source projection fixes every Sapling effect
field while retaining the authorization-side anchor outside the relation. -/
theorem sapling_eq_of_originalHeaderShieldedEffectAgreement
    {left right : Zcash.Transaction.V6.View}
    (same : OriginalHeaderShieldedEffectAgreement left right) :
    left.sapling.spends.map (Zcash.Pools.Sapling.WireV5.Spend.View.materialize left.bytes) =
        right.sapling.spends.map (Zcash.Pools.Sapling.WireV5.Spend.View.materialize right.bytes) ∧
      left.sapling.outputs.map (Zcash.Pools.Sapling.WireV5.Output.View.materialize left.bytes) =
        right.sapling.outputs.map (Zcash.Pools.Sapling.WireV5.Output.View.materialize right.bytes) ∧
        left.sapling.balance.map Prod.fst = right.sapling.balance.map Prod.fst := by
  exact ⟨congrArg (fun payload : OriginalHeaderShieldedEffectPayload => payload.sapling.spends) same,
    congrArg (fun payload : OriginalHeaderShieldedEffectPayload => payload.sapling.outputs) same,
    congrArg (fun payload : OriginalHeaderShieldedEffectPayload => payload.sapling.balance) same⟩

/-- Agreement on the original source projection fixes the named Orchard and
Ironwood effects independently, without admitting either authorization anchor. -/
theorem actionPools_eq_of_originalHeaderShieldedEffectAgreement
    {left right : Zcash.Transaction.V6.View}
    (same : OriginalHeaderShieldedEffectAgreement left right) :
    (left.orchard.actions.map (Zcash.Pools.Orchard.WireV5.Action.View.materialize left.bytes) =
        right.orchard.actions.map (Zcash.Pools.Orchard.WireV5.Action.View.materialize right.bytes) ∧
      (left.orchard.tail.map fun tail => (⟨tail.flags, tail.balance⟩ : ActionEffectTail)) =
        (right.orchard.tail.map fun tail => (⟨tail.flags, tail.balance⟩ : ActionEffectTail))) ∧
      left.ironwood.actions.map (Zcash.Pools.Orchard.WireV5.Action.View.materialize left.bytes) =
        right.ironwood.actions.map (Zcash.Pools.Orchard.WireV5.Action.View.materialize right.bytes) ∧
      (left.ironwood.tail.map fun tail => (⟨tail.flags, tail.balance⟩ : ActionEffectTail)) =
        (right.ironwood.tail.map fun tail => (⟨tail.flags, tail.balance⟩ : ActionEffectTail)) := by
  exact ⟨⟨congrArg (fun payload : OriginalHeaderShieldedEffectPayload => payload.orchard.actions) same,
      congrArg (fun payload : OriginalHeaderShieldedEffectPayload => payload.orchard.tail) same⟩,
    congrArg (fun payload : OriginalHeaderShieldedEffectPayload => payload.ironwood.actions) same,
    congrArg (fun payload : OriginalHeaderShieldedEffectPayload => payload.ironwood.tail) same⟩
/-- The T.1 node is determined by the five explicit selected header words. -/
theorem headerNode_eq_of_effectPayload {left right : Zcash.Transaction.V6.View}
    (same : effectPayload left = effectPayload right) :
    Zcash.Transaction.Digest.V6.headerNode left = Zcash.Transaction.Digest.V6.headerNode right := by
  obtain ⟨version, group, branch, lock, expiry⟩ := header_eq_of_effectPayload same
  simp [Zcash.Transaction.Digest.V6.headerNode, Zcash.Transaction.Digest.V6.headerMessage,
    version, group, branch, lock, expiry]

/-- T.1 is fixed by the header fields in the smaller original
header-and-shielded source relation. -/
theorem headerNode_eq_of_originalHeaderShieldedEffectAgreement
    {left right : Zcash.Transaction.V6.View}
    (same : OriginalHeaderShieldedEffectAgreement left right) :
    Zcash.Transaction.Digest.V6.headerNode left = Zcash.Transaction.Digest.V6.headerNode right := by
  obtain ⟨version, group, branch, lock, expiry⟩ :=
    header_eq_of_originalHeaderShieldedEffectAgreement same
  simp [Zcash.Transaction.Digest.V6.headerNode, Zcash.Transaction.Digest.V6.headerMessage,
    version, group, branch, lock, expiry]


/-- T.2 depends only on transparent outpoints, sequences, and materialized
outputs; scripts remain authorization-only data. -/
theorem transparentNode_eq_of_effectPayload {left right : Zcash.Transaction.V6.View}
    (same : effectPayload left = effectPayload right) :
    Zcash.Transaction.Digest.V6.transparentNode left =
      Zcash.Transaction.Digest.V6.transparentNode right := by
  have inputSame := congrArg EffectPayload.inputs same
  have outputSame := congrArg EffectPayload.outputs same
  have points : left.inputs.map Zcash.Transaction.Transparent.Wire.InputView.previousOutput =
      right.inputs.map Zcash.Transaction.Transparent.Wire.InputView.previousOutput := by
    simpa [effectPayload, effectPayloadValue, Zcash.Transaction.V6.View.materialize,
      Zcash.Transaction.V5.View.materialize, List.map_map, Function.comp_def] using
      congrArg (List.map TransparentInputEffect.previousOutput) inputSame
  have sequences : left.inputs.map Zcash.Transaction.Transparent.Wire.InputView.sequence =
      right.inputs.map Zcash.Transaction.Transparent.Wire.InputView.sequence := by
    simpa [effectPayload, effectPayloadValue, Zcash.Transaction.V6.View.materialize,
      Zcash.Transaction.V5.View.materialize, List.map_map, Function.comp_def] using
      congrArg (List.map TransparentInputEffect.sequence) inputSame
  have inputEmpty : (left.inputs = []) = (right.inputs = []) := by
    simpa [effectPayload, effectPayloadValue, Zcash.Transaction.V6.View.materialize,
      Zcash.Transaction.V5.View.materialize, List.map_eq_nil_iff] using
      congrArg (fun values => values = []) inputSame
  have outputEmpty : (left.outputs = []) = (right.outputs = []) := by
    simpa [effectPayload, effectPayloadValue, Zcash.Transaction.V6.View.materialize,
      Zcash.Transaction.V5.View.materialize, List.map_eq_nil_iff] using
      congrArg (fun values => values = []) outputSame
  change Zcash.Transaction.Digest.V5.transparentNode left.common =
    Zcash.Transaction.Digest.V5.transparentNode right.common
  change left.common.inputs.map Zcash.Transaction.Transparent.Wire.InputView.previousOutput =
    right.common.inputs.map Zcash.Transaction.Transparent.Wire.InputView.previousOutput at points
  change left.common.inputs.map Zcash.Transaction.Transparent.Wire.InputView.sequence =
    right.common.inputs.map Zcash.Transaction.Transparent.Wire.InputView.sequence at sequences
  change left.common.outputs.map
    (Zcash.Transaction.Transparent.Wire.OutputView.materialize left.common.bytes) =
      right.common.outputs.map
        (Zcash.Transaction.Transparent.Wire.OutputView.materialize right.common.bytes) at outputSame
  change (left.common.inputs = []) = (right.common.inputs = []) at inputEmpty
  change (left.common.outputs = []) = (right.common.outputs = []) at outputEmpty
  have empty :
      (left.common.inputs = [] ∧ left.common.outputs = []) =
        (right.common.inputs = [] ∧ right.common.outputs = []) := by
    rw [inputEmpty, outputEmpty]
  unfold Zcash.Transaction.Digest.V5.transparentNode
  by_cases leftEmpty : left.common.inputs = [] ∧ left.common.outputs = []
  · have rightEmpty : right.common.inputs = [] ∧ right.common.outputs = [] := Eq.mp empty leftEmpty
    rw [ite_eq_left leftEmpty, ite_eq_left rightEmpty]
  · have rightActive : ¬ (right.common.inputs = [] ∧ right.common.outputs = []) :=
      fun rightEmpty => leftEmpty (Eq.mpr empty rightEmpty)
    rw [ite_eq_right leftEmpty, ite_eq_right rightActive]
    simp only [Zcash.Transaction.Digest.V5.prevoutsNode,
      Zcash.Transaction.Digest.V5.sequenceNode, Zcash.Transaction.Digest.V5.outputsNode,
      Zcash.Transaction.Digest.V5.prevouts_message_eq_of_inputs points,
      Zcash.Transaction.Digest.V5.sequence_message_eq_of_inputs sequences,
      Zcash.Transaction.Digest.V5.outputs_message_eq_of_outputs outputSame]

private abbrev SaplingSpend := Zcash.Pools.Sapling.WireV5.Spend.View
private abbrev SaplingSpendValue := Zcash.Pools.Sapling.WireV5.Spend.Value
private abbrev SaplingOutput := Zcash.Pools.Sapling.WireV5.Output.View
private abbrev SaplingOutputValue := Zcash.Pools.Sapling.WireV5.Output.Value

private def saplingSpendValue (spend : SaplingSpend) : SaplingSpendValue :=
  { cv := spend.cv, nullifier := spend.nullifier, rk := spend.rk }

private abbrev SaplingOutputPieces :=
  Zcash.Types.Hash32 × Zcash.Types.Hash32 × Zcash.Types.Hash32 ×
    ByteArray × ByteArray × ByteArray × ByteArray

private def saplingOutputPiecesFromView (bytes : ByteArray) (output : SaplingOutput) : SaplingOutputPieces :=
  (output.cv, output.cmu, output.ephemeralKey,
    bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 52),
    bytes.extract (output.encCiphertextSpan.start + 52) (output.encCiphertextSpan.start + 564),
    bytes.extract (output.encCiphertextSpan.start + 564) (output.encCiphertextSpan.start + 580),
    output.outCiphertextSpan.extract bytes)

private def saplingOutputPiecesFromValue (output : SaplingOutputValue) : SaplingOutputPieces :=
  (output.cv, output.cmu, output.ephemeralKey, output.encCiphertext.extract 0 52,
    output.encCiphertext.extract 52 564, output.encCiphertext.extract 564 580, output.outCiphertext)

private theorem sapling_output_pieces (bytes : ByteArray) (outputs : List SaplingOutput) :
    outputs.map (saplingOutputPiecesFromView bytes) =
      (outputs.map (Zcash.Pools.Sapling.WireV5.Output.View.materialize bytes)).map
        saplingOutputPiecesFromValue := by
  rw [List.map_map]
  apply List.map_congr_left
  intro output _
  have width : output.encCiphertextSpan.stop = output.encCiphertextSpan.start + 580 := by
    change output.span.start + 676 = (output.span.start + 96) + 580
    rw [Nat.add_assoc]
  simp only [saplingOutputPiecesFromView, saplingOutputPiecesFromValue, Function.comp_apply,
    Zcash.Pools.Sapling.WireV5.Output.View.materialize,
    Zcash.Transaction.Digest.V5.extract_ciphertext_piece _ _ width 0 52 (by decide), Nat.add_zero,
    Zcash.Transaction.Digest.V5.extract_ciphertext_piece _ _ width 52 564 (by decide),
    Zcash.Transaction.Digest.V5.extract_ciphertext_piece _ _ width 564 580 (by decide)]

private def saplingCompactPieces (out : ByteArray) : SaplingOutputPieces → ByteArray
  | (_, cmu, ephemeral, ciphertext, _, _, _) =>
    (Zcash.Transaction.Digest.V5.appendHash
      (Zcash.Transaction.Digest.V5.appendHash out cmu) ephemeral).fastAppend ciphertext

private def saplingMemoPieces (out : ByteArray) : SaplingOutputPieces → ByteArray
  | (_, _, _, _, ciphertext, _, _) => out.fastAppend ciphertext

private def saplingNoncompactPieces (out : ByteArray) : SaplingOutputPieces → ByteArray
  | (cv, _, _, _, _, ciphertext, outgoing) =>
    ((Zcash.Transaction.Digest.V5.appendHash out cv).fastAppend ciphertext).fastAppend outgoing

private theorem sapling_compact_outputs (bytes : ByteArray) (outputs : List SaplingOutput) :
    Zcash.Transaction.Digest.V6.saplingOutputCompactMessage bytes outputs =
      (outputs.map (saplingOutputPiecesFromView bytes)).foldl saplingCompactPieces ByteArray.empty := by
  exact Zcash.Transaction.Digest.V5.foldl_effect_projection (saplingOutputPiecesFromView bytes)
    saplingCompactPieces outputs ByteArray.empty

private theorem sapling_memo_outputs (bytes : ByteArray) (outputs : List SaplingOutput) :
    Zcash.Transaction.Digest.V6.saplingOutputMemoMessage bytes outputs =
      (outputs.map (saplingOutputPiecesFromView bytes)).foldl saplingMemoPieces ByteArray.empty := by
  exact Zcash.Transaction.Digest.V5.foldl_effect_projection (saplingOutputPiecesFromView bytes)
    saplingMemoPieces outputs ByteArray.empty

private theorem sapling_noncompact_outputs (bytes : ByteArray) (outputs : List SaplingOutput) :
    Zcash.Transaction.Digest.V6.saplingOutputNoncompactMessage bytes outputs =
      (outputs.map (saplingOutputPiecesFromView bytes)).foldl saplingNoncompactPieces ByteArray.empty := by
  exact Zcash.Transaction.Digest.V5.foldl_effect_projection (saplingOutputPiecesFromView bytes)
    saplingNoncompactPieces outputs ByteArray.empty

private theorem sapling_spend_compact (spends : List SaplingSpend) :
    Zcash.Transaction.Digest.V6.saplingSpendCompactMessage spends =
      (spends.map saplingSpendValue).foldl
        (fun out spend => Zcash.Transaction.Digest.V5.appendHash out spend.nullifier) ByteArray.empty :=
  Zcash.Transaction.Digest.V5.foldl_effect_projection saplingSpendValue
    (fun out spend => Zcash.Transaction.Digest.V5.appendHash out spend.nullifier) spends ByteArray.empty

private theorem sapling_spend_noncompact (spends : List SaplingSpend) :
    Zcash.Transaction.Digest.V6.saplingSpendNoncompactMessage spends =
      (spends.map saplingSpendValue).foldl
        (fun out spend => Zcash.Transaction.Digest.V5.appendHash
          (Zcash.Transaction.Digest.V5.appendHash out spend.cv) spend.rk) ByteArray.empty :=
  Zcash.Transaction.Digest.V5.foldl_effect_projection saplingSpendValue
    (fun out spend => Zcash.Transaction.Digest.V5.appendHash
      (Zcash.Transaction.Digest.V5.appendHash out spend.cv) spend.rk) spends ByteArray.empty

private theorem sapling_form (view : Zcash.Transaction.V6.View) :
    Zcash.Transaction.Digest.V6.saplingNode view =
      if view.sapling.spends = [] ∧ view.sapling.outputs = [] then
        Zcash.Transaction.Digest.V5.Node.leaf .v5Sapling
          (Zcash.Transaction.Digest.V5.domain "ZTxIdSaplingHash") ByteArray.empty
      else match view.sapling.balance.map Prod.fst with
        | none => Zcash.Transaction.Digest.V5.Node.leaf .v5Sapling
          (Zcash.Transaction.Digest.V5.domain "ZTxIdSaplingHash") ByteArray.empty
        | some balance => Zcash.Transaction.Digest.V6.Node.parent .v5Sapling
          (Zcash.Transaction.Digest.V5.domain "ZTxIdSaplingHash")
          [Zcash.Transaction.Digest.V6.saplingSpendsNode view,
            Zcash.Transaction.Digest.V6.saplingOutputsNode view]
          (suffix := appendI64 ByteArray.empty balance) := by
  cases balance : view.sapling.balance with
  | none => simp [Zcash.Transaction.Digest.V6.saplingNode, balance]
  | some value =>
      cases value
      simp [Zcash.Transaction.Digest.V6.saplingNode, balance]

/-- The V6 Sapling effect node is determined by its three shielded source
facts; its shared anchor is authorization-only in V6. -/
private theorem saplingNode_eq_of_saplingFacts {left right : Zcash.Transaction.V6.View}
    (spends :
      left.sapling.spends.map (Zcash.Pools.Sapling.WireV5.Spend.View.materialize left.bytes) =
        right.sapling.spends.map (Zcash.Pools.Sapling.WireV5.Spend.View.materialize right.bytes))
    (outputs :
      left.sapling.outputs.map (Zcash.Pools.Sapling.WireV5.Output.View.materialize left.bytes) =
        right.sapling.outputs.map (Zcash.Pools.Sapling.WireV5.Output.View.materialize right.bytes))
    (balances : left.sapling.balance.map Prod.fst = right.sapling.balance.map Prod.fst) :
    Zcash.Transaction.Digest.V6.saplingNode left = Zcash.Transaction.Digest.V6.saplingNode right := by
  have spendsEmpty : (left.sapling.spends = []) = (right.sapling.spends = []) := by
    simpa only [List.map_eq_nil_iff] using congrArg (· = []) spends
  have outputsEmpty : (left.sapling.outputs = []) = (right.sapling.outputs = []) := by
    simpa only [List.map_eq_nil_iff] using congrArg (· = []) outputs
  have compactSpends :
      Zcash.Transaction.Digest.V6.saplingSpendCompactMessage left.sapling.spends =
        Zcash.Transaction.Digest.V6.saplingSpendCompactMessage right.sapling.spends := by
    rw [sapling_spend_compact, sapling_spend_compact]
    have spendValues :
        left.sapling.spends.map saplingSpendValue =
          right.sapling.spends.map saplingSpendValue := by
      change left.sapling.spends.map saplingSpendValue =
        right.sapling.spends.map saplingSpendValue at spends
      exact spends
    rw [spendValues]
  have noncompactSpends :
      Zcash.Transaction.Digest.V6.saplingSpendNoncompactMessage left.sapling.spends =
        Zcash.Transaction.Digest.V6.saplingSpendNoncompactMessage right.sapling.spends := by
    rw [sapling_spend_noncompact, sapling_spend_noncompact]
    have spendValues :
        left.sapling.spends.map saplingSpendValue =
          right.sapling.spends.map saplingSpendValue := by
      change left.sapling.spends.map saplingSpendValue =
        right.sapling.spends.map saplingSpendValue at spends
      exact spends
    rw [spendValues]
  have spendNodes :
      Zcash.Transaction.Digest.V6.saplingSpendsNode left =
        Zcash.Transaction.Digest.V6.saplingSpendsNode right := by
    cases leftSpends : left.sapling.spends with
    | nil =>
        have rightSpends : right.sapling.spends = [] := Eq.mp spendsEmpty leftSpends
        simp [Zcash.Transaction.Digest.V6.saplingSpendsNode, leftSpends, rightSpends]
    | cons spend rest =>
        have leftActive : left.sapling.spends ≠ [] := by simp [leftSpends]
        have rightActive : right.sapling.spends ≠ [] :=
          fun rightEmpty => leftActive (Eq.mpr spendsEmpty rightEmpty)
        cases rightSpends : right.sapling.spends with
        | nil => exact (rightActive rightSpends).elim
        | cons spend' rest' =>
            rw [leftSpends, rightSpends] at compactSpends noncompactSpends
            simp [Zcash.Transaction.Digest.V6.saplingSpendsNode, leftSpends, rightSpends,
              compactSpends, noncompactSpends]
  have pieces :
      left.sapling.outputs.map (saplingOutputPiecesFromView left.bytes) =
        right.sapling.outputs.map (saplingOutputPiecesFromView right.bytes) := by
    rw [sapling_output_pieces, sapling_output_pieces, outputs]
  have compactOutputs :
      Zcash.Transaction.Digest.V6.saplingOutputCompactMessage left.bytes left.sapling.outputs =
        Zcash.Transaction.Digest.V6.saplingOutputCompactMessage right.bytes right.sapling.outputs := by
    rw [sapling_compact_outputs, sapling_compact_outputs, pieces]
  have memoOutputs :
      Zcash.Transaction.Digest.V6.saplingOutputMemoMessage left.bytes left.sapling.outputs =
        Zcash.Transaction.Digest.V6.saplingOutputMemoMessage right.bytes right.sapling.outputs := by
    rw [sapling_memo_outputs, sapling_memo_outputs, pieces]
  have noncompactOutputs :
      Zcash.Transaction.Digest.V6.saplingOutputNoncompactMessage left.bytes left.sapling.outputs =
        Zcash.Transaction.Digest.V6.saplingOutputNoncompactMessage right.bytes right.sapling.outputs := by
    rw [sapling_noncompact_outputs, sapling_noncompact_outputs, pieces]
  have outputNodes :
      Zcash.Transaction.Digest.V6.saplingOutputsNode left =
        Zcash.Transaction.Digest.V6.saplingOutputsNode right := by
    cases leftOutputs : left.sapling.outputs with
    | nil =>
        have rightOutputs : right.sapling.outputs = [] := Eq.mp outputsEmpty leftOutputs
        simp [Zcash.Transaction.Digest.V6.saplingOutputsNode, leftOutputs, rightOutputs]
    | cons output rest =>
        have leftActive : left.sapling.outputs ≠ [] := by simp [leftOutputs]
        have rightActive : right.sapling.outputs ≠ [] :=
          fun rightEmpty => leftActive (Eq.mpr outputsEmpty rightEmpty)
        cases rightOutputs : right.sapling.outputs with
        | nil => exact (rightActive rightOutputs).elim
        | cons output' rest' =>
            rw [leftOutputs, rightOutputs] at compactOutputs memoOutputs noncompactOutputs
            simp [Zcash.Transaction.Digest.V6.saplingOutputsNode, leftOutputs, rightOutputs,
              compactOutputs, memoOutputs, noncompactOutputs]
  simp only [sapling_form, spendsEmpty, outputsEmpty, balances, spendNodes, outputNodes]

/-- The smaller original header-and-shielded source relation fixes the V6
Sapling effect node without constraining transparent payloads. -/
theorem saplingNode_eq_of_originalHeaderShieldedEffectAgreement
    {left right : Zcash.Transaction.V6.View}
    (same : OriginalHeaderShieldedEffectAgreement left right) :
    Zcash.Transaction.Digest.V6.saplingNode left = Zcash.Transaction.Digest.V6.saplingNode right := by
  obtain ⟨spends, outputs, balances⟩ :=
    sapling_eq_of_originalHeaderShieldedEffectAgreement same
  exact saplingNode_eq_of_saplingFacts spends outputs balances

/-- Full selected-effect equality remains a sufficient corollary for the V6
Sapling effect node. -/
theorem saplingNode_eq_of_effectPayload {left right : Zcash.Transaction.V6.View}
    (same : effectPayload left = effectPayload right) :
    Zcash.Transaction.Digest.V6.saplingNode left = Zcash.Transaction.Digest.V6.saplingNode right := by
  obtain ⟨spends, outputs, balances⟩ := sapling_eq_of_effectPayload same
  exact saplingNode_eq_of_saplingFacts spends outputs balances

private abbrev Action := Zcash.Pools.Orchard.WireV5.Action.View
private abbrev ActionPieces :=
  Zcash.Types.Hash32 × Zcash.Types.Hash32 × Zcash.Types.Hash32 × Zcash.Types.Hash32 ×
    Zcash.Types.Hash32 × ByteArray × ByteArray × ByteArray × ByteArray

private def actionPiecesFromView (bytes : ByteArray) (action : Action) : ActionPieces :=
  (action.cv, action.nullifier, action.rk, action.cmx, action.ephemeralKey,
    bytes.extract action.encCiphertext.start (action.encCiphertext.start + 52),
    bytes.extract (action.encCiphertext.start + 52) (action.encCiphertext.start + 564),
    bytes.extract (action.encCiphertext.start + 564) (action.encCiphertext.start + 580),
    action.outCiphertext.extract bytes)

private def actionPiecesFromValue (value : Zcash.Pools.Orchard.WireV5.Action.Value) : ActionPieces :=
  (value.cv, value.nullifier, value.rk, value.cmx, value.ephemeralKey,
    value.encCiphertext.extract 0 52, value.encCiphertext.extract 52 564,
    value.encCiphertext.extract 564 580, value.outCiphertext)

private theorem action_pieces {cursor next : Cursor} (bytes : ByteArray)
    (pool : Zcash.Pools.Orchard.WireV5.View)
    (source : Zcash.Pools.Orchard.WireV5.ViewWireSpec cursor pool next) :
    pool.actions.map (actionPiecesFromView bytes) =
      (pool.actions.map (Zcash.Pools.Orchard.WireV5.Action.View.materialize bytes)).map
        actionPiecesFromValue := by
  obtain ⟨_, _, _, actions, _⟩ := source
  rw [List.map_map]
  apply List.map_congr_left
  intro action present
  obtain ⟨_, _, actionSource, _, _, _, _⟩ :=
    actions.member_range Zcash.Pools.Orchard.WireV5.Action.elementMinimum present
  have widths := actionSource.ciphertext_extents
  have shape : action.encCiphertext.stop = action.encCiphertext.start + 580 := by
    rw [widths.1, widths.2.1]
  simp only [Function.comp_apply, Zcash.Pools.Orchard.WireV5.Action.View.materialize,
    actionPiecesFromView, actionPiecesFromValue,
    Zcash.Transaction.Digest.V5.extract_ciphertext_piece _ _ shape 0 52 (by decide), Nat.add_zero,
    Zcash.Transaction.Digest.V5.extract_ciphertext_piece _ _ shape 52 564 (by decide),
    Zcash.Transaction.Digest.V5.extract_ciphertext_piece _ _ shape 564 580 (by decide)]

private def actionCompactPieces (out : ByteArray) : ActionPieces → ByteArray
  | (_, nullifier, _, cmx, ephemeral, ciphertext, _, _, _) =>
    (Zcash.Transaction.Digest.V5.appendHash
      (Zcash.Transaction.Digest.V5.appendHash
        (Zcash.Transaction.Digest.V5.appendHash out nullifier) cmx) ephemeral).fastAppend ciphertext

private def actionMemoPieces (out : ByteArray) : ActionPieces → ByteArray
  | (_, _, _, _, _, _, ciphertext, _, _) => out.fastAppend ciphertext

private def actionNoncompactPieces (out : ByteArray) : ActionPieces → ByteArray
  | (cv, _, rk, _, _, _, _, ciphertext, outgoing) =>
    ((Zcash.Transaction.Digest.V5.appendHash
      (Zcash.Transaction.Digest.V5.appendHash out cv) rk).fastAppend ciphertext).fastAppend outgoing

private theorem action_compact (bytes : ByteArray) (actions : List Action) :
    Zcash.Transaction.Digest.V6.actionCompactMessage bytes actions =
      (actions.map (actionPiecesFromView bytes)).foldl actionCompactPieces ByteArray.empty :=
  Zcash.Transaction.Digest.V5.foldl_effect_projection (actionPiecesFromView bytes)
    actionCompactPieces actions ByteArray.empty

private theorem action_memo (bytes : ByteArray) (actions : List Action) :
    Zcash.Transaction.Digest.V6.actionMemoMessage bytes actions =
      (actions.map (actionPiecesFromView bytes)).foldl actionMemoPieces ByteArray.empty :=
  Zcash.Transaction.Digest.V5.foldl_effect_projection (actionPiecesFromView bytes)
    actionMemoPieces actions ByteArray.empty

private theorem action_noncompact (bytes : ByteArray) (actions : List Action) :
    Zcash.Transaction.Digest.V6.actionNoncompactMessage bytes actions =
      (actions.map (actionPiecesFromView bytes)).foldl actionNoncompactPieces ByteArray.empty :=
  Zcash.Transaction.Digest.V5.foldl_effect_projection (actionPiecesFromView bytes)
    actionNoncompactPieces actions ByteArray.empty

private theorem action_tail_present {cursor next : Cursor} {pool : Zcash.Pools.Orchard.WireV5.View}
    (source : Zcash.Pools.Orchard.WireV5.ViewWireSpec cursor pool next) (active : pool.actions ≠ []) :
    ∃ tail, pool.tail = some tail := by
  obtain ⟨_, _, _, _, tails⟩ := source
  cases actions : pool.actions with
  | nil => exact (active actions).elim
  | cons action rest =>
      cases tail : pool.tail with
      | none => simp [actions, tail] at tails
      | some value => exact ⟨value, rfl⟩

private theorem actionPoolNode_active
    (parent compactStage memoStage noncompactStage : Zcash.Primitives.Blake2b256.Batch.Stage)
    (parentPerson compactPerson memoPerson noncompactPerson : Zcash.Primitives.Blake2b256.Personalization)
    (bytes : ByteArray) (pool : Zcash.Pools.Orchard.WireV5.View)
    (tail : Zcash.Pools.Orchard.WireV5.Tail.View)
    (active : pool.actions ≠ []) (present : pool.tail = some tail) :
    Zcash.Transaction.Digest.V6.actionPoolNode parent compactStage memoStage noncompactStage
      parentPerson compactPerson memoPerson noncompactPerson bytes pool =
      Zcash.Transaction.Digest.V6.Node.parent parent parentPerson
        [ Zcash.Transaction.Digest.V5.Node.leaf compactStage compactPerson
            (Zcash.Transaction.Digest.V6.actionCompactMessage bytes pool.actions)
        , Zcash.Transaction.Digest.V5.Node.leaf memoStage memoPerson
            (Zcash.Transaction.Digest.V6.actionMemoMessage bytes pool.actions)
        , Zcash.Transaction.Digest.V5.Node.leaf noncompactStage noncompactPerson
            (Zcash.Transaction.Digest.V6.actionNoncompactMessage bytes pool.actions) ]
        (suffix := appendI64
          (appendLE ByteArray.empty 1 tail.flags.toNat) tail.balance) := by
  cases actions : pool.actions with
  | nil => exact (active actions).elim
  | cons action rest =>
      simp [Zcash.Transaction.Digest.V6.actionPoolNode, actions, present]

private theorem actionPoolNode_eq
    (parent compactStage memoStage noncompactStage : Zcash.Primitives.Blake2b256.Batch.Stage)
    (parentPerson compactPerson memoPerson noncompactPerson : Zcash.Primitives.Blake2b256.Personalization)
    {lc ln rc rn : Cursor} {left right : Zcash.Pools.Orchard.WireV5.View}
    (leftWire : Zcash.Pools.Orchard.WireV5.ViewWireSpec lc left ln)
    (rightWire : Zcash.Pools.Orchard.WireV5.ViewWireSpec rc right rn)
    (leftBytes rightBytes : ByteArray)
    (actions :
      left.actions.map (Zcash.Pools.Orchard.WireV5.Action.View.materialize leftBytes) =
        right.actions.map (Zcash.Pools.Orchard.WireV5.Action.View.materialize rightBytes))
    (tails : (left.tail.map fun tail => (⟨tail.flags, tail.balance⟩ : ActionEffectTail)) =
      (right.tail.map fun tail => (⟨tail.flags, tail.balance⟩ : ActionEffectTail))) :
    Zcash.Transaction.Digest.V6.actionPoolNode parent compactStage memoStage noncompactStage
      parentPerson compactPerson memoPerson noncompactPerson leftBytes left =
      Zcash.Transaction.Digest.V6.actionPoolNode parent compactStage memoStage noncompactStage
        parentPerson compactPerson memoPerson noncompactPerson rightBytes right := by
  have empty : (left.actions = []) = (right.actions = []) := by
    simpa only [List.map_eq_nil_iff] using congrArg (· = []) actions
  change
    left.tail.map (fun tail => (⟨tail.flags, tail.balance⟩ : ActionEffectTail)) =
      right.tail.map (fun tail => (⟨tail.flags, tail.balance⟩ : ActionEffectTail)) at tails
  by_cases leftEmpty : left.actions = []
  · have rightEmpty : right.actions = [] := Eq.mp empty leftEmpty
    simp [Zcash.Transaction.Digest.V6.actionPoolNode, leftEmpty, rightEmpty]
  · have rightActive : right.actions ≠ [] :=
      fun rightIsEmpty => leftEmpty (Eq.mpr empty rightIsEmpty)
    obtain ⟨leftTail, leftPresent⟩ := action_tail_present leftWire leftEmpty
    obtain ⟨rightTail, rightPresent⟩ := action_tail_present rightWire rightActive
    have sameTail :
        (⟨leftTail.flags, leftTail.balance⟩ : ActionEffectTail) =
          ⟨rightTail.flags, rightTail.balance⟩ := by
      simpa [leftPresent, rightPresent] using tails
    have flags : leftTail.flags = rightTail.flags := congrArg ActionEffectTail.flags sameTail
    have balance : leftTail.balance = rightTail.balance := congrArg ActionEffectTail.balance sameTail
    have pieces :
        left.actions.map (actionPiecesFromView leftBytes) =
          right.actions.map (actionPiecesFromView rightBytes) := by
      rw [action_pieces leftBytes left leftWire, action_pieces rightBytes right rightWire, actions]
    have compact :
        Zcash.Transaction.Digest.V6.actionCompactMessage leftBytes left.actions =
          Zcash.Transaction.Digest.V6.actionCompactMessage rightBytes right.actions := by
      rw [action_compact, action_compact, pieces]
    have memo :
        Zcash.Transaction.Digest.V6.actionMemoMessage leftBytes left.actions =
          Zcash.Transaction.Digest.V6.actionMemoMessage rightBytes right.actions := by
      rw [action_memo, action_memo, pieces]
    have noncompact :
        Zcash.Transaction.Digest.V6.actionNoncompactMessage leftBytes left.actions =
          Zcash.Transaction.Digest.V6.actionNoncompactMessage rightBytes right.actions := by
      rw [action_noncompact, action_noncompact, pieces]
    rw [actionPoolNode_active parent compactStage memoStage noncompactStage
      parentPerson compactPerson memoPerson noncompactPerson leftBytes left leftTail leftEmpty leftPresent,
      actionPoolNode_active parent compactStage memoStage noncompactStage
        parentPerson compactPerson memoPerson noncompactPerson rightBytes right rightTail rightActive rightPresent,
      compact, memo, noncompact, flags, balance]

/-- Orchard's V6 effect node is determined by the separately selected Orchard
actions, raw flags, and signed balance, without its authorization anchor. -/
theorem orchardNode_eq_of_effectPayload {lc ln rc rn : Cursor} {left right : Zcash.Transaction.V6.View}
    (leftWire : Zcash.Transaction.V6.ViewWireSpec lc left ln)
    (rightWire : Zcash.Transaction.V6.ViewWireSpec rc right rn)
    (same : effectPayload left = effectPayload right) :
    Zcash.Transaction.Digest.V6.orchardNode left = Zcash.Transaction.Digest.V6.orchardNode right := by
  obtain ⟨orchard, _⟩ := actionPools_eq_of_effectPayload same
  obtain ⟨actions, tails⟩ := orchard
  obtain ⟨_, leftFront⟩ := leftWire.front_source
  obtain ⟨_, rightFront⟩ := rightWire.front_source
  obtain ⟨_, leftPool, _, _⟩ := leftFront.orchard_source
  obtain ⟨_, rightPool, _, _⟩ := rightFront.orchard_source
  exact actionPoolNode_eq
    .v6Orchard .v5OrchardCompact .v5OrchardMemos .v5OrchardNoncompact
    (Zcash.Transaction.Digest.V5.domain "ZTxIdOrchardH_v6")
    (Zcash.Transaction.Digest.V5.domain "ZTxIdOrcActCHash")
    (Zcash.Transaction.Digest.V5.domain "ZTxIdOrcActMHash")
    (Zcash.Transaction.Digest.V5.domain "ZTxIdOrcActNHash")
    leftPool rightPool left.bytes right.bytes actions tails

/-- Ironwood remains an independent selected component even where Orchard has
the same bytes; its own action fields determine its own V6 effect node. -/
theorem ironwoodNode_eq_of_effectPayload {lc ln rc rn : Cursor} {left right : Zcash.Transaction.V6.View}
    (leftWire : Zcash.Transaction.V6.ViewWireSpec lc left ln)
    (rightWire : Zcash.Transaction.V6.ViewWireSpec rc right rn)
    (same : effectPayload left = effectPayload right) :
    Zcash.Transaction.Digest.V6.ironwoodNode left = Zcash.Transaction.Digest.V6.ironwoodNode right := by
  obtain ⟨_, actions, tails⟩ := actionPools_eq_of_effectPayload same
  obtain ⟨_, leftPool⟩ := leftWire.ironwood_source
  obtain ⟨_, rightPool⟩ := rightWire.ironwood_source
  exact actionPoolNode_eq
    .v6Ironwood .v6IronwoodCompact .v6IronwoodMemos .v6IronwoodNoncompact
    (Zcash.Transaction.Digest.V5.domain "ZTxIdIronwd_H_v6")
    (Zcash.Transaction.Digest.V5.domain "ZTxIdIrnActCH_v6")
    (Zcash.Transaction.Digest.V5.domain "ZTxIdIrnActMH_v6")
    (Zcash.Transaction.Digest.V5.domain "ZTxIdIrnActNH_v6")
    leftPool rightPool left.bytes right.bytes actions tails

/-- Orchard's effect node follows from the original header-and-shielded source
relation, without any agreement on transparent payloads. -/
theorem orchardNode_eq_of_originalHeaderShieldedEffectAgreement
    {lc ln rc rn : Cursor} {left right : Zcash.Transaction.V6.View}
    (leftWire : Zcash.Transaction.V6.ViewWireSpec lc left ln)
    (rightWire : Zcash.Transaction.V6.ViewWireSpec rc right rn)
    (same : OriginalHeaderShieldedEffectAgreement left right) :
    Zcash.Transaction.Digest.V6.orchardNode left = Zcash.Transaction.Digest.V6.orchardNode right := by
  obtain ⟨orchard, _⟩ := actionPools_eq_of_originalHeaderShieldedEffectAgreement same
  obtain ⟨actions, tails⟩ := orchard
  obtain ⟨_, leftFront⟩ := leftWire.front_source
  obtain ⟨_, rightFront⟩ := rightWire.front_source
  obtain ⟨_, leftPool, _, _⟩ := leftFront.orchard_source
  obtain ⟨_, rightPool, _, _⟩ := rightFront.orchard_source
  exact actionPoolNode_eq
    .v6Orchard .v5OrchardCompact .v5OrchardMemos .v5OrchardNoncompact
    (Zcash.Transaction.Digest.V5.domain "ZTxIdOrchardH_v6")
    (Zcash.Transaction.Digest.V5.domain "ZTxIdOrcActCHash")
    (Zcash.Transaction.Digest.V5.domain "ZTxIdOrcActMHash")
    (Zcash.Transaction.Digest.V5.domain "ZTxIdOrcActNHash")
    leftPool rightPool left.bytes right.bytes actions tails

/-- Ironwood stays independently bound by the original header-and-shielded
source relation even when transparent payloads differ. -/
theorem ironwoodNode_eq_of_originalHeaderShieldedEffectAgreement
    {lc ln rc rn : Cursor} {left right : Zcash.Transaction.V6.View}
    (leftWire : Zcash.Transaction.V6.ViewWireSpec lc left ln)
    (rightWire : Zcash.Transaction.V6.ViewWireSpec rc right rn)
    (same : OriginalHeaderShieldedEffectAgreement left right) :
    Zcash.Transaction.Digest.V6.ironwoodNode left = Zcash.Transaction.Digest.V6.ironwoodNode right := by
  obtain ⟨_, actions, tails⟩ := actionPools_eq_of_originalHeaderShieldedEffectAgreement same
  obtain ⟨_, leftPool⟩ := leftWire.ironwood_source
  obtain ⟨_, rightPool⟩ := rightWire.ironwood_source
  exact actionPoolNode_eq
    .v6Ironwood .v6IronwoodCompact .v6IronwoodMemos .v6IronwoodNoncompact
    (Zcash.Transaction.Digest.V5.domain "ZTxIdIronwd_H_v6")
    (Zcash.Transaction.Digest.V5.domain "ZTxIdIrnActCH_v6")
    (Zcash.Transaction.Digest.V5.domain "ZTxIdIrnActMH_v6")
    (Zcash.Transaction.Digest.V5.domain "ZTxIdIrnActNH_v6")
    leftPool rightPool left.bytes right.bytes actions tails

/-- Fixed selected effects determine the complete five-child V6 TxID tree.
The premise permits authorization-only changes, including any supported
reanchoring, but does not assert that changed authorizing data verifies. -/
theorem txidTree_eq_of_effectPayload {lc ln rc rn : Cursor} {left right : Zcash.Transaction.V6.View}
    (leftWire : Zcash.Transaction.V6.ViewWireSpec lc left ln)
    (rightWire : Zcash.Transaction.V6.ViewWireSpec rc right rn)
    (same : effectPayload left = effectPayload right) :
    Zcash.Transaction.Identity.V6.tree left = Zcash.Transaction.Identity.V6.tree right := by
  have branch := (header_eq_of_effectPayload same).2.2.1
  simp only [Zcash.Transaction.Identity.V6.tree, branch, headerNode_eq_of_effectPayload same,
    transparentNode_eq_of_effectPayload same, saplingNode_eq_of_effectPayload same,
    orchardNode_eq_of_effectPayload leftWire rightWire same,
    ironwoodNode_eq_of_effectPayload leftWire rightWire same]

/-- Authorization-only edits preserve the computed V6 TxID under every fixed
BLAKE2b interpretation; no hash injectivity is used. -/
theorem txid_eq_of_effectPayload (hash : Zcash.Primitives.Blake2b256.Interpretation)
    {lc ln rc rn : Cursor} {left right : Zcash.Transaction.V6.View}
    (leftWire : Zcash.Transaction.V6.ViewWireSpec lc left ln)
    (rightWire : Zcash.Transaction.V6.ViewWireSpec rc right rn)
    (same : effectPayload left = effectPayload right) :
    Zcash.Transaction.Identity.V6.digest hash left = Zcash.Transaction.Identity.V6.digest hash right := by
  simp only [Zcash.Transaction.Identity.V6.digest, txidTree_eq_of_effectPayload leftWire rightWire same]

/-- The explicit reanchoring form of TxID invariance has the same effect-fixed
premise and deliberately makes no proof-verification claim. -/
theorem txid_eq_of_reanchoring (hash : Zcash.Primitives.Blake2b256.Interpretation)
    {lc ln rc rn : Cursor} {left right : Zcash.Transaction.V6.View}
    (leftWire : Zcash.Transaction.V6.ViewWireSpec lc left ln)
    (rightWire : Zcash.Transaction.V6.ViewWireSpec rc right rn)
    (reanchored : EffectPreservingReanchoring left right) :
    Zcash.Transaction.Identity.V6.digest hash left = Zcash.Transaction.Identity.V6.digest hash right :=
  txid_eq_of_effectPayload hash leftWire rightWire reanchored
end Zcash.Transaction.Digest.V6.Fields
