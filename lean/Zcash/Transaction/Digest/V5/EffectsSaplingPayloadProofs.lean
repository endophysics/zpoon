module
import all Init.Data.String.Defs

public import Zcash.Transaction.Digest.V5.EffectsOrchardProofs

@[expose] public section

namespace Zcash.Transaction.Digest.V5

open Zcash.Encoding.Fields Zcash.Pools
open Zcash.Types (Hash32)

private abbrev Spend := Sapling.WireV5.Spend.View
private abbrev Output := Sapling.WireV5.Output.View
private abbrev SpendValue := Sapling.WireV5.Spend.Value
private abbrev OutputValue := Sapling.WireV5.Output.Value

private def spendValue : Spend → SpendValue := Sapling.WireV5.Spend.View.materialize ByteArray.empty

private theorem compact_spends (spends : List Spend) :
    saplingSpendCompactMessage spends = (spends.map spendValue).foldl
      (fun out (spend : SpendValue) => appendHash out spend.nullifier) ByteArray.empty :=
  foldl_effect_projection spendValue (fun out spend => appendHash out spend.nullifier) spends ByteArray.empty

private theorem noncompact_spends (anchor : Hash32) (spends : List Spend) :
    saplingSpendNoncompactMessage anchor spends = (spends.map spendValue).foldl
      (fun out (spend : SpendValue) => appendHash (appendHash (appendHash out spend.cv) anchor) spend.rk)
      ByteArray.empty :=
  foldl_effect_projection spendValue (fun out spend => appendHash (appendHash (appendHash out spend.cv) anchor) spend.rk)
    spends ByteArray.empty

private abbrev OutputPieces := Hash32 × Hash32 × Hash32 × ByteArray × ByteArray × ByteArray × ByteArray

private def piecesFromView (bytes : ByteArray) (output : Output) : OutputPieces :=
  (output.cv, output.cmu, output.ephemeralKey,
    bytes.extract output.encCiphertextSpan.start (output.encCiphertextSpan.start + 52),
    bytes.extract (output.encCiphertextSpan.start + 52) (output.encCiphertextSpan.start + 564),
    bytes.extract (output.encCiphertextSpan.start + 564) (output.encCiphertextSpan.start + 580),
    output.outCiphertextSpan.extract bytes)

private def piecesFromValue (output : OutputValue) : OutputPieces :=
  (output.cv, output.cmu, output.ephemeralKey, output.encCiphertext.extract 0 52,
    output.encCiphertext.extract 52 564, output.encCiphertext.extract 564 580, output.outCiphertext)

private theorem pieces_from_payload (bytes : ByteArray) (outputs : List Output) :
    saplingOutputEffects bytes outputs =
      (outputs.map (Sapling.WireV5.Output.View.materialize bytes)).map piecesFromValue := by
  change outputs.map (piecesFromView bytes) = _
  rw [List.map_map]
  apply List.map_congr_left
  intro output _
  have width : output.encCiphertextSpan.stop = output.encCiphertextSpan.start + 580 := by
    change output.span.start + 676 = (output.span.start + 96) + 580
    rw [Nat.add_assoc]
  simp only [piecesFromView, piecesFromValue, Function.comp_apply, Sapling.WireV5.Output.View.materialize,
    extract_ciphertext_piece _ _ width 0 52 (by decide), Nat.add_zero,
    extract_ciphertext_piece _ _ width 52 564 (by decide), extract_ciphertext_piece _ _ width 564 580 (by decide)]

private def compactPieces (out : ByteArray) : OutputPieces → ByteArray
  | (_, cmu, ephemeral, ciphertext, _, _, _) => (appendHash (appendHash out cmu) ephemeral).fastAppend ciphertext

private def memoPieces (out : ByteArray) : OutputPieces → ByteArray
  | (_, _, _, _, ciphertext, _, _) => out.fastAppend ciphertext

private def noncompactPieces (out : ByteArray) : OutputPieces → ByteArray
  | (cv, _, _, _, _, ciphertext, outgoing) =>
    ((appendHash out cv).fastAppend ciphertext).fastAppend outgoing

private theorem compact_outputs (bytes : ByteArray) (outputs : List Output) :
    saplingOutputCompactMessage bytes outputs = (saplingOutputEffects bytes outputs).foldl compactPieces ByteArray.empty :=
  foldl_effect_projection (piecesFromView bytes) compactPieces outputs _

private theorem memo_outputs (bytes : ByteArray) (outputs : List Output) :
    saplingOutputMemoMessage bytes outputs = (saplingOutputEffects bytes outputs).foldl memoPieces ByteArray.empty :=
  foldl_effect_projection (piecesFromView bytes) memoPieces outputs _

private theorem noncompact_outputs (bytes : ByteArray) (outputs : List Output) :
    saplingOutputNoncompactMessage bytes outputs = (saplingOutputEffects bytes outputs).foldl noncompactPieces ByteArray.empty :=
  foldl_effect_projection (piecesFromView bytes) noncompactPieces outputs _

private theorem spends_form (view : Zcash.Transaction.V5.View) :
    saplingSpendsNode view =
      if view.sapling.spends = [] then Node.leaf .v5SaplingSpends (domain "ZTxIdSSpendsHash") ByteArray.empty
      else match view.sapling.anchor.map Prod.fst with
        | none => Node.leaf .v5SaplingSpends (domain "ZTxIdSSpendsHash") ByteArray.empty
        | some anchor => Node.parent .v5SaplingSpends (domain "ZTxIdSSpendsHash")
          [Node.leaf .v5SaplingSpendCompact (domain "ZTxIdSSpendCHash") (saplingSpendCompactMessage view.sapling.spends),
           Node.leaf .v5SaplingSpendNoncompact (domain "ZTxIdSSpendNHash")
             (saplingSpendNoncompactMessage anchor view.sapling.spends)] := by
  cases spends : view.sapling.spends with
  | nil => simp [saplingSpendsNode, spends]
  | cons spend rest =>
    cases shared : view.sapling.anchor with
    | none => simp [saplingSpendsNode, spends, shared]
    | some anchor =>
      cases anchor
      simp [saplingSpendsNode, spends, shared]

private theorem outputs_form (view : Zcash.Transaction.V5.View) :
    saplingOutputsNode view =
      if view.sapling.outputs = [] then Node.leaf .v5SaplingOutputs (domain "ZTxIdSOutputHash") ByteArray.empty
      else Node.parent .v5SaplingOutputs (domain "ZTxIdSOutputHash")
        [Node.leaf .v5SaplingOutputCompact (domain "ZTxIdSOutC__Hash") (saplingOutputCompactMessage view.bytes view.sapling.outputs),
         Node.leaf .v5SaplingOutputMemos (domain "ZTxIdSOutM__Hash") (saplingOutputMemoMessage view.bytes view.sapling.outputs),
         Node.leaf .v5SaplingOutputNoncompact (domain "ZTxIdSOutN__Hash") (saplingOutputNoncompactMessage view.bytes view.sapling.outputs)] := by
  cases outputs : view.sapling.outputs <;> simp [saplingOutputsNode, outputs]

private theorem sapling_form (view : Zcash.Transaction.V5.View) :
    saplingNode view =
      if view.sapling.spends = [] ∧ view.sapling.outputs = [] then
        Node.leaf .v5Sapling (domain "ZTxIdSaplingHash") ByteArray.empty
      else match view.sapling.balance.map Prod.fst with
        | none => Node.leaf .v5Sapling (domain "ZTxIdSaplingHash") ByteArray.empty
        | some balance => Node.parent .v5Sapling (domain "ZTxIdSaplingHash")
          [saplingSpendsNode view, saplingOutputsNode view] (suffix := appendI64 ByteArray.empty balance) := by
  cases balance : view.sapling.balance with
  | none => simp [saplingNode, balance]
  | some value =>
    cases value
    simp [saplingNode, balance]

/-- The selected Sapling effects alone determine every Sapling effect message;
proofs and authorization signatures cannot change the tree. -/
theorem saplingNode_eq_of_effectPayload {left right : Zcash.Transaction.V5.View}
    (same : Fields.effectPayload left = Fields.effectPayload right) : saplingNode left = saplingNode right := by
  have spends : left.sapling.spends.map spendValue = right.sapling.spends.map spendValue :=
    congrArg (fun payload : Fields.EffectPayload => payload.sapling.spends) same
  have outputs := congrArg (fun payload : Fields.EffectPayload => payload.sapling.outputs) same
  have anchor := congrArg (fun payload : Fields.EffectPayload => payload.sapling.anchor) same
  have balance := congrArg (fun payload : Fields.EffectPayload => payload.sapling.balance) same
  have spendsEmpty : (left.sapling.spends = []) = (right.sapling.spends = []) := by
    simpa only [List.map_eq_nil_iff] using congrArg (· = []) spends
  have outputsEmpty : (left.sapling.outputs = []) = (right.sapling.outputs = []) := by
    simpa only [Fields.effectPayload, List.map_eq_nil_iff] using congrArg (· = []) outputs
  have shares : left.sapling.anchor.map Prod.fst = right.sapling.anchor.map Prod.fst := anchor
  have amounts : left.sapling.balance.map Prod.fst = right.sapling.balance.map Prod.fst := balance
  have compactSpendEq : saplingSpendCompactMessage left.sapling.spends = saplingSpendCompactMessage right.sapling.spends := by
    simp only [compact_spends, spends]
  have noncompactSpendEq (a : Hash32) :
      saplingSpendNoncompactMessage a left.sapling.spends = saplingSpendNoncompactMessage a right.sapling.spends := by
    simp only [noncompact_spends, spends]
  have spendNodeEq : saplingSpendsNode left = saplingSpendsNode right := by
    simp only [spends_form, spendsEmpty, shares, compactSpendEq, noncompactSpendEq]
  have outputPieces : saplingOutputEffects left.bytes left.sapling.outputs =
      saplingOutputEffects right.bytes right.sapling.outputs := by
    rw [pieces_from_payload, pieces_from_payload]
    exact congrArg (List.map piecesFromValue) outputs
  have outputNodeEq : saplingOutputsNode left = saplingOutputsNode right := by
    simp only [outputs_form, outputsEmpty, compact_outputs, memo_outputs, noncompact_outputs, outputPieces]
  simp only [sapling_form, spendsEmpty, outputsEmpty, amounts, spendNodeEq, outputNodeEq]

end Zcash.Transaction.Digest.V5
