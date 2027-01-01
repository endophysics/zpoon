module

public import Zcash.Transaction.SignatureDigest.Sprout.Exec
public import Zcash.Transaction.SignatureDigest.HistoricalFootprints
public import Zcash.Transaction.SignatureDigest.V3.Sizes
public import Zcash.Transaction.EffectiveV2.LayoutProofs

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.Sprout

open Zcash.Encoding.Fields Zcash.Encoding.Words
open Zcash.Transaction.Transparent.Wire
open Zcash.Transaction.JoinSplitAuthorization

private theorem foldSize {α : Type} (append : ByteArray → α → ByteArray) (width : α → Nat)
    (xs : List α) (out : ByteArray)
    (step : ∀ x ∈ xs, ∀ start, (append start x).size = start.size + width x) :
    (xs.foldl append out).size = out.size + (xs.map width).sum := by
  induction xs generalizing out with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih _ (fun y mem => step y (List.mem_cons_of_mem _ mem)), step x List.mem_cons_self]
    omega

private theorem sumConstant {α : Type} (xs : List α) (width : Nat) :
    (xs.map (fun _ => width)).sum = width * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_succ, Nat.add_comm]

private theorem inputSize (view : Legacy.View) (branchId : UInt32) :
    (inputBytes view ⟨branchId, 1, .noTransparentInput⟩).size =
      compactSizeWidth view.inputs.length + 41 * view.inputs.length := by
  let ctx : Context := ⟨branchId, 1, .noTransparentInput⟩
  have indexed : (selectedInputs view ctx).length = view.inputs.length := by
    simp [selectedInputs, ctx, show V3.anyoneCanPay 1 = false from by decide]
  have step (x : Nat × InputView) (out : ByteArray) :
      (appendInput ctx out x).size = out.size + 41 := by
    change (appendUInt32 (appendVarBytes (V3.appendOutPoint out x.2.previousOutput) .empty)
      x.2.sequence).size = _
    rw [show ∀ (bytes : ByteArray) (value : UInt32), (appendUInt32 bytes value).size = bytes.size + 4
      from fun bytes value => appendLE_size bytes 4 value.toNat,
      appendVarBytes_size, V3.appendOutPoint_size]
    simp [compactSizeWidth]
  unfold inputBytes
  rw [foldSize _ (fun _ => 41) _ _ (fun x _ => step x), sumConstant,
    appendCompactSize64_size, indexed]
  simp

private theorem outputSize {view : EffectiveV2.View}
    (wire : EffectiveV2.ViewWireSpec view.cursor view view.next) (branchId : UInt32) :
    (outputBytes (.effectiveV2 view) ⟨branchId, 1, .noTransparentInput⟩).size =
      compactSizeWidth view.outputs.length + (view.outputs.map OutputView.wireLength).sum := by
  change (view.outputs.foldl (appendOutput (.effectiveV2 view))
    (appendCompactSize64 .empty view.outputs.length)).size = _
  rw [foldSize _ OutputView.wireLength, appendCompactSize64_size]
  · simp
  · intro output member out
    have valid := (wire.footprints.2.2.1 output member).1
    change (appendVarBytes (appendI64 out output.value) (output.scriptPubKey.extract view.cursor.bytes)).size = _
    rw [appendVarBytes_size, appendI64_size, Span.extract_size valid]
    simp only [OutputView.wireLength]
    omega

private theorem authTailSize {α : Type} {items : List α} {option : Option AuthorizationView}
    {before after : Cursor} (wire : AuthorizationOptionWireSpec before items option after)
    (raw out : ByteArray)
    (valid : ∀ auth, option = some auth → auth.publicKey.ValidFor raw) :
    (if items.isEmpty then out else match (generalizing := false) option with
      | none => out
      | some auth => (out.fastAppend (auth.publicKey.extract raw)).fastAppend
          (List.replicate 64 (0 : UInt8)).toByteArray).size =
        out.size + (if items.isEmpty then 0 else 96) := by
  cases items with
  | nil => simp
  | cons _ _ =>
    cases option with
    | none => cases wire
    | some auth =>
      obtain ⟨_, key, _⟩ := (show AuthorizationWireSpec before auth after from wire)
      have keySize : (auth.publicKey.extract raw).size = 32 :=
        (Span.extract_size (valid auth rfl)).trans (bytesSpec_length key)
      have zeros : (List.replicate 64 (0 : UInt8)).toByteArray.size = 64 := by decide
      change ((out.fastAppend (auth.publicKey.extract raw)).fastAppend
        (List.replicate 64 (0 : UInt8)).toByteArray).size = out.size + 96
      simp only [ByteArray.fastAppend_eq, ByteArray.size_append, keySize, zeros]

private theorem joinsSize {view : EffectiveV2.View}
    (wire : EffectiveV2.ViewWireSpec view.cursor view view.next) :
    (joinSplitBytes (.effectiveV2 view)).size = compactSizeWidth view.joinSplits.length +
      1802 * view.joinSplits.length + (if view.joinSplits.isEmpty then 0 else 96) := by
  have footprints := wire.footprints
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, joins, authorization⟩ := wire
  have step (j : Zcash.Pools.Sprout.Wire.View) (member : j ∈ view.joinSplits) (out : ByteArray) :
      (out.fastAppend (j.span.extract view.bytes)).size = out.size + 1802 := by
    obtain ⟨_, _, source, _, _, _, _⟩ := joins.member_range Zcash.Pools.Sprout.Wire.elementMinimum member
    have valid := (footprints.2.2.2.1 j member).1
    change j.span.ValidFor view.bytes at valid
    rw [ByteArray.fastAppend_eq, ByteArray.size_append, Span.extract_size valid, source.span_length]
    rfl
  let append (out : ByteArray) (j : Zcash.Pools.Sprout.Wire.View) :=
    out.fastAppend (j.span.extract view.bytes)
  let count := appendCompactSize64 .empty view.joinSplits.length
  let body := view.joinSplits.foldl append count
  have descriptions : body.size = compactSizeWidth view.joinSplits.length + 1802 * view.joinSplits.length := by
    change (view.joinSplits.foldl append count).size = _
    rw [foldSize append (fun _ => 1802) view.joinSplits count step, sumConstant]
    simp only [count, appendCompactSize64_size, ByteArray.size_empty, Nat.zero_add]
  exact (authTailSize authorization view.bytes body
    (fun auth present => (footprints.2.2.2.2 auth present).1)).trans
      (congrArg (· + (if view.joinSplits.isEmpty then 0 else 96)) descriptions)

/-- The selected effective-V2 no-input ALL preimage replaces original scripts
by empty ones and the 64-byte JoinSplit signature by zeros of the same size.
Only the appended LE32 hash type can increase the original footprint. -/
theorem preimage_noInputAll_size {view : EffectiveV2.View} {branchId : UInt32} {bytes : ByteArray}
    (wire : EffectiveV2.ViewWireSpec view.cursor view view.next)
    (built : preimage (.effectiveV2 view) ⟨branchId, 1, .noTransparentInput⟩ = .ok bytes) :
    bytes.size ≤ view.span.length + 4 := by
  have layout := wire.wire_length
  have inputs := inputWireFootprint view.inputs
  unfold preimage at built
  cases checked : check (.effectiveV2 view) ⟨branchId, 1, .noTransparentInput⟩ with
  | error e => simp [checked, bind, Except.bind] at built
  | ok _ =>
    simp only [checked, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at built
    rw [← built]
    simp only [appendUInt32, appendLE_size, ByteArray.fastAppend_eq, ByteArray.size_append,
      ByteArray.size_empty, inputSize, outputSize wire, joinsSize wire, Legacy.View.inputs]
    omega

end Zcash.Transaction.SignatureDigest.Sprout
