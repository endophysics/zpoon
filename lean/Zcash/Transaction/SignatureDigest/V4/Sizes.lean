module

public import Lean.Elab.Tactic.Omega
public import Zcash.Encoding.Fields.CompositionProofs
public import Zcash.Transaction.SignatureDigest.V3.Sizes
public import Zcash.Transaction.SignatureDigest.V4.Exec
public import Zcash.Transaction.SignatureDigest.V4.SourceBytes

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V4

open Zcash.Encoding.Fields
open Zcash.Encoding.Words
open Zcash.Primitives.Blake2b256
open Zcash.Transaction.SignatureDigest.V3

/-- A selected transparent outpoint always occupies its raw 32-byte hash and
LE32 index. -/
theorem appendOutPoint_size (out : ByteArray) (point : Zcash.Types.OutPoint) :
    (appendOutPoint out point).size = out.size + 36 := by
  simpa [appendOutPoint] using
    Zcash.Transaction.SignatureDigest.V3.appendOutPoint_size out point

private theorem appendPrevouts_size (inputs : List Zcash.Transaction.Transparent.Wire.InputView)
    (out : ByteArray) :
    (inputs.foldl (fun bytes input => appendOutPoint bytes input.previousOutput) out).size =
      out.size + 36 * inputs.length := by
  induction inputs generalizing out with
  | nil => simp
  | cons input inputs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, appendOutPoint_size]
    omega

theorem prevoutsMessage_size (view : Zcash.Transaction.V4.View) :
    (prevoutsMessage view).size = 36 * view.inputs.length := by
  simpa [prevoutsMessage] using appendPrevouts_size view.inputs ByteArray.empty

private theorem appendSequences_size (inputs : List Zcash.Transaction.Transparent.Wire.InputView)
    (out : ByteArray) :
    (inputs.foldl (fun bytes input => appendUInt32 bytes input.sequence) out).size =
      out.size + 4 * inputs.length := by
  induction inputs generalizing out with
  | nil => simp
  | cons input inputs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp [appendUInt32, appendLE_size]
    omega

theorem sequenceMessage_size (view : Zcash.Transaction.V4.View) :
    (sequenceMessage view).size = 4 * view.inputs.length := by
  simpa [sequenceMessage] using appendSequences_size view.inputs ByteArray.empty

theorem appendOutputView_size (out : ByteArray) (view : Zcash.Transaction.V4.View)
    (output : Zcash.Transaction.Transparent.Wire.OutputView) :
    (appendOutputView out view output).size =
      out.size + 8 + compactSizeWidth (output.scriptPubKey.extract view.bytes).size +
        (output.scriptPubKey.extract view.bytes).size := by
  rw [appendOutputView, appendVarBytes_size, appendI64_size]

private theorem appendOutputs_size (view : Zcash.Transaction.V4.View)
    (outputs : List Zcash.Transaction.Transparent.Wire.OutputView) (out : ByteArray) :
    (outputs.foldl (fun bytes output => appendOutputView bytes view output) out).size =
      out.size + (outputs.map fun output =>
        8 + compactSizeWidth (output.scriptPubKey.extract view.bytes).size +
          (output.scriptPubKey.extract view.bytes).size).sum := by
  induction outputs generalizing out with
  | nil => simp
  | cons output outputs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, appendOutputView_size]
    omega

theorem outputsMessage_size (view : Zcash.Transaction.V4.View) :
    (outputsMessage view).size =
      (view.outputs.map fun output =>
        8 + compactSizeWidth (output.scriptPubKey.extract view.bytes).size +
          (output.scriptPubKey.extract view.bytes).size).sum := by
  simpa [outputsMessage] using appendOutputs_size view view.outputs ByteArray.empty

theorem selectedOutputMessage_single_size {view : Zcash.Transaction.V4.View}
    {context : Context} {index : Nat} {scriptCode : ByteArray} {amount : Int}
    {output : Zcash.Transaction.Transparent.Wire.OutputView}
    (notNone : isNone context.rawHashType = false) (single : isSingle context.rawHashType = true)
    (target : context.target = .transparent index scriptCode amount)
    (selected : view.outputs[index]? = some output) :
    ∃ message, selectedOutputMessage view context = some message ∧
      message.size = 8 + compactSizeWidth (output.scriptPubKey.extract view.bytes).size +
        (output.scriptPubKey.extract view.bytes).size := by
  refine ⟨appendOutputView ByteArray.empty view output, ?_, ?_⟩
  · simp [selectedOutputMessage, notNone, single, target, selected]
  · simpa using appendOutputView_size ByteArray.empty view output

private theorem appendExtracts_size {α : Type} (items : List α) (slice : α → ByteArray)
    (out : ByteArray) (widths : ∀ item ∈ items, (slice item).size = 0) :
    (items.foldl (fun bytes item => bytes.fastAppend (slice item)) out).size = out.size := by
  induction items generalizing out with
  | nil => simp
  | cons item items ih =>
    have head := widths item (by simp)
    have tail : ∀ rest ∈ items, (slice rest).size = 0 := by
      intro rest member
      exact widths rest (by simp [member])
    simp only [List.foldl_cons]
    rw [ih _ tail]
    simp [ByteArray.fastAppend_eq, ByteArray.size_append, head]

private theorem appendFixedExtracts_size {α : Type} (items : List α) (slice : α → ByteArray)
    (width : Nat) (out : ByteArray) (widths : ∀ item ∈ items, (slice item).size = width) :
    (items.foldl (fun bytes item => bytes.fastAppend (slice item)) out).size =
      out.size + width * items.length := by
  induction items generalizing out with
  | nil => simp
  | cons item items ih =>
    have head := widths item (by simp)
    have tail : ∀ rest ∈ items, (slice rest).size = width := by
      intro rest member
      exact widths rest (by simp [member])
    simp only [List.foldl_cons, List.length_cons]
    rw [ih _ tail]
    simp only [ByteArray.fastAppend_eq, ByteArray.size_append, head]
    rw [Nat.mul_succ]
    omega

/-- A nonempty V4 JoinSplit component has one canonical 1698-byte description
per occurrence and exactly one 32-byte transaction public key. -/
theorem joinSplitsMessage_size_of_widths {view : Zcash.Transaction.V4.View}
    {authorization : Zcash.Transaction.JoinSplitAuthorization.AuthorizationView}
    (present : view.authorization = some authorization)
    (widths : ∀ joinSplit ∈ view.joinSplits,
      (view.bytes.extract joinSplit.span.start joinSplit.span.stop).size = 1698)
    (publicKeyWidth : (authorization.publicKey.extract view.bytes).size = 32) :
    (joinSplitsMessage view).size = 1698 * view.joinSplits.length + 32 := by
  rw [joinSplitsMessage, present]
  change
    ((view.joinSplits.foldl
      (fun out joinSplit => out.fastAppend
        (view.bytes.extract joinSplit.span.start joinSplit.span.stop)) ByteArray.empty).fastAppend
      (authorization.publicKey.extract view.bytes)).size = 1698 * view.joinSplits.length + 32
  rw [ByteArray.fastAppend_eq, ByteArray.size_append]
  rw [appendFixedExtracts_size view.joinSplits
    (fun joinSplit => view.bytes.extract joinSplit.span.start joinSplit.span.stop) 1698 ByteArray.empty widths,
    publicKeyWidth]
  simp

/-- Each ZIP 243 Sapling Spend preimage omits only `spendAuthSig`, retaining a
320-byte scalar-and-proof prefix. -/
theorem saplingSpendsMessage_size_of_widths {view : Zcash.Transaction.V4.View}
    (widths : ∀ spend ∈ view.spends,
      (view.bytes.extract spend.span.start
        (spend.span.stop - Zcash.Pools.Sapling.WireV4.Spend.spendAuthSigBytes)).size = 320) :
    (saplingSpendsMessage view).size = 320 * view.spends.length := by
  simpa [saplingSpendsMessage] using
    appendFixedExtracts_size view.spends
      (fun spend => view.bytes.extract spend.span.start
        (spend.span.stop - Zcash.Pools.Sapling.WireV4.Spend.spendAuthSigBytes))
      320 ByteArray.empty widths

/-- Each ZIP 243 Sapling Output preimage is its full 948-byte description. -/
theorem saplingOutputsMessage_size_of_widths {view : Zcash.Transaction.V4.View}
    (widths : ∀ output ∈ view.saplingOutputs,
      (view.bytes.extract output.span.start output.span.stop).size = 948) :
    (saplingOutputsMessage view).size = 948 * view.saplingOutputs.length := by
  simpa [saplingOutputsMessage] using
    appendFixedExtracts_size view.saplingOutputs
      (fun output => view.bytes.extract output.span.start output.span.stop)
      948 ByteArray.empty widths

/-- On an original V4 wire view, the codec supplies all JoinSplit footprints
and the single transaction-level public key, not separate size assumptions. -/
theorem joinSplitsMessage_size_of_wire {view : Zcash.Transaction.V4.View}
    (wire : Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next)
    (nonempty : view.joinSplits ≠ []) :
    (joinSplitsMessage view).size = 1698 * view.joinSplits.length + 32 := by
  obtain ⟨authorization, _, _, _, present, _, _, key, _, _, valid, _⟩ :=
    wire.joinSplit_public_key_source (wire.authorization_iff_nonempty.mpr nonempty)
  refine joinSplitsMessage_size_of_widths present ?_ ?_
  · intro entry member
    obtain ⟨index, inside, chosen⟩ := List.mem_iff_getElem.mp member
    have selected : view.joinSplits[index]? = some entry := List.getElem?_eq_some_iff.mpr ⟨inside, chosen⟩
    obtain ⟨_, _, _, _, _, _, _, _, entryWire, _, _, _, _, _, _, _, _, bounded, _⟩ :=
      wire.joinSplit_original_at selected
    change (entry.span.extract view.cursor.bytes).size = 1698
    rw [Span.extract_size bounded]
    exact entryWire.span_length
  · rw [Zcash.Transaction.V4.View.bytes, Span.extract_size valid]
    exact bytesSpec_length key

/-- Every original Spend contributes its first 320 bytes, including its proof
and excluding the adjacent authorization signature. -/
theorem saplingSpendsMessage_size_of_wire {view : Zcash.Transaction.V4.View}
    (wire : Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next) :
    (saplingSpendsMessage view).size = 320 * view.spends.length := by
  refine saplingSpendsMessage_size_of_widths ?_
  intro entry member
  obtain ⟨index, inside, chosen⟩ := List.mem_iff_getElem.mp member
  have selected : view.spends[index]? = some entry := List.getElem?_eq_some_iff.mpr ⟨inside, chosen⟩
  obtain ⟨_, _, _, before, after, _, _, _, _, afterProof, _, _, _, entryWire, _, _, _, _, _,
      signature, _, _, _, _, _, _, _, _, _, proofBacking, _, _, _, prefixWidth, _⟩ :=
    wire.saplingSpend_original_at selected
  have endpoint := signature.1.position_eq
  have bound : afterProof.position ≤ view.bytes.size := by
    have advance := signature.1.advances
    simpa only [Zcash.Transaction.V4.View.bytes, proofBacking] using
      Nat.le_trans advance.1.1 advance.1.2
  rw [entryWire.1, entryWire.2.1, endpoint]
  simp only [Zcash.Pools.Sapling.WireV4.Spend.spendAuthSigBytes] at *
  rw [Nat.add_sub_cancel, ByteArray.size_extract, Nat.min_eq_left bound, prefixWidth]
  omega

/-- Every original Sapling Output contributes its complete 948-byte interval. -/
theorem saplingOutputsMessage_size_of_wire {view : Zcash.Transaction.V4.View}
    (wire : Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next) :
    (saplingOutputsMessage view).size = 948 * view.saplingOutputs.length := by
  refine saplingOutputsMessage_size_of_widths ?_
  intro entry member
  obtain ⟨index, inside, chosen⟩ := List.mem_iff_getElem.mp member
  have selected : view.saplingOutputs[index]? = some entry :=
    List.getElem?_eq_some_iff.mpr ⟨inside, chosen⟩
  obtain ⟨_, _, _, before, after, _, _, _, entryWire, consumed, _, _, _, backing, _, _, _, _, _⟩ :=
    wire.saplingOutput_original_at selected
  rw [entryWire.1, entryWire.2.1, ByteArray.size_extract]
  have bound : after.position ≤ view.bytes.size := by
    simpa only [Zcash.Transaction.V4.View.bytes, backing] using
      Nat.le_trans consumed.2.2 consumed.1.2
  rw [Nat.min_eq_left bound, consumed.position_eq]
  simp [Zcash.Pools.Sapling.WireV4.Output.wireBytes]

private theorem finalFixedPrefix_size (view : Zcash.Transaction.V4.View) (context : Context)
    (prevouts sequences outputs joinSplits saplingSpends saplingOutputs : Digest) :
    (finalPrefix view context prevouts sequences outputs joinSplits saplingSpends saplingOutputs).size = 220 := by
  have p := prevouts.property
  have s := sequences.property
  have o := outputs.property
  have j := joinSplits.property
  have sp := saplingSpends.property
  have so := saplingOutputs.property
  simp [finalPrefix, appendRawHashType, appendUInt32, ByteArray.fastAppend_eq, appendLE_size,
    appendI64_size, p, s, o, j, sp, so]

/-- The final four bytes of the fixed prefix serialize all 32 raw hash-type
bits, including bits that play no role in transparent selection. -/
theorem rawHashType_full_word (view : Zcash.Transaction.V4.View) (context : Context)
    (prevouts sequences outputs joins spends saplingOutputs : Digest) :
    (finalPrefix view context prevouts sequences outputs joins spends saplingOutputs).extract 216 220 =
      appendUInt32 ByteArray.empty context.rawHashType := by
  let before :=
    let out := appendLE ByteArray.empty 4 view.version.original.toNat
    let out := appendUInt32 out view.groupId
    let out := out.fastAppend prevouts.val
    let out := out.fastAppend sequences.val
    let out := out.fastAppend outputs.val
    let out := out.fastAppend joins.val
    let out := out.fastAppend spends.val
    let out := out.fastAppend saplingOutputs.val
    let out := appendUInt32 out view.lockTime
    appendI64 (appendUInt32 out view.expiryHeight) view.saplingBalance
  have size : before.size = 216 := by
    simp [before, appendUInt32, appendLE_size, appendI64_size, ByteArray.fastAppend_eq,
      prevouts.property, sequences.property, outputs.property, joins.property, spends.property,
      saplingOutputs.property]
  have framed : finalPrefix view context prevouts sequences outputs joins spends saplingOutputs =
      before ++ appendUInt32 ByteArray.empty context.rawHashType :=
    appendUInt32_prefix before context.rawHashType
  rw [framed]
  simpa only [size, appendUInt32, appendLE_size, ByteArray.size_empty] using
    ByteArray.extract_append_eq_right (a := before) (b := appendUInt32 ByteArray.empty context.rawHashType)
      (i := before.size) (j := before.size + (appendUInt32 ByteArray.empty context.rawHashType).size) rfl rfl

/-- The no-transparent-input V4 final preimage is always exactly 220 bytes. -/
theorem finalMessage_noTransparentInput_size {view : Zcash.Transaction.V4.View}
    {context : Context} {prevouts sequences outputs joinSplits saplingSpends saplingOutputs : Digest}
    {message : ByteArray} (target : context.target = .noTransparentInput)
    (built : finalMessage view context prevouts sequences outputs joinSplits saplingSpends saplingOutputs =
      some message) :
    message.size = 220 := by
  simp only [finalMessage, target, Option.some.injEq] at built
  subst message
  exact finalFixedPrefix_size view context prevouts sequences outputs joinSplits saplingSpends saplingOutputs

/-- A transparent final preimage adds the selected outpoint, CompactSize-framed
script, signed spent amount, and selected sequence. -/
theorem finalMessage_transparent_size {view : Zcash.Transaction.V4.View}
    {context : Context} {prevouts sequences outputs joinSplits saplingSpends saplingOutputs : Digest}
    {index : Nat} {scriptCode : ByteArray} {amount : Int}
    {input : Zcash.Transaction.Transparent.Wire.InputView} {message : ByteArray}
    (target : context.target = .transparent index scriptCode amount)
    (selected : view.inputs[index]? = some input)
    (built : finalMessage view context prevouts sequences outputs joinSplits saplingSpends saplingOutputs =
      some message) :
    message.size = 268 + compactSizeWidth scriptCode.size + scriptCode.size := by
  simp only [finalMessage, target, selected, Option.some.injEq] at built
  subst message
  simp only [appendUInt32]
  rw [appendLE_size, appendI64_size, appendVarBytes_size, appendOutPoint_size]
  have fixed := finalFixedPrefix_size view context prevouts sequences outputs joinSplits saplingSpends saplingOutputs
  omega

theorem finalMessage_transparent_emptyScript_size {view : Zcash.Transaction.V4.View}
    {context : Context} {prevouts sequences outputs joinSplits saplingSpends saplingOutputs : Digest}
    {index : Nat} {amount : Int} {input : Zcash.Transaction.Transparent.Wire.InputView}
    {message : ByteArray}
    (target : context.target = .transparent index ByteArray.empty amount)
    (selected : view.inputs[index]? = some input)
    (built : finalMessage view context prevouts sequences outputs joinSplits saplingSpends saplingOutputs =
      some message) :
    message.size = 269 := by
  have sized := finalMessage_transparent_size target selected built
  simpa [compactSizeWidth] using sized

end Zcash.Transaction.SignatureDigest.V4
