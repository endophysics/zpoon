module

public import Zcash.Transaction.SignatureDigest.Sprout.Proofs

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.Sprout

open Zcash.Encoding.Fields Zcash.Encoding.Words

/-- The suffix word remains recoverable even when the preceding fields have
changed. This is a byte-serialization claim, not a hash injectivity claim. -/
theorem appendUInt32_suffix_injective {left right : ByteArray} {a b : UInt32}
    (same : appendUInt32 left a = appendUInt32 right b) : a = b := by
  have sizes : left.size = right.size := by
    have lengths := congrArg ByteArray.size same
    simp only [appendUInt32, appendLE_size] at lengths
    omega
  have first := appendUInt32_spec_with_suffix left a ByteArray.empty
  have second := appendUInt32_spec_with_suffix right b ByteArray.empty
  simp only [ByteArray.append_empty] at first second
  have decodedA := (readUInt32_iff _ _ _).mpr first
  have decodedB := (readUInt32_iff _ _ _).mpr second
  rw [← same, ← sizes] at decodedB
  have pair := Except.ok.inj (decodedA.symm.trans decodedB)
  exact congrArg Prod.fst pair

/-- Different raw type words cannot produce the same successful preimage,
including when mode selection or other transaction fields also differ. -/
theorem rawHashType_included {left right : Legacy.View} {lc rc : Context}
    {bytes : ByteArray} (l : preimage left lc = .ok bytes)
    (r : preimage right rc = .ok bytes) : lc.rawHashType = rc.rawHashType := by
  cases hl : check left lc with
  | error e => simp [preimage, hl, Functor.map, Except.map] at l
  | ok u =>
    cases u
    cases hr : check right rc with
    | error e => simp [preimage, hr, Functor.map, Except.map] at r
    | ok u =>
      cases u
      simp [preimage, hl, hr, Bind.bind, Except.bind, pure, Pure.pure, Except.pure] at l r
      apply appendUInt32_suffix_injective
      exact l.trans r.symm

/-- The version word at the head is recoverable without imposing any
constraint on the remaining transaction fields. -/
theorem appendUInt32_head_injective {a b : UInt32} {left right : ByteArray}
    (same : appendUInt32 ByteArray.empty a ++ left =
      appendUInt32 ByteArray.empty b ++ right) : a = b := by
  have first := appendUInt32_spec_with_suffix ByteArray.empty a left
  have second := appendUInt32_spec_with_suffix ByteArray.empty b right
  have decodedA := (readUInt32_iff _ _ _).mpr first
  have decodedB := (readUInt32_iff _ _ _).mpr second
  simp only [appendUInt32, appendLE_size, ByteArray.size_empty, Nat.zero_add] at decodedA decodedB
  unfold appendUInt32 at same
  rw [← same] at decodedB
  have pair := Except.ok.inj (decodedA.symm.trans decodedB)
  exact congrArg Prod.fst pair

/-- A successful preimage commits the unnormalized original version word,
even if every other field differs. -/
theorem version_included {left right : Legacy.View} {lc rc : Context}
    {bytes : ByteArray} (lb : Bounds left lc) (rb : Bounds right rc)
    (l : preimage left lc = .ok bytes) (r : preimage right rc = .ok bytes) :
    left.version.original = right.version.original := by
  have ls := (preimage_iff lb).mp l
  have rs := (preimage_iff rb).mp r
  rcases ls with ⟨_, versionL, inputL, outputL, lockL, joinsL, rawL,
    lv, _, _, _, _, _, lj⟩
  rcases rs with ⟨_, versionR, inputR, outputR, lockR, joinsR, rawR,
    rv, _, _, _, _, _, rj⟩
  have le : versionL = appendUInt32 ByteArray.empty left.version.original :=
    lv.2.trans (V3.uint32Bytes_appendUInt32 _).2.symm
  have re : versionR = appendUInt32 ByteArray.empty right.version.original :=
    rv.2.trans (V3.uint32Bytes_appendUInt32 _).2.symm
  have joinedL := V3.orderedJoin_eq_foldr lj
  have joinedR := V3.orderedJoin_eq_foldr rj
  simp only [List.foldr_cons, List.foldr_nil, ByteArray.append_empty, le] at joinedL
  simp only [List.foldr_cons, List.foldr_nil, ByteArray.append_empty, re] at joinedR
  apply appendUInt32_head_injective
  exact joinedL.symm.trans joinedR

/-- The transaction JoinSplit signature is replaced, never copied, in a
nonempty effective-V2 extension. -/
theorem joinSignature_ignored (body : EffectiveV2.View)
    (auth : JoinSplitAuthorization.AuthorizationView) (signature : Span) :
    joinSplitBytes (.effectiveV2 { body with authorization := some auth }) =
      joinSplitBytes (.effectiveV2 { body with
        authorization := some { auth with signature := signature } }) := by
  rfl

/-- Replacing the JoinSplit signature leaves the complete preimage unchanged. -/
theorem joinSignature_preimage_ignored (body : EffectiveV2.View) (ctx : Context)
    (auth : JoinSplitAuthorization.AuthorizationView) (signature : Span) :
    preimage (.effectiveV2 { body with authorization := some auth }) ctx =
      preimage (.effectiveV2 { body with
        authorization := some { auth with signature := signature } }) ctx := by
  rfl

/-- A NONE output component does not depend on any output values or scripts. -/
theorem none_outputs_independent (left right : Legacy.View) (ctx : Context)
    (mode : V3.isNone ctx.rawHashType = true) :
    outputBytes left ctx = outputBytes right ctx := by
  simp [outputBytes, mode]

/-- Script signatures stored in transaction inputs never enter a transformed
input; the supplied executing scriptCode is used at the selected ordinal. -/
theorem input_scriptSig_ignored (ctx : Context) (out : ByteArray) (i : Nat)
    (input : Transparent.Wire.InputView) (replacement : Span) :
    appendInput ctx out (i, input) =
      appendInput ctx out (i, { input with scriptSig := replacement }) := by
  rfl

/-- Replacing every stored scriptSig, independently at each original input,
leaves the selected input serialization unchanged. -/
theorem inputBytes_scripts_ignored (body : V1.View) (ctx : Context)
    (replace : Transparent.Wire.InputView → Span) :
    inputBytes (.v1 { body with inputs := (body.inputs.map
      (fun input => { input with scriptSig := replace input })) }) ctx =
    inputBytes (.v1 body) ctx := by
  cases acp : V3.anyoneCanPay ctx.rawHashType <;>
    simp [inputBytes, selectedInputs, Legacy.View.inputs, acp, List.zipIdx_map, List.map_map,
      List.filter_map, List.foldl_map, Function.comp_def, appendInput]

theorem inputBytes_scripts_ignored_v2 (body : EffectiveV2.View) (ctx : Context)
    (replace : Transparent.Wire.InputView → Span) :
    inputBytes (.effectiveV2 { body with inputs := (body.inputs.map
      (fun input => { input with scriptSig := replace input })) }) ctx =
    inputBytes (.effectiveV2 body) ctx := by
  cases acp : V3.anyoneCanPay ctx.rawHashType <;>
    simp [inputBytes, selectedInputs, Legacy.View.inputs, acp, List.zipIdx_map, List.map_map,
      List.filter_map, List.foldl_map, Function.comp_def, appendInput]

/-- Every stored unlocking script can be changed without affecting the V1
message; the externally supplied executing scriptCode remains fixed. -/
theorem preimage_scripts_ignored_v1 (body : V1.View) (ctx : Context)
    (replace : Transparent.Wire.InputView → Span) :
    preimage (.v1 { body with inputs := (body.inputs.map
      (fun input => { input with scriptSig := replace input })) }) ctx =
    preimage (.v1 body) ctx := by
  have outputSame :
      outputBytes (.v1 { body with inputs := (body.inputs.map
        (fun input => { input with scriptSig := replace input })) }) ctx =
      outputBytes (.v1 body) ctx := by rfl
  have joinsSame :
      joinSplitBytes (.v1 { body with inputs := (body.inputs.map
        (fun input => { input with scriptSig := replace input })) }) =
      joinSplitBytes (.v1 body) := by rfl
  simp [preimage, check, Legacy.View.inputs, Legacy.View.outputs,
    Legacy.View.version, Legacy.View.lockTime, inputBytes_scripts_ignored,
    outputSame, joinsSame]

theorem preimage_scripts_ignored_v2 (body : EffectiveV2.View) (ctx : Context)
    (replace : Transparent.Wire.InputView → Span) :
    preimage (.effectiveV2 { body with inputs := (body.inputs.map
      (fun input => { input with scriptSig := replace input })) }) ctx =
    preimage (.effectiveV2 body) ctx := by
  have outputSame :
      outputBytes (.effectiveV2 { body with inputs := (body.inputs.map
        (fun input => { input with scriptSig := replace input })) }) ctx =
      outputBytes (.effectiveV2 body) ctx := by rfl
  have joinsSame :
      joinSplitBytes (.effectiveV2 { body with inputs := (body.inputs.map
        (fun input => { input with scriptSig := replace input })) }) =
      joinSplitBytes (.effectiveV2 body) := by rfl
  simp [preimage, check, Legacy.View.inputs, Legacy.View.outputs,
    Legacy.View.version, Legacy.View.lockTime, inputBytes_scripts_ignored_v2,
    outputSame, joinsSame]

/-- NONE and SINGLE erase another input's sequence, without changing its
outpoint or substituting its script. -/
theorem other_sequence_ignored (ctx : Context) (out : ByteArray) (i : Nat)
    (input : Transparent.Wire.InputView) (replacement : UInt32)
    (other : selectedIndex ctx ≠ some i)
    (mode : V3.isNone ctx.rawHashType = true ∨ V3.isSingle ctx.rawHashType = true) :
    appendInput ctx out (i, input) =
      appendInput ctx out (i, { input with sequence := replacement }) := by
  rcases mode with noneMode | singleMode
  · simp [appendInput, other, noneMode]
  · simp [appendInput, other, singleMode]

/-- Every input occurrence retained by ANYONECANPAY has the selected original
ordinal; this remains true when distinct occurrences have equal fields. -/
theorem acp_retains_only_selected (view : Legacy.View) (ctx : Context)
    (i : Nat) (input : Transparent.Wire.InputView)
    (acp : V3.anyoneCanPay ctx.rawHashType = true)
    (member : (i, input) ∈ SourceInputs view ctx) :
    selectedIndex ctx = some i := by
  simp [SourceInputs, acp] at member
  exact member.2

/-- Every retained tagged occurrence denotes the element at that exact
original ordinal, rather than a merely equal-looking member. -/
theorem sourceInputs_original_ordinal (view : Legacy.View) (ctx : Context)
    (i : Nat) (input : Transparent.Wire.InputView)
    (member : (i, input) ∈ SourceInputs view ctx) :
    view.inputs[i]? = some input := by
  have mapped : (i, input) ∈ view.inputs.zipIdx.map (fun (item, index) => (index, item)) := by
    cases acp : V3.anyoneCanPay ctx.rawHashType with
    | false => simpa [SourceInputs, acp] using member
    | true =>
      simp only [SourceInputs, acp, if_true, List.mem_filter] at member
      exact member.1
  obtain ⟨⟨item, index⟩, present, eq⟩ := List.mem_map.mp mapped
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  have ordinal := List.mem_zipIdx present
  apply List.getElem?_eq_some_iff.mpr
  refine ⟨by omega, ?_⟩
  simpa using ordinal.2.2.symm

/-- The transformation includes every original ordinal in non-ACP mode and
includes the selected ordinal in ACP mode. -/
theorem sourceInputs_complete (view : Legacy.View) (ctx : Context)
    (i : Nat) (input : Transparent.Wire.InputView)
    (found : view.inputs[i]? = some input)
    (selected : V3.anyoneCanPay ctx.rawHashType = false ∨ selectedIndex ctx = some i) :
    (i, input) ∈ SourceInputs view ctx := by
  have indexed : (view.inputs.zipIdx)[i]? = some (input, i) := by
    simpa [List.getElem?_zipIdx, found]
  have present := List.mem_of_getElem? indexed
  have mapped : (i, input) ∈ view.inputs.zipIdx.map (fun (item, index) => (index, item)) :=
    List.mem_map.mpr ⟨(input, i), present, rfl⟩
  rcases selected with nonAcp | chosen
  · simpa [SourceInputs, nonAcp] using mapped
  · cases acp : V3.anyoneCanPay ctx.rawHashType with
    | false => simpa [SourceInputs, acp] using mapped
    | true =>
      simp only [SourceInputs, acp, ite_true, List.mem_filter]
      exact ⟨mapped, by simp [chosen]⟩

/-- NONE and SINGLE are disjoint base modes, even for undefined upper bits. -/
theorem none_not_single (raw : UInt32) (noneMode : V3.isNone raw = true) :
    V3.isSingle raw = false := by
  simp [V3.isNone] at noneMode
  simp [V3.isSingle, noneMode]

/-- NONE ignores the entire output vector for either legacy layout. -/
theorem none_outputs_preimage_v1 (body : V1.View) (ctx : Context)
    (outputs : List Transparent.Wire.OutputView)
    (mode : V3.isNone ctx.rawHashType = true) :
    preimage (.v1 { body with outputs }) ctx = preimage (.v1 body) ctx := by
  have single := none_not_single ctx.rawHashType mode
  simp [preimage, check, outputBytes, selectedInputs, inputBytes, joinSplitBytes,
    Legacy.View.inputs, Legacy.View.outputs, Legacy.View.cursor, Legacy.View.version,
    Legacy.View.lockTime, mode, single]

theorem none_outputs_preimage_v2 (body : EffectiveV2.View) (ctx : Context)
    (outputs : List Transparent.Wire.OutputView)
    (mode : V3.isNone ctx.rawHashType = true) :
    preimage (.effectiveV2 { body with outputs }) ctx = preimage (.effectiveV2 body) ctx := by
  have single := none_not_single ctx.rawHashType mode
  simp [preimage, check, outputBytes, selectedInputs, inputBytes, joinSplitBytes,
    Legacy.View.inputs, Legacy.View.outputs, Legacy.View.cursor, Legacy.View.version,
    Legacy.View.lockTime, EffectiveV2.View.bytes, mode, single]

/-- The selected SINGLE output is the output at the original ordinal, preceded
by exactly that many independently specified null-output slots. -/
theorem single_selected_output {view : Legacy.View} {ctx : Context}
    {bytes : ByteArray} {i : Nat} {script : ByteArray} {amount : Int}
    (source : Preimage view ctx bytes)
    (target : ctx.target = .transparent i script amount)
    (noneMode : V3.isNone ctx.rawHashType = false)
    (singleMode : V3.isSingle ctx.rawHashType = true) :
    ∃ output count padding selected outputBytes,
      view.outputs[i]? = some output ∧
      V3.CompactSizeBytes (i + 1) count ∧ NullOutput padding ∧
      OutputFields view output selected ∧
      V3.OrderedJoin (count :: ((List.range i).map (fun _ => padding) ++ [selected]))
        outputBytes := by
  rcases source with ⟨_, version, inputs, outputs, lock, joins, raw,
    _, _, outputSource, _, _, _, _⟩
  simp [OutputVector, noneMode, singleMode, selectedIndex, target] at outputSource
  obtain ⟨output, found, count, hc, padding, hp, selected, ho, joined⟩ := outputSource
  exact ⟨output, count, padding, selected, outputs, found, hc, hp, ho, joined⟩

end Zcash.Transaction.SignatureDigest.Sprout
