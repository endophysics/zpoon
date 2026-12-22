module

public import Zcash.Transaction.SignatureDigest.Sprout.Spec
public import Zcash.Transaction.SignatureDigest.Sprout.Exec
public import Zcash.Transaction.SignatureDigest.V3.FinalProofs

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.Sprout

open Zcash.Encoding.Fields Zcash.Encoding.Words
open Zcash.Transaction.SignatureDigest.V3

/-- Each rewritten input has exactly the independently specified outpoint,
script framing and sequence fields. -/
theorem inputFields_iff (ctx : Context) (i : Nat)
    (input : Transparent.Wire.InputView)
    (scriptBound : (selectedScript ctx).size ≤ maxCompactSize64)
    (bytes : ByteArray) :
    InputFields ctx i input bytes ↔ bytes = appendInput ctx ByteArray.empty (i, input) := by
  let script := if selectedIndex ctx = some i then selectedScript ctx else ByteArray.empty
  let sequence : UInt32 :=
    if selectedIndex ctx ≠ some i ∧ (isNone ctx.rawHashType ∨ isSingle ctx.rawHashType)
      then 0 else input.sequence
  have bound : script.size ≤ maxCompactSize64 := by
    dsimp [script]
    split <;> simp_all [maxCompactSize64]
  have sourceOut := appendOutPoint_source input.previousOutput
  have sourceLen := compactSizeBytes_appendCompactSize64 script.size bound
  have sourceSeq := uint32Bytes_appendUInt32 sequence
  have writer :
      appendInput ctx ByteArray.empty (i, input) =
        ( [appendOutPoint ByteArray.empty input.previousOutput,
            appendCompactSize64 ByteArray.empty script.size, script,
            appendUInt32 ByteArray.empty sequence] : List ByteArray).foldr (· ++ ·) ByteArray.empty := by
    simp only [appendInput]
    change appendUInt32 (appendVarBytes (appendOutPoint ByteArray.empty input.previousOutput)
      (if selectedIndex ctx == some i then selectedScript ctx else ByteArray.empty))
      (if !(selectedIndex ctx == some i) && (isNone ctx.rawHashType || isSingle ctx.rawHashType)
        then 0 else input.sequence) = _
    have generic (s : ByteArray) (n : UInt32) :
        appendUInt32 (appendVarBytes (appendOutPoint ByteArray.empty input.previousOutput) s) n =
          ([appendOutPoint ByteArray.empty input.previousOutput,
            appendCompactSize64 ByteArray.empty s.size, s,
            appendUInt32 ByteArray.empty n] : List ByteArray).foldr (· ++ ·) ByteArray.empty := by
      rw [appendUInt32_prefix, appendVarBytes_prefix]
      unfold appendVarBytes
      simp only [ByteArray.fastAppend_eq, List.foldr_cons, List.foldr_nil, ByteArray.append_empty]
      rw [ByteArray.append_assoc, ByteArray.append_assoc]
    by_cases selected : selectedIndex ctx = some i
    · simpa [selected, script, sequence] using generic (selectedScript ctx) input.sequence
    · simpa [selected, script, sequence] using generic ByteArray.empty
        (if isNone ctx.rawHashType || isSingle ctx.rawHashType then 0 else input.sequence)
  constructor
  · rintro ⟨outpoint, len, seq, outSpec, lenSpec, seqSpec, joined⟩
    have outEq := outPointBytes_eq_appendOutPoint outSpec
    have lenEq : len = appendCompactSize64 ByteArray.empty script.size := by
      exact lenSpec.2.trans sourceLen.2.symm
    have seqEq : seq = appendUInt32 ByteArray.empty sequence := by
      exact seqSpec.2.trans sourceSeq.2.symm
    rw [orderedJoin_eq_foldr joined, outEq, lenEq, seqEq, writer]
  · intro equality
    rw [equality, writer]
    exact ⟨_, _, _, sourceOut, sourceLen, sourceSeq, orderedJoin_foldr _⟩

private theorem appendInput_prefix (ctx : Context) (out : ByteArray)
    (entry : Nat × Transparent.Wire.InputView) :
    appendInput ctx out entry = out ++ appendInput ctx ByteArray.empty entry := by
  rcases entry with ⟨i, input⟩
  unfold appendInput
  change appendUInt32 (appendVarBytes (appendOutPoint out input.previousOutput) _) _ =
    out ++ appendUInt32 (appendVarBytes (appendOutPoint ByteArray.empty input.previousOutput) _) _
  conv => rhs; rw [appendUInt32_prefix, appendVarBytes_prefix]
  rw [appendUInt32_prefix, appendVarBytes_prefix, appendOutPoint_prefix]
  simp [ByteArray.append_assoc]

private theorem foldl_fields {α : Type} (write : ByteArray → α → ByteArray)
    (appendField : ∀ out item, write out item = out ++ write ByteArray.empty item)
    (items : List α) (out : ByteArray) :
    items.foldl write out = out ++ (items.map (write ByteArray.empty)).foldr (· ++ ·) ByteArray.empty := by
  induction items generalizing out with
  | nil => simp
  | cons item items ih =>
    simp only [List.foldl_cons, List.map_cons, List.foldr_cons]
    rw [ih, appendField out item, ByteArray.append_assoc]

theorem inputVector_iff (view : Legacy.View) (ctx : Context)
    (scriptBound : (selectedScript ctx).size ≤ maxCompactSize64)
    (countBound : (SourceInputs view ctx).length ≤ maxCompactSize64) (bytes : ByteArray) :
    InputVector view ctx bytes ↔ bytes = inputBytes view ctx := by
  let entries := SourceInputs view ctx
  let field := fun entry : Nat × Transparent.Wire.InputView =>
    appendInput ctx ByteArray.empty entry
  have countSource := compactSizeBytes_appendCompactSize64 entries.length countBound
  have sources (entries : List (Nat × Transparent.Wire.InputView)) :
      InputFieldList ctx entries (entries.map field) := by
    induction entries with
    | nil => exact .nil
    | cons entry rest ih =>
      exact .cons ((inputFields_iff ctx entry.1 entry.2 scriptBound _).mpr rfl) ih
  have fieldsEq {entries : List (Nat × Transparent.Wire.InputView)} {fields : List ByteArray}
      (source : InputFieldList ctx entries fields) :
      fields = entries.map field := by
    induction source with
    | nil => rfl
    | @cons entry bytes entries fields first tail ih =>
      simp only [List.map_cons, ih]
      rw [(inputFields_iff ctx entry.1 entry.2 scriptBound _).mp first]
  have writer :
      inputBytes view ctx = appendCompactSize64 ByteArray.empty entries.length ++
        (entries.map field).foldr (· ++ ·) ByteArray.empty := by
    simpa [inputBytes, selectedInputs, SourceInputs, entries] using
      foldl_fields (appendInput ctx) (appendInput_prefix ctx) entries
        (appendCompactSize64 ByteArray.empty entries.length)
  constructor
  · rintro ⟨count, fields, countSpec, fieldSpec, joined⟩
    have countEq := countSpec.2.trans countSource.2.symm
    rw [orderedJoin_eq_foldr joined, countEq, fieldsEq fieldSpec, writer]
    rfl
  · intro equality
    rw [equality, writer]
    exact ⟨_, _, countSource, sources entries, .cons (orderedJoin_foldr _)⟩

private theorem foldr_bytes_tail (fields : List ByteArray) (tail : ByteArray) :
    fields.foldr (· ++ ·) tail = fields.foldr (· ++ ·) ByteArray.empty ++ tail := by
  induction fields with
  | nil => simp
  | cons field fields ih => simp only [List.foldr_cons, ih, ByteArray.append_assoc]

theorem joinSplitVector_iff (view : Legacy.View)
    (bound : match view with
      | .v1 _ => True
      | .effectiveV2 body => body.joinSplits.length ≤ maxCompactSize64)
    (bytes : ByteArray) : JoinSplitVector view bytes ↔ bytes = joinSplitBytes view := by
  cases view with
  | v1 body => rfl
  | effectiveV2 body =>
    let fields := body.joinSplits.map (fun js => js.span.extract body.bytes)
    have countSource := compactSizeBytes_appendCompactSize64 body.joinSplits.length bound
    have serial :
        body.joinSplits.foldl
            (fun out js => out.fastAppend (js.span.extract body.bytes))
            (appendCompactSize64 ByteArray.empty body.joinSplits.length) =
          appendCompactSize64 ByteArray.empty body.joinSplits.length ++
            fields.foldr (· ++ ·) ByteArray.empty := by
      simpa [fields, ByteArray.fastAppend_eq] using
        (foldl_fields (fun out js => out.fastAppend (js.span.extract body.bytes))
          (by intro out item; simp [ByteArray.fastAppend_eq]) body.joinSplits
          (appendCompactSize64 ByteArray.empty body.joinSplits.length))
    simp only [JoinSplitVector, joinSplitBytes]
    constructor
    · rintro ⟨count, countSpec, joined⟩
      have countEq := countSpec.2.trans countSource.2.symm
      rw [orderedJoin_eq_foldr joined, countEq, serial]
      cases he : body.joinSplits.isEmpty <;> cases ha : body.authorization <;>
        simp [fields, he, ha, ByteArray.fastAppend_eq, ByteArray.append_assoc] <;>
        rw [foldr_bytes_tail]
    · intro equal
      subst bytes
      refine ⟨_, countSource, ?_⟩
      rw [serial]
      have joined := orderedJoin_foldr
        (appendCompactSize64 ByteArray.empty body.joinSplits.length ::
          (fields ++ if body.joinSplits.isEmpty then [] else
            match body.authorization with
            | none => []
            | some auth => [auth.publicKey.extract body.bytes,
                (List.replicate 64 (0 : UInt8)).toByteArray]))
      cases he : body.joinSplits.isEmpty <;> cases ha : body.authorization <;>
        simp [fields, he, ha, ByteArray.fastAppend_eq, ByteArray.append_assoc] at joined ⊢ <;>
        first | exact joined | (rw [foldr_bytes_tail] at joined; exact joined)

theorem outputFields_iff (view : Legacy.View) (output : Transparent.Wire.OutputView)
    (valueBound : I64InRange output.value)
    (scriptBound : (output.scriptPubKey.extract view.cursor.bytes).size ≤ maxCompactSize64)
    (bytes : ByteArray) :
    OutputFields view output bytes ↔ bytes = appendOutput view ByteArray.empty output := by
  let script := output.scriptPubKey.extract view.cursor.bytes
  have amount := i64Bytes_appendI64 output.value valueBound
  have length := compactSizeBytes_appendCompactSize64 script.size scriptBound
  have writer :
      appendOutput view ByteArray.empty output =
        ([appendI64 ByteArray.empty output.value,
          appendCompactSize64 ByteArray.empty script.size, script] : List ByteArray).foldr
          (· ++ ·) ByteArray.empty := by
    unfold appendOutput appendVarBytes
    rw [appendCompactSize64_prefix]
    simp [script, ByteArray.fastAppend_eq, ByteArray.append_assoc]
  constructor
  · rintro ⟨v, l, hv, hl, joined⟩
    have veq := hv.2.trans amount.2.symm
    have leq := hl.2.trans length.2.symm
    rw [orderedJoin_eq_foldr joined, veq, leq, writer]
  · intro equality
    rw [equality, writer]
    exact ⟨_, _, amount, length, orderedJoin_foldr _⟩

private theorem appendOutput_prefix (view : Legacy.View) (out : ByteArray)
    (output : Transparent.Wire.OutputView) :
    appendOutput view out output = out ++ appendOutput view ByteArray.empty output := by
  unfold appendOutput
  conv => rhs; rw [appendVarBytes_prefix]
  rw [appendVarBytes_prefix, appendI64_prefix]
  rw [appendI64_prefix]
  simp [ByteArray.append_assoc]

private theorem nullOutput_iff (bytes : ByteArray) :
    NullOutput bytes ↔ bytes = appendNullOutput ByteArray.empty := by
  have v := i64Bytes_appendI64 (-1) (by decide)
  have l := compactSizeBytes_appendCompactSize64 0 (by decide)
  have writer :
      appendNullOutput ByteArray.empty =
        appendI64 ByteArray.empty (-1) ++ appendCompactSize64 ByteArray.empty 0 := by
    unfold appendNullOutput appendVarBytes
    rw [appendCompactSize64_prefix]
    simp
  constructor
  · rintro ⟨amount, length, ha, hl, joined⟩
    rw [orderedJoin_eq_foldr joined, ha.2.trans v.2.symm, hl.2.trans l.2.symm, writer]
    simp
  · intro equality
    rw [equality, writer]
    exact ⟨_, _, v, l, by
      simpa using (orderedJoin_foldr
        [appendI64 ByteArray.empty (-1), appendCompactSize64 ByteArray.empty 0])⟩

private theorem outputList_iff (view : Legacy.View) (outputs : List Transparent.Wire.OutputView)
    (bound : ∀ output ∈ outputs, I64InRange output.value ∧
      (output.scriptPubKey.extract view.cursor.bytes).size ≤ maxCompactSize64)
    (fields : List ByteArray) :
    OutputFieldList view outputs fields ↔
      fields = outputs.map (appendOutput view ByteArray.empty) := by
  constructor
  · intro source
    induction source with
    | nil => rfl
    | @cons output outputs bytes fields first tail ih =>
      have b := bound output (by simp)
      have rest := ih (fun output member => bound output (by simp [member]))
      simp only [List.map_cons, rest]
      rw [(outputFields_iff view output b.1 b.2 _).mp first]
  · intro eq
    subst fields
    induction outputs with
    | nil => exact .nil
    | cons output outputs ih =>
      have b := bound output (by simp)
      exact .cons ((outputFields_iff view output b.1 b.2 _).mpr rfl)
        (ih (fun output member => bound output (by simp [member])))

private theorem outputsAll_iff (view : Legacy.View)
    (countBound : view.outputs.length ≤ maxCompactSize64)
    (outputBound : ∀ output ∈ view.outputs, I64InRange output.value ∧
      (output.scriptPubKey.extract view.cursor.bytes).size ≤ maxCompactSize64)
    (bytes : ByteArray) :
    (∃ count fields, CompactSizeBytes view.outputs.length count ∧
      OutputFieldList view view.outputs fields ∧ OrderedJoin (count :: fields) bytes) ↔
    bytes = view.outputs.foldl (appendOutput view)
      (appendCompactSize64 ByteArray.empty view.outputs.length) := by
  have count := compactSizeBytes_appendCompactSize64 view.outputs.length countBound
  have writer := foldl_fields (appendOutput view) (appendOutput_prefix view) view.outputs
    (appendCompactSize64 ByteArray.empty view.outputs.length)
  constructor
  · rintro ⟨c, fields, cs, fs, joined⟩
    rw [orderedJoin_eq_foldr joined, cs.2.trans count.2.symm,
      (outputList_iff view view.outputs outputBound fields).mp fs, writer]
    rfl
  · intro eq
    rw [eq, writer]
    exact ⟨_, _, count, (outputList_iff view view.outputs outputBound _).mpr rfl,
      .cons (orderedJoin_foldr _)⟩

private theorem appendNullOutput_prefix (out : ByteArray) :
    appendNullOutput out = out ++ appendNullOutput ByteArray.empty := by
  unfold appendNullOutput
  conv => rhs; rw [appendVarBytes_prefix]
  rw [appendVarBytes_prefix, appendI64_prefix]
  rw [appendI64_prefix]
  simp [ByteArray.append_assoc]

private theorem outputSingle_iff (view : Legacy.View) (i : Nat)
    (output : Transparent.Wire.OutputView) (found : view.outputs[i]? = some output)
    (countBound : view.outputs.length ≤ maxCompactSize64)
    (outputBound : ∀ output ∈ view.outputs, I64InRange output.value ∧
      (output.scriptPubKey.extract view.cursor.bytes).size ≤ maxCompactSize64)
    (bytes : ByteArray) :
    (∃ count padding selected,
      CompactSizeBytes (i + 1) count ∧ NullOutput padding ∧
      OutputFields view output selected ∧
      OrderedJoin (count :: ((List.range i).map (fun _ => padding) ++ [selected])) bytes) ↔
    bytes = appendOutput view
      ((List.range i).foldl (fun out _ => appendNullOutput out)
        (appendCompactSize64 ByteArray.empty (i + 1))) output := by
  have within : i < view.outputs.length := (List.getElem?_eq_some_iff.mp found).choose
  have count := compactSizeBytes_appendCompactSize64 (i + 1) (by omega)
  have ob := outputBound output (List.mem_of_getElem? found)
  have outputSource := (outputFields_iff view output ob.1 ob.2 _).mpr rfl
  have nullSource := (nullOutput_iff _).mpr rfl
  have writer :
      appendOutput view ((List.range i).foldl (fun out _ => appendNullOutput out)
        (appendCompactSize64 ByteArray.empty (i + 1))) output =
      ([appendCompactSize64 ByteArray.empty (i + 1)] ++
        (List.range i).map (fun _ => appendNullOutput ByteArray.empty) ++
        [appendOutput view ByteArray.empty output]).foldr (· ++ ·) ByteArray.empty := by
    rw [appendOutput_prefix, foldl_fields
      (fun out (_ : Nat) => appendNullOutput out)
      (by intro out item; exact appendNullOutput_prefix out)]
    simp only [List.foldr_append, List.foldr_cons, List.foldr_nil, ByteArray.append_empty]
    conv => rhs; rw [foldr_bytes_tail]
    simp [ByteArray.append_assoc]
  constructor
  · rintro ⟨c, p, s, hc, hp, hs, joined⟩
    rw [orderedJoin_eq_foldr joined, hc.2.trans count.2.symm,
      (nullOutput_iff p).mp hp, (outputFields_iff view output ob.1 ob.2 s).mp hs, writer]
    rfl
  · intro equality
    rw [equality, writer]
    exact ⟨_, _, _, count, nullSource, outputSource, by
      simpa using orderedJoin_foldr
        (appendCompactSize64 ByteArray.empty (i + 1) ::
          ((List.range i).map (fun _ => appendNullOutput ByteArray.empty) ++
            [appendOutput view ByteArray.empty output]))⟩

theorem outputVector_iff (view : Legacy.View) (ctx : Context)
    (valid : ContextValid view ctx)
    (countBound : view.outputs.length ≤ maxCompactSize64)
    (outputBound : ∀ output ∈ view.outputs, I64InRange output.value ∧
      (output.scriptPubKey.extract view.cursor.bytes).size ≤ maxCompactSize64)
    (bytes : ByteArray) : OutputVector view ctx bytes ↔ bytes = outputBytes view ctx := by
  cases hn : isNone ctx.rawHashType with
  | true =>
    have zero := compactSizeBytes_appendCompactSize64 0 (by decide)
    simp [OutputVector, outputBytes, hn, CompactSizeBytes, zero.2]
  | false =>
    cases hs : isSingle ctx.rawHashType with
    | false =>
      simpa [OutputVector, outputBytes, hn, hs] using
        outputsAll_iff view countBound outputBound bytes
    | true =>
      cases ht : ctx.target with
      | noTransparentInput =>
        have impossible := valid.2.1
        simp [ContextValid, ht, hs] at impossible
      | transparent i script amount =>
        have within : i < view.outputs.length := by
          have h := valid.2.1
          simpa [ht, hs] using h
        cases found : view.outputs[i]? with
        | none =>
          simp [List.getElem?_eq_none_iff, Nat.not_le_of_lt within] at found
        | some output =>
          simpa [OutputVector, outputBytes, hn, hs, selectedIndex, ht, found] using
            outputSingle_iff view i output found countBound outputBound bytes

theorem check_iff (view : Legacy.View) (ctx : Context) :
    check view ctx = .ok () ↔ ContextValid view ctx := by
  cases view <;> cases ctx with
  | mk branch raw target =>
    cases target <;> cases hs : isSingle raw <;> cases ha : anyoneCanPay raw <;>
      simp [check, ContextValid, selectedIndex, hs, ha, Bind.bind, Except.bind,
        MonadExcept.throw, throwThe, MonadExceptOf.throw, pure, Pure.pure, Except.pure,
        Legacy.View.inputs, Legacy.View.outputs] <;>
      (try split) <;> (try split) <;> (try split) <;>
      try simp_all <;> try omega

private theorem uint32Source_iff (value : UInt32) (bytes : ByteArray) :
    UInt32Bytes value bytes ↔ bytes = appendUInt32 ByteArray.empty value := by
  have source := uint32Bytes_appendUInt32 value
  constructor
  · intro h
    exact h.2.trans source.2.symm
  · rintro rfl
    exact source

private theorem orderedJoin_iff (fields : List ByteArray) (bytes : ByteArray) :
    OrderedJoin fields bytes ↔ bytes = fields.foldr (· ++ ·) ByteArray.empty :=
  ⟨orderedJoin_eq_foldr, fun h => h ▸ orderedJoin_foldr fields⟩

theorem preimage_iff {view : Legacy.View} {ctx : Context} {bytes : ByteArray}
    (bounds : Bounds view ctx) :
    preimage view ctx = .ok bytes ↔ Preimage view ctx bytes := by
  by_cases valid : ContextValid view ctx
  · have checked := (check_iff view ctx).mpr valid
    simp only [Preimage, valid, true_and,
      uint32Source_iff, inputVector_iff view ctx bounds.1 bounds.2.1,
      outputVector_iff view ctx valid bounds.2.2.2.1 bounds.2.2.2.2,
      joinSplitVector_iff view bounds.2.2.1, orderedJoin_iff]
    simp [preimage, checked, Functor.map, Except.map,
      ByteArray.fastAppend_eq, ByteArray.append_assoc, eq_comm]
    rw [appendUInt32_prefix, appendUInt32_prefix]
    simp [ByteArray.append_assoc]
  · have unchecked : check view ctx ≠ .ok () := fun h => valid ((check_iff view ctx).mp h)
    cases h : check view ctx with
    | error e => simp [preimage, Preimage, valid, h, Functor.map, Except.map]
    | ok u => cases u; exact False.elim (unchecked h)

theorem preimage_progress {view : Legacy.View} {ctx : Context}
    (valid : ContextValid view ctx) : ∃ bytes, preimage view ctx = .ok bytes := by
  have checked := (check_iff view ctx).mpr valid
  simp [preimage, checked, Functor.map, Except.map]

theorem digest_from_preimage (sha : Zcash.Primitives.Sha256.Interpretation)
    {view : Legacy.View} {ctx : Context} {bytes : ByteArray}
    (h : preimage view ctx = .ok bytes) :
    digest sha view ctx = .ok (sha (sha bytes).val) := by
  simp [digest, h, Functor.map, Except.map]

theorem digest_progress (sha : Zcash.Primitives.Sha256.Interpretation)
    {view : Legacy.View} {ctx : Context} (valid : ContextValid view ctx) :
    ∃ result, digest sha view ctx = .ok result := by
  obtain ⟨bytes, encoded⟩ := preimage_progress valid
  exact ⟨sha (sha bytes).val, digest_from_preimage sha encoded⟩

theorem digest_iff (sha : Zcash.Primitives.Sha256.Interpretation)
    {view : Legacy.View} {ctx : Context} {result : Zcash.Primitives.Sha256.Digest}
    (bounds : Bounds view ctx) :
    digest sha view ctx = .ok result ↔ DigestSpec sha view ctx result := by
  unfold digest DigestSpec
  simp only [← preimage_iff bounds]
  cases h : preimage view ctx with
  | error e => simp [h, Functor.map, Except.map]
  | ok bytes => simp [h, Functor.map, Except.map, eq_comm]

theorem preimage_branch_amount (view : Legacy.View) (branch branch' : UInt32)
    (raw : UInt32) (index : Nat) (script : ByteArray) (amount amount' : Int) :
    preimage view ⟨branch, raw, .transparent index script amount⟩ =
      preimage view ⟨branch', raw, .transparent index script amount'⟩ := by
  rfl

theorem no_input_branch (view : Legacy.View) (branch branch' raw : UInt32) :
    preimage view ⟨branch, raw, .noTransparentInput⟩ =
      preimage view ⟨branch', raw, .noTransparentInput⟩ := by
  rfl

theorem invalid_input (view : Legacy.View) (branch raw : UInt32) (index : Nat)
    (script : ByteArray) (amount : Int) (invalid : index ≥ view.inputs.length) :
    preimage view ⟨branch, raw, .transparent index script amount⟩ = .error .inputIndex := by
  simp [preimage, check, invalid, Bind.bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw]

theorem sentinel_single (view : Legacy.View) (branch raw : UInt32)
    (single : V3.isSingle raw = true) :
    preimage view ⟨branch, raw, .noTransparentInput⟩ = .error .missingSingleOutput := by
  simp [preimage, check, selectedIndex, single, Bind.bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw]

theorem sentinel_acp (view : Legacy.View) (branch raw : UInt32)
    (notSingle : V3.isSingle raw = false) (acp : V3.anyoneCanPay raw = true) :
    preimage view ⟨branch, raw, .noTransparentInput⟩ = .error .sentinelAnyoneCanPay := by
  simp [preimage, check, selectedIndex, notSingle, acp, Bind.bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw]

theorem missing_single (view : Legacy.View) (branch raw : UInt32) (index : Nat)
    (script : ByteArray) (amount : Int)
    (valid : index < view.inputs.length) (missing : index ≥ view.outputs.length)
    (single : V3.isSingle raw = true) :
    preimage view ⟨branch, raw, .transparent index script amount⟩ =
      .error .missingSingleOutput := by
  simp [preimage, check, selectedIndex, Nat.not_le_of_lt valid, missing, single,
    Bind.bind, Except.bind, MonadExcept.throw, throwThe, MonadExceptOf.throw]

theorem none_outputs (view : Legacy.View) (ctx : Context)
    (noneMode : V3.isNone ctx.rawHashType = true) :
    outputBytes view ctx = Zcash.Encoding.Fields.appendCompactSize64 ByteArray.empty 0 := by
  simp [outputBytes, noneMode]

theorem selected_script_only (ctx : Context) (out : ByteArray)
    (i : Nat) (input : Transparent.Wire.InputView)
    (other : selectedIndex ctx ≠ some i) :
    appendInput ctx out (i, input) =
      Zcash.Encoding.Words.appendUInt32
        (Zcash.Encoding.Fields.appendVarBytes
          (Zcash.Encoding.Words.appendUInt32
            (input.previousOutput.hash.appendWireBytes out) input.previousOutput.index)
          ByteArray.empty)
        (if V3.isNone ctx.rawHashType || V3.isSingle ctx.rawHashType
          then 0 else input.sequence) := by
  simp [appendInput, other]

theorem selected_input_sequence (ctx : Context) (out : ByteArray)
    (i : Nat) (input : Transparent.Wire.InputView)
    (selected : selectedIndex ctx = some i) :
    appendInput ctx out (i, input) =
      Zcash.Encoding.Words.appendUInt32
        (Zcash.Encoding.Fields.appendVarBytes
          (Zcash.Encoding.Words.appendUInt32
            (input.previousOutput.hash.appendWireBytes out) input.previousOutput.index)
          (selectedScript ctx))
        input.sequence := by
  simp [appendInput, selected]

end Zcash.Transaction.SignatureDigest.Sprout
