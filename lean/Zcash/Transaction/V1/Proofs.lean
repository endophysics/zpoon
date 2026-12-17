module

public import Init.Data.ByteArray.Lemmas
public import Lean.Elab.Tactic.Omega
public import Zcash.Transaction.Transparent.Wire.Proofs
public import Zcash.Transaction.V1.Exec
public import Zcash.Transaction.VersionWord.Proofs

@[expose] public section

namespace Zcash.Transaction.V1

open Zcash.Types
open Zcash.Encoding.Fields hiding Output
open Zcash.Encoding.Words Zcash.Transaction.Transparent.Wire
attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure


/-- The executable selector and the independent raw-and-flag predicate agree. -/
theorem selectsV1_iff (word : VersionWord.Word) :
    selectsV1 word = true ↔ SelectsV1 word := by
  constructor
  · intro selected
    rcases (VersionWord.selectsV1_iff_raw_unflagged word).mp selected with ⟨raw, unflagged⟩
    exact ⟨unflagged, raw⟩
  · rintro ⟨unflagged, raw⟩
    exact (VersionWord.selectsV1_iff_raw_unflagged word).mpr ⟨raw, unflagged⟩

/-- Successful prefix decoding establishes the independent view grammar and
the two explicit operational count-budget facts. -/
theorem decodePrefixWithBudget_sound (budget : Budget) (cursor : Cursor) (view : View)
    (next : Cursor)
    (decoded : decodePrefixWithBudget budget cursor = .ok (view, next)) :
    ViewWireSpec cursor view next ∧
      view.inputs.length ≤ budget.inputs ∧ view.outputs.length ≤ budget.outputs := by
  cases versionDecoded : VersionWord.read cursor with
  | error error =>
      cases error <;> simp [decodePrefixWithBudget, versionDecoded, liftFieldError] at decoded
  | ok versionResult =>
      rcases versionResult with ⟨version, afterVersion⟩
      by_cases selected : selectsV1 version = true
      · cases inputsDecoded :
          readCounted 41 budget.inputs readInput afterVersion with
        | error error =>
            cases error <;> simp [decodePrefixWithBudget, decodeSelected, versionDecoded, selected, inputsDecoded,
              liftFieldError] at decoded
        | ok inputsResult =>
            rcases inputsResult with ⟨inputs, afterInputs⟩
            cases outputsDecoded :
                readCounted 9 budget.outputs readOutput afterInputs with
            | error error =>
                cases error <;> simp [decodePrefixWithBudget, decodeSelected, versionDecoded, selected, inputsDecoded,
                  outputsDecoded, liftFieldError] at decoded
            | ok outputsResult =>
                rcases outputsResult with ⟨outputs, afterOutputs⟩
                cases lockTimeDecoded : readUInt32 afterOutputs with
                | error error =>
                    cases error <;> simp [decodePrefixWithBudget, decodeSelected, versionDecoded, selected,
                      inputsDecoded, outputsDecoded, lockTimeDecoded, liftFieldError] at decoded
                | ok lockTimeResult =>
                    rcases lockTimeResult with ⟨lockTime, afterLockTime⟩
                    let parsed : View :=
                      ⟨cursor, ⟨cursor.position, afterLockTime.position⟩,
                        version, inputs, outputs, lockTime⟩
                    have same : (parsed, afterLockTime) = (view, next) := by
                      simpa [parsed, decodePrefixWithBudget, decodeSelected, versionDecoded, selected,
                        inputsDecoded, outputsDecoded, lockTimeDecoded, liftFieldError] using decoded
                    obtain ⟨viewEq, nextEq⟩ := Prod.mk.inj same
                    subst view
                    subst next
                    dsimp [parsed]
                    have inputSound :=
                      readCounted_sound 41 budget.inputs readInput InputWireSpec
                        (fun cursor value next => readInput_iff cursor value next)
                        afterVersion inputs afterInputs inputsDecoded
                    have outputSound :=
                      readCounted_sound 9 budget.outputs readOutput OutputWireSpec
                        (fun cursor value next => readOutput_iff cursor value next)
                        afterInputs outputs afterOutputs outputsDecoded
                    refine ⟨?_, inputSound.2, outputSound.2⟩
                    refine ⟨rfl, rfl, rfl, afterVersion, afterInputs, afterOutputs,
                      (VersionWord.read_iff cursor version afterVersion).mp versionDecoded,
                      (selectsV1_iff version).mp selected,
                      inputSound.1, outputSound.1,
                      (readUInt32_iff afterOutputs lockTime afterLockTime).mp lockTimeDecoded⟩
      · have unsupported : selectsV1 version = false := Bool.eq_false_iff.mpr selected
        simp [decodePrefixWithBudget, versionDecoded, liftFieldError, unsupported,
          throw, throwThe, MonadExceptOf.throw] at decoded

/-- An independent view grammar with adequate explicit budgets is executable. -/
theorem decodePrefixWithBudget_complete (budget : Budget) (cursor : Cursor) (view : View)
    (next : Cursor) (specified : ViewWireSpec cursor view next)
    (inputsBudget : view.inputs.length ≤ budget.inputs)
    (outputsBudget : view.outputs.length ≤ budget.outputs) :
    decodePrefixWithBudget budget cursor = .ok (view, next) := by
  rcases view with ⟨viewCursor, span, version, inputs, outputs, lockTime⟩
  rcases span with ⟨start, stop⟩
  rcases specified with
    ⟨cursorEq, startEq, stopEq, afterVersion, afterInputs, afterOutputs,
      versionSpec, selectedSpec, inputSpec, outputSpec, lockTimeSpec⟩
  change viewCursor = cursor at cursorEq
  change start = cursor.position at startEq
  change stop = next.position at stopEq
  subst viewCursor
  subst start
  subst stop
  have versionDecoded : VersionWord.read cursor = .ok (version, afterVersion) :=
    (VersionWord.read_iff cursor version afterVersion).mpr versionSpec
  have selected : selectsV1 version = true := (selectsV1_iff version).mpr selectedSpec
  have inputsDecoded :
      readCounted 41 budget.inputs readInput afterVersion = .ok (inputs, afterInputs) :=
    (readCounted_iff 41 budget.inputs readInput InputWireSpec
      (fun cursor value next => readInput_iff cursor value next) (by omega) inputWireMinimum
      afterVersion inputs afterInputs inputsBudget).mpr inputSpec
  have outputsDecoded :
      readCounted 9 budget.outputs readOutput afterInputs = .ok (outputs, afterOutputs) :=
    (readCounted_iff 9 budget.outputs readOutput OutputWireSpec
      (fun cursor value next => readOutput_iff cursor value next) (by omega) outputWireMinimum
      afterInputs outputs afterOutputs outputsBudget).mpr outputSpec
  have lockTimeDecoded : readUInt32 afterOutputs = .ok (lockTime, next) :=
    (readUInt32_iff afterOutputs lockTime next).mpr lockTimeSpec
  simp [decodePrefixWithBudget, decodeSelected, versionDecoded, selected, inputsDecoded, outputsDecoded,
    lockTimeDecoded, liftFieldError]

/-- Relate the shared V1 body reader to the complete prefix parser when the
caller already read and selected the original word. -/
theorem decodeSelected_eq_decodePrefixWithBudget (budget : Budget) (cursor afterVersion : Cursor)
    (word : VersionWord.Word) (readWord : VersionWord.read cursor = .ok (word, afterVersion))
    (selected : selectsV1 word = true) :
    decodeSelected budget cursor word afterVersion = decodePrefixWithBudget budget cursor := by
  simp [decodePrefixWithBudget, readWord, selected, liftFieldError]

private theorem defaultBudgetAdequate (cursor : Cursor) (view : View) (next : Cursor)
    (specified : ViewWireSpec cursor view next) :
    view.inputs.length ≤ (Budget.forCursor cursor).inputs ∧
      view.outputs.length ≤ (Budget.forCursor cursor).outputs := by
  rcases specified with
    ⟨cursorEq, startEq, stopEq, afterVersion, afterInputs, afterOutputs,
      versionSpec, selectedSpec, inputSpec, outputSpec, lockTimeSpec⟩
  have versionRemaining : afterVersion.remaining ≤ cursor.remaining :=
    versionSpec.1.1.advances.remaining_le
  have inputsBytes : view.inputs.length * 41 ≤ afterVersion.remaining :=
    countedSpec_minimum_le_remaining inputWireMinimum inputSpec
  have inputsBudget : view.inputs.length ≤ cursor.remaining / 41 := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    exact Nat.le_trans inputsBytes versionRemaining
  have inputsRemaining : afterInputs.remaining ≤ afterVersion.remaining :=
    (inputSpec.advances inputWireMinimum).remaining_le
  have outputsBytes : view.outputs.length * 9 ≤ afterInputs.remaining :=
    countedSpec_minimum_le_remaining outputWireMinimum outputSpec
  have outputsBudget : view.outputs.length ≤ cursor.remaining / 9 := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    exact Nat.le_trans outputsBytes (Nat.le_trans inputsRemaining versionRemaining)
  exact ⟨inputsBudget, outputsBudget⟩

/-- Default prefix parsing is complete for every grammar instance fitting its
bounded source view; its default budgets are derived from wire minima only. -/
theorem decodePrefix_complete (cursor : Cursor) (view : View) (next : Cursor)
    (specified : ViewWireSpec cursor view next) :
    decodePrefix cursor = .ok (view, next) := by
  have adequate := defaultBudgetAdequate cursor view next specified
  exact decodePrefixWithBudget_complete (Budget.forCursor cursor) cursor view next specified
    adequate.1 adequate.2

/-- Default prefix decoding is equivalent to the independent V1 source-view grammar. -/
theorem decodePrefix_view_iff (cursor : Cursor) (view : View) (next : Cursor) :
    decodePrefix cursor = .ok (view, next) ↔ ViewWireSpec cursor view next := by
  constructor
  · intro decoded
    exact (decodePrefixWithBudget_sound (Budget.forCursor cursor) cursor view next decoded).1
  · exact decodePrefix_complete cursor view next

/-- The grammar's final endpoint is precisely the endpoint reconstructed from
the view's initial cursor and whole transaction span. -/
theorem ViewWireSpec.next_eq {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) : view.next = next := by
  rcases specified with
    ⟨cursorEq, startEq, stopEq, afterVersion, afterInputs, afterOutputs,
      versionSpec, selectedSpec, inputSpec, outputSpec, lockTimeSpec⟩
  rcases inputSpec with ⟨inputCount, inputAfterCount, inputCompact, inputLength, inputSteps⟩
  rcases outputSpec with ⟨outputCount, outputAfterCount, outputCompact, outputLength, outputSteps⟩
  rcases inputCompact with ⟨inputWidth, inputCanonical, inputCountConsumes⟩
  rcases outputCompact with ⟨outputWidth, outputCanonical, outputCountConsumes⟩
  rcases steps_preserve_view inputWireMinimum inputSteps with
    ⟨inputBytes, inputLimit, inputPosition⟩
  rcases steps_preserve_view outputWireMinimum outputSteps with
    ⟨outputBytes, outputLimit, outputPosition⟩
  rcases lockTimeSpec with ⟨lockTimeRaw, lockTimeLE, lockTimeEq⟩
  have versionConsumes := versionSpec.1.1
  have lockTimeConsumes := lockTimeLE.1
  have nextBytes : next.bytes = cursor.bytes :=
    lockTimeConsumes.bytes_eq.trans
      (outputBytes.trans (outputCountConsumes.bytes_eq.trans
        (inputBytes.trans (inputCountConsumes.bytes_eq.trans versionConsumes.bytes_eq))))
  have nextLimit : next.limit = cursor.limit :=
    lockTimeConsumes.limit_eq.trans
      (outputLimit.trans (outputCountConsumes.limit_eq.trans
        (inputLimit.trans (inputCountConsumes.limit_eq.trans versionConsumes.limit_eq))))
  rcases view with ⟨viewCursor, span, version, inputs, outputs, lockTime⟩
  rcases span with ⟨start, stop⟩
  change viewCursor = cursor at cursorEq
  change start = cursor.position at startEq
  change stop = next.position at stopEq
  subst viewCursor
  subst start
  subst stop
  cases cursor
  cases next
  simp_all [View.next]

/-- The independent grammar preserves every ordered V1 scalar/vector field:
the exact version word, all outpoint/sequence fields and opaque input spans,
all signed output values and opaque output spans, and the lock time. -/
theorem ViewWireSpec.field_preservation {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) :
    ∃ afterVersion afterInputs afterOutputs,
      VersionWord.WireSpec cursor view.version afterVersion ∧
      SelectsV1 view.version ∧
      CountedSpec InputWireSpec afterVersion view.inputs afterInputs ∧
      CountedSpec OutputWireSpec afterInputs view.outputs afterOutputs ∧
      UInt32WireSpec afterOutputs view.lockTime next := by
  rcases specified with
    ⟨cursorEq, startEq, stopEq, afterVersion, afterInputs, afterOutputs,
      versionSpec, selectedSpec, inputSpec, outputSpec, lockTimeSpec⟩
  exact ⟨afterVersion, afterInputs, afterOutputs, versionSpec, selectedSpec,
    inputSpec, outputSpec, lockTimeSpec⟩

/-- Exact parsing under an explicit budget succeeds exactly for a whole bounded
V1 view grammar whose vector lengths meet that operational budget. -/
theorem decodeExactWithBudget_iff (budget : Budget) (cursor : Cursor) (view : View) :
    decodeExactWithBudget budget cursor = .ok view ↔
      ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
        view.inputs.length ≤ budget.inputs ∧ view.outputs.length ≤ budget.outputs := by
  constructor
  · intro decoded
    cases prefixDecoded : decodePrefixWithBudget budget cursor with
    | error error =>
        simp [decodeExactWithBudget, prefixDecoded] at decoded
    | ok prefixResult =>
        rcases prefixResult with ⟨parsed, next⟩
        by_cases exact : next.position = cursor.limit
        · have viewEq : parsed = view := by
            simpa [decodeExactWithBudget, prefixDecoded, exact] using decoded
          subst view
          have sound := decodePrefixWithBudget_sound budget cursor parsed next prefixDecoded
          have parsedCursor : parsed.cursor = cursor := sound.1.1
          have endpoint : parsed.next = next := sound.1.next_eq
          have finalEq : next = { cursor with position := cursor.limit } := by
            have spanStop : parsed.span.stop = cursor.limit := by
              change parsed.next.position = cursor.limit
              rw [endpoint, exact]
            rw [← endpoint]
            change { parsed.cursor with position := parsed.span.stop } =
              { cursor with position := cursor.limit }
            rw [parsedCursor, spanStop]
          have finalSpec : ViewWireSpec cursor parsed { cursor with position := cursor.limit } := by
            rw [← finalEq]
            exact sound.1
          exact ⟨finalSpec, sound.2.1, sound.2.2⟩
        · simp [decodeExactWithBudget, prefixDecoded, exact] at decoded
  · rintro ⟨specified, inputsBudget, outputsBudget⟩
    let next : Cursor := { cursor with position := cursor.limit }
    have prefixDecoded :=
      decodePrefixWithBudget_complete budget cursor view next specified inputsBudget outputsBudget
    simp [decodeExactWithBudget, next, prefixDecoded]

/-- Exact default parsing is equivalent to the independent whole-view grammar. -/
theorem decodeExact_view_iff (cursor : Cursor) (view : View) :
    decodeExact cursor = .ok view ↔
      ViewWireSpec cursor view { cursor with position := cursor.limit } := by
  constructor
  · intro decoded
    exact (decodeExactWithBudget_iff (Budget.forCursor cursor) cursor view).mp decoded |>.1
  · intro specified
    have adequate := defaultBudgetAdequate cursor view
      { cursor with position := cursor.limit } specified
    exact (decodeExactWithBudget_iff (Budget.forCursor cursor) cursor view).mpr
      ⟨specified, adequate.1, adequate.2⟩

/-- Exact successful decoding soundly produces the independent materialized
value grammar and consumes the entire supplied bounded view. -/
theorem decodeExact_sound (cursor : Cursor) (view : View)
    (decoded : decodeExact cursor = .ok view) :
    WireSpec cursor view.materialize { cursor with position := cursor.limit } :=
  ⟨view, (decodeExact_view_iff cursor view).mp decoded, rfl⟩

/-- Every materialized exact grammar instance can be decoded back to its source
view without requiring a native parser. -/
theorem decodeExact_complete (cursor : Cursor) (value : Value)
    (specified : WireSpec cursor value { cursor with position := cursor.limit }) :
    ∃ view, decodeExact cursor = .ok view ∧ view.materialize = value := by
  rcases specified with ⟨view, viewSpec, materialized⟩
  exact ⟨view, (decodeExact_view_iff cursor view).mpr viewSpec, materialized⟩

/-- The independent source-view grammar determines one view and endpoint at a
fixed cursor; this follows from executable completeness and determinism. -/
theorem viewWireSpec_unique {cursor : Cursor} {left right : View} {leftNext rightNext : Cursor}
    (leftSpec : ViewWireSpec cursor left leftNext)
    (rightSpec : ViewWireSpec cursor right rightNext) :
    left = right ∧ leftNext = rightNext := by
  have leftDecoded := decodePrefix_complete cursor left leftNext leftSpec
  have rightDecoded := decodePrefix_complete cursor right rightNext rightSpec
  have decoded :
      Except.ok (left, leftNext) = Except.ok (right, rightNext) :=
    leftDecoded.symm.trans rightDecoded
  exact Prod.mk.inj (Except.ok.inj decoded)

/-- The materialized independent grammar determines both the complete value and
the consumed endpoint on a fixed source cursor. -/
theorem wireSpec_unique {cursor : Cursor} {left right : Value} {leftNext rightNext : Cursor}
    (leftSpec : WireSpec cursor left leftNext)
    (rightSpec : WireSpec cursor right rightNext) :
    left = right ∧ leftNext = rightNext := by
  rcases leftSpec with ⟨leftView, leftViewSpec, leftMaterialized⟩
  rcases rightSpec with ⟨rightView, rightViewSpec, rightMaterialized⟩
  rcases viewWireSpec_unique leftViewSpec rightViewSpec with ⟨viewsEqual, endpointsEqual⟩
  subst rightView
  subst rightNext
  exact ⟨leftMaterialized.symm.trans rightMaterialized, rfl⟩

/-- Prefix decoding records the exact consumed source range and leaves its
following suffix outside that range. -/
theorem decodePrefix_span (cursor : Cursor) (view : View) (next : Cursor)
    (decoded : decodePrefix cursor = .ok (view, next)) :
    view.span.start = cursor.position ∧ view.span.stop = next.position := by
  rcases (decodePrefix_view_iff cursor view next).mp decoded with ⟨cursorEq, startEq, stopEq, _⟩
  exact ⟨startEq, stopEq⟩

/-- Prefix decoding preserves the same backing bytes and limit. Its returned
cursor starts at the consumed span's stop, so the following suffix is untouched. -/
theorem decodePrefix_preserves_suffix (cursor : Cursor) (view : View) (next : Cursor)
    (decoded : decodePrefix cursor = .ok (view, next)) :
    next = { cursor with position := view.span.stop } ∧ next.Valid := by
  have source := (decodePrefix_view_iff cursor view next).1 decoded
  rcases source.field_preservation with ⟨_, _, _, _, _, _, _, raw, lockTime, _⟩
  refine ⟨?_, lockTime.1.nextValid⟩
  have same : view.cursor = cursor := source.1
  rw [← source.next_eq]
  simp [View.next, same]

/-- The complete independent grammar fixes the exact number of source bytes
occupied by the transaction span. -/
theorem ViewWireSpec.span_length {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) :
    view.span.length = next.position - cursor.position := by
  rcases specified with ⟨cursorEq, startEq, stopEq, body⟩
  unfold Span.length
  rw [startEq, stopEq]

/-- A successful prefix with a proper following suffix is rejected by exact
framing rather than silently consuming the suffix. -/
theorem decodeExact_rejects_trailing (cursor : Cursor) (view : View) (next : Cursor)
    (parsedPrefix : decodePrefix cursor = .ok (view, next))
    (trailing : next.position ≠ cursor.limit) :
    decodeExact cursor = .error (.malformed .trailingBytes) := by
  have rawPrefix :
      decodePrefixWithBudget (Budget.forCursor cursor) cursor = .ok (view, next) := by
    simpa [decodePrefix] using parsedPrefix
  simp [decodeExact, decodeExactWithBudget, rawPrefix, trailing,
    throw, throwThe, MonadExceptOf.throw]

/-- Each V1 script span is integral and lies entirely in the complete consumed
transaction span; its length is fixed by the canonical CompactSize field in
the corresponding `VarBytesSpec`. -/
theorem ViewWireSpec.scriptSpansWithin {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) : view.ScriptSpansWithin := by
  rcases specified with
    ⟨cursorEq, startEq, stopEq, afterVersion, afterInputs, afterOutputs,
      versionSpec, selectedSpec, inputSpec, outputSpec, lockTimeSpec⟩
  rcases inputSpec with
    ⟨inputCount, inputAfterCount, inputCompact, inputLength, inputSteps⟩
  rcases outputSpec with
    ⟨outputCount, outputAfterCount, outputCompact, outputLength, outputSteps⟩
  rcases inputCompact with ⟨inputWidth, inputCanonical, inputCountConsumes⟩
  rcases outputCompact with ⟨outputWidth, outputCanonical, outputCountConsumes⟩
  rcases lockTimeSpec with ⟨lockTimeRaw, lockTimeLE, lockTimeEq⟩
  have versionConsumes := versionSpec.1.1
  have lockTimeConsumes := lockTimeLE.1
  have versionPosition : cursor.position ≤ afterVersion.position := by
    rw [versionConsumes.position_eq]
    omega
  have inputCountPosition : afterVersion.position ≤ inputAfterCount.position := by
    rw [inputCountConsumes.position_eq]
    omega
  have inputsToEnd : inputAfterCount.position ≤ afterInputs.position := by
    have bounded := steps_minimum_bound inputWireMinimum inputSteps
    omega
  have outputCountPosition : afterInputs.position ≤ outputAfterCount.position := by
    rw [outputCountConsumes.position_eq]
    omega
  have outputsToEnd : outputAfterCount.position ≤ afterOutputs.position := by
    have bounded := steps_minimum_bound outputWireMinimum outputSteps
    omega
  have lockTimePosition : afterOutputs.position ≤ next.position := by
    rw [lockTimeConsumes.position_eq]
    omega
  constructor
  · intro input member
    rcases steps_member_range inputWireMinimum inputSteps input member with
      ⟨inputStart, inputStop, inputElement, inputBytes, inputLimit, inputStartBound,
        inputStopBound⟩
    rcases inputWireSpec_script_bounds inputElement with ⟨valid, localStart, localStop⟩
    constructor
    · rw [startEq]
      exact Nat.le_trans versionPosition
        (Nat.le_trans inputCountPosition (Nat.le_trans inputStartBound localStart))
    · rw [stopEq]
      exact Nat.le_trans localStop
        (Nat.le_trans inputStopBound (Nat.le_trans outputCountPosition
          (Nat.le_trans outputsToEnd lockTimePosition)))
  · intro output member
    rcases steps_member_range outputWireMinimum outputSteps output member with
      ⟨outputStart, outputStop, outputElement, outputBytes, outputLimit, outputStartBound,
        outputStopBound⟩
    rcases outputWireSpec_script_bounds outputElement with ⟨valid, localStart, localStop⟩
    constructor
    · rw [startEq]
      exact Nat.le_trans versionPosition
        (Nat.le_trans inputCountPosition (Nat.le_trans inputsToEnd
          (Nat.le_trans outputCountPosition (Nat.le_trans outputStartBound localStart))))
    · rw [stopEq]
      exact Nat.le_trans localStop (Nat.le_trans outputStopBound lockTimePosition)

/-- Every script span retained by a decoded V1 view is an ordered in-bounds
range of that view's original backing bytes. -/
theorem ViewWireSpec.scriptSpansValid {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) :
    (∀ input, input ∈ view.inputs → input.scriptSig.ValidFor view.bytes) ∧
      ∀ output, output ∈ view.outputs → output.scriptPubKey.ValidFor view.bytes := by
  rcases specified with
    ⟨cursorEq, startEq, stopEq, afterVersion, afterInputs, afterOutputs,
      versionSpec, selectedSpec, inputSpec, outputSpec, lockTimeSpec⟩
  rcases inputSpec with
    ⟨inputCount, inputAfterCount, inputCompact, inputLength, inputSteps⟩
  rcases outputSpec with
    ⟨outputCount, outputAfterCount, outputCompact, outputLength, outputSteps⟩
  rcases inputCompact with ⟨inputWidth, inputCanonical, inputCountConsumes⟩
  rcases outputCompact with ⟨outputWidth, outputCanonical, outputCountConsumes⟩
  have versionConsumes : cursor.Consumes afterVersion 4 := versionSpec.1.1
  rcases steps_preserve_view inputWireMinimum inputSteps with
    ⟨inputBytesToEnd, inputLimitToEnd, inputPositionToEnd⟩
  constructor
  · intro input member
    rcases steps_member_range inputWireMinimum inputSteps input member with
      ⟨inputStart, inputStop, inputElement, inputBytes, inputLimit, inputStartBound,
        inputStopBound⟩
    rcases inputWireSpec_script_bounds inputElement with ⟨valid, localStart, localStop⟩
    rw [inputBytes, inputCountConsumes.bytes_eq, versionConsumes.bytes_eq] at valid
    simpa [View.bytes, cursorEq] using valid
  · intro output member
    rcases steps_member_range outputWireMinimum outputSteps output member with
      ⟨outputStart, outputStop, outputElement, outputBytes, outputLimit, outputStartBound,
        outputStopBound⟩
    rcases outputWireSpec_script_bounds outputElement with ⟨valid, localStart, localStop⟩
    rw [outputBytes, outputCountConsumes.bytes_eq, inputBytesToEnd,
      inputCountConsumes.bytes_eq, versionConsumes.bytes_eq] at valid
    simpa [View.bytes, cursorEq] using valid

/-- Materializing any independently specified view produces a value accepted by
the checked encoder's representation-domain predicate. -/
theorem ViewWireSpec.materialize_wellFormed {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) : view.materialize.WellFormed := by
  rcases specified with
    ⟨cursorEq, startEq, stopEq, afterVersion, afterInputs, afterOutputs,
      versionSpec, selectedSpec, inputSpec, outputSpec, lockTimeSpec⟩
  rcases inputSpec with
    ⟨inputCount, inputAfterCount, inputCompact, inputLength, inputSteps⟩
  rcases outputSpec with
    ⟨outputCount, outputAfterCount, outputCompact, outputLength, outputSteps⟩
  have inputBound : inputCount ≤ maxCompactSize64 :=
    CompactSize64Spec_value_range inputCompact
  have outputBound : outputCount ≤ maxCompactSize64 :=
    CompactSize64Spec_value_range outputCompact
  have inputSpansValid : ∀ input, input ∈ view.inputs → input.scriptSig.ValidFor view.bytes :=
    (ViewWireSpec.scriptSpansValid
      ⟨cursorEq, startEq, stopEq, afterVersion, afterInputs, afterOutputs,
        versionSpec, selectedSpec,
        ⟨inputCount, inputAfterCount, inputCompact, inputLength, inputSteps⟩,
        ⟨outputCount, outputAfterCount, outputCompact, outputLength, outputSteps⟩,
        lockTimeSpec⟩).1
  have outputSpansValid : ∀ output, output ∈ view.outputs →
      output.scriptPubKey.ValidFor view.bytes :=
    (ViewWireSpec.scriptSpansValid
      ⟨cursorEq, startEq, stopEq, afterVersion, afterInputs, afterOutputs,
        versionSpec, selectedSpec,
        ⟨inputCount, inputAfterCount, inputCompact, inputLength, inputSteps⟩,
        ⟨outputCount, outputAfterCount, outputCompact, outputLength, outputSteps⟩,
        lockTimeSpec⟩).2
  refine ⟨selectedSpec, ?_, ?_, ?_, ?_⟩
  · simpa [View.materialize, inputLength] using inputBound
  · simpa [View.materialize, outputLength] using outputBound
  · intro input inputMember
    change input ∈ view.inputs.map (fun source =>
      { previousOutput := source.previousOutput
        scriptSig := source.scriptSig.extract view.bytes
        sequence := source.sequence }) at inputMember
    rcases List.mem_map.mp inputMember with ⟨source, sourceMember, sourceEq⟩
    subst input
    rcases steps_member_range inputWireMinimum inputSteps source sourceMember with
      ⟨sourceStart, sourceStop, sourceSpec, sourceBytes, sourceLimit, sourceStartBound,
        sourceStopBound⟩
    rcases InputWireSpec.script_length sourceSpec with
      ⟨scriptStart, scriptCount, afterCount, scriptCountSpec, scriptLength⟩
    have valid := inputSpansValid source sourceMember
    rw [Span.extract_size valid, scriptLength]
    exact CompactSize64Spec_value_range scriptCountSpec
  · intro output outputMember
    change output ∈ view.outputs.map (fun source =>
      { value := source.value, scriptPubKey := source.scriptPubKey.extract view.bytes }) at outputMember
    rcases List.mem_map.mp outputMember with ⟨source, sourceMember, sourceEq⟩
    subst output
    rcases steps_member_range outputWireMinimum outputSteps source sourceMember with
      ⟨sourceStart, sourceStop, sourceSpec, sourceBytes, sourceLimit, sourceStartBound,
        sourceStopBound⟩
    have scriptLength := OutputWireSpec.script_length sourceSpec
    change RawOutputSpec sourceStart
      { value := source.value, script := source.scriptPubKey, next := sourceStop } at sourceSpec
    rcases sourceSpec with ⟨afterValue, valueSpec, scriptSpec⟩
    constructor
    · exact I64Spec_value_range valueSpec
    · rcases scriptLength with
        ⟨scriptStart, scriptCount, afterCount, scriptCountSpec, scriptLength⟩
      have valid := outputSpansValid source sourceMember
      rw [Span.extract_size valid, scriptLength]
      exact CompactSize64Spec_value_range scriptCountSpec

/-- The checked public encoder succeeds exactly on the stated V1 value domain
and returns the canonical single-accumulator serialization. -/
theorem encode_eq_some_iff (value : Value) (bytes : ByteArray) :
    encode value = some bytes ↔ value.WellFormed ∧ bytes = append ByteArray.empty value := by
  by_cases wellFormed : value.WellFormed <;> simp [encode, wellFormed, eq_comm]

/-- The minimum V1 serialization is the four-byte version word, two canonical
counts (at least one byte each), and the four-byte lock time. -/
theorem elementMinimum : ElementMinimum 10 ViewWireSpec := by
  intro cursor tx next source
  obtain ⟨_, _, _, version, _, inputs, outputs, locktime⟩ := source.2.2.2
  obtain ⟨_, lockWord, _⟩ := locktime
  have ver := version.1.1
  have ins := inputs.advances inputWireMinimum
  have outs := outputs.advances outputWireMinimum
  have lock := lockWord.1
  have inputsWidth := inputs.count_advances inputWireMinimum
  have outputsWidth := outputs.count_advances outputWireMinimum
  have verPos := ver.position_eq
  have lockPos := lock.position_eq
  have limitChain := outs.2.2.1.trans (ins.2.2.1.trans ver.limit_eq)
  exact ⟨ver.1, lock.bytes_eq.trans (outs.2.1.trans (ins.2.1.trans ver.bytes_eq)),
    lock.limit_eq.trans limitChain, by omega, limitChain ▸ lock.2.2⟩

end Zcash.Transaction.V1
