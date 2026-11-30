import Lean.Elab.Tactic.Omega
import Zcash.Encoding.Fields.CompositionProofs
import Zcash.Encoding.Words.Proofs
import Zcash.Pools.Sprout.Wire.Proofs
import Zcash.Transaction.EffectiveV2.Exec
import Zcash.Transaction.Transparent.Wire.Proofs
import Zcash.Transaction.VersionWord.Proofs

namespace Zcash.Transaction.EffectiveV2

open Zcash.Encoding.Fields
open Zcash.Encoding

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure

/-- The executable selector is exactly the independent unflagged lower-31-bit
range predicate. -/
theorem selectsEffectiveV2_iff (word : VersionWord.Word) :
    selectsEffectiveV2 word = true ↔ SelectsEffectiveV2 word := by
  unfold selectsEffectiveV2 SelectsEffectiveV2
  simp

/-- The wire selector agrees with historical effective version 2 on unflagged
words. Flagged words may have that effective version without this layout. -/
theorem selectsEffectiveV2_sourceEffective (word : VersionWord.Word) :
    SelectsEffectiveV2 word ↔
      word.overwintered = false ∧ VersionWord.SourceEffective word 2 := by
  rw [SelectsEffectiveV2, VersionWord.sourceEffective_iff]
  apply and_congr_right
  intro unflagged
  have layout : VersionWord.effectiveVersion word = min 2 (word.raw : Int) := by
    simp [VersionWord.effectiveVersion, unflagged]
  rw [layout, Int.min_def]
  split <;> omega

/-- The independent grammar exposes its body-selection premise directly for
legacy dispatch without reinterpreting the retained original word. -/
theorem ViewWireSpec.selected {cursor next : Cursor} {view : View}
    (specified : ViewWireSpec cursor view next) : SelectsEffectiveV2 view.version := by
  rcases specified with
    ⟨cursorEq, startEq, stopEq, afterVersion, afterInputs, afterOutputs, afterLockTime,
      afterJoinSplits, versionSpec, selectedSpec, inputSpec, outputSpec, lockTimeSpec,
      joinSplitsSpec, authorizationSpec⟩
  exact selectedSpec

/-- The authorization reader is equivalent to the independently ordered two
fixed-width source ranges. -/
theorem readAuthorization_iff (cursor : Cursor) (authorization : AuthorizationView)
    (next : Cursor) :
    readAuthorization cursor = .ok (authorization, next) ↔
      AuthorizationWireSpec cursor authorization next := by
  constructor
  · intro decoded
    cases publicKeyDecoded : readBytes 32 cursor with
    | error error => simp [readAuthorization, publicKeyDecoded] at decoded
    | ok publicKeyResult =>
      rcases publicKeyResult with ⟨publicKey, afterPublicKey⟩
      cases signatureDecoded : readBytes 64 afterPublicKey with
      | error error =>
        simp [readAuthorization, publicKeyDecoded, signatureDecoded] at decoded
      | ok signatureResult =>
        rcases signatureResult with ⟨signature, afterSignature⟩
        have result :
            (({ publicKey, signature } : AuthorizationView), afterSignature) =
              (authorization, next) := by
          simpa [readAuthorization, publicKeyDecoded, signatureDecoded] using decoded
        obtain ⟨authorizationEq, nextEq⟩ := Prod.mk.inj result
        subst authorization
        subst next
        exact ⟨afterPublicKey,
          (readBytes_iff 32 cursor publicKey afterPublicKey).mp publicKeyDecoded,
          (readBytes_iff 64 afterPublicKey signature afterSignature).mp signatureDecoded⟩
  · rintro ⟨afterPublicKey, publicKeySpec, signatureSpec⟩
    have publicKeyDecoded : readBytes 32 cursor = .ok (authorization.publicKey, afterPublicKey) :=
      (readBytes_iff 32 cursor authorization.publicKey afterPublicKey).mpr publicKeySpec
    have signatureDecoded : readBytes 64 afterPublicKey = .ok (authorization.signature, next) :=
      (readBytes_iff 64 afterPublicKey authorization.signature next).mpr signatureSpec
    cases authorization
    simp [readAuthorization, publicKeyDecoded, signatureDecoded]

/-- A conditional authorization source grammar has the same 96-byte lower
bound in its nonempty branch, and consumes no bytes in its empty branch. -/
theorem authorizationOption_advances {cursor next : Cursor}
    {joinSplits : List Pools.Sprout.Wire.View} {authorization : Option AuthorizationView}
    (valid : cursor.Valid)
    (specified : AuthorizationOptionWireSpec cursor joinSplits authorization next) :
    cursor.AdvancesAtLeast next (if joinSplits.isEmpty then 0 else 96) := by
  cases joinSplits with
  | nil =>
    cases authorization <;> simp [AuthorizationOptionWireSpec] at specified ⊢
    subst next
    exact ⟨valid, rfl, rfl, by omega, valid.1⟩
  | cons head tail =>
    cases authorization with
    | none => simp [AuthorizationOptionWireSpec] at specified
    | some authorization =>
      rcases specified with ⟨afterPublicKey, publicKeySpec, signatureSpec⟩
      have consumed := Cursor.Consumes.compose publicKeySpec.1 signatureSpec.1
      refine ⟨consumed.1, consumed.bytes_eq, consumed.limit_eq, ?_, consumed.2.2⟩
      change cursor.position + 96 ≤ next.position
      rw [consumed.position_eq]
      omega


/-- The independent conditional-tail grammar makes authorization presence
equivalent to a nonempty JoinSplit vector. -/
theorem AuthorizationOptionWireSpec.present_iff_nonempty {cursor next : Cursor}
    {joinSplits : List Pools.Sprout.Wire.View} {authorization : Option AuthorizationView}
    (specified : AuthorizationOptionWireSpec cursor joinSplits authorization next) :
    authorization.isSome ↔ joinSplits ≠ [] := by
  cases joinSplits <;> cases authorization <;>
    simp [AuthorizationOptionWireSpec] at specified ⊢

/-- The complete grammar binds the lossless original version word to the
leading four source bytes and exposes the effective-V2 selector separately. -/
theorem ViewWireSpec.version_binding {cursor next : Cursor} {view : View}
    (specified : ViewWireSpec cursor view next) :
    ∃ afterVersion, VersionWord.WireSpec cursor view.version afterVersion ∧
      SelectsEffectiveV2 view.version := by
  rcases specified with
    ⟨cursorEq, startEq, stopEq, afterVersion, afterInputs, afterOutputs, afterLockTime,
      afterJoinSplits, versionSpec, selectedSpec, inputSpec, outputSpec, lockTimeSpec,
      joinSplitsSpec, authorizationSpec⟩
  exact ⟨afterVersion, versionSpec, selectedSpec⟩

/-- A complete transaction source view has an authorization exactly when its
canonical JoinSplit count denotes a nonempty ordered sequence. -/
theorem ViewWireSpec.authorization_iff_nonempty {cursor next : Cursor} {view : View}
    (specified : ViewWireSpec cursor view next) :
    view.authorization.isSome ↔ view.joinSplits ≠ [] := by
  rcases specified with
    ⟨cursorEq, startEq, stopEq, afterVersion, afterInputs, afterOutputs, afterLockTime,
      afterJoinSplits, versionSpec, selectedSpec, inputSpec, outputSpec, lockTimeSpec,
      joinSplitsSpec, authorizationSpec⟩
  exact authorizationSpec.present_iff_nonempty
/-- Successful selected-body decoding refines the independently stated grammar,
including all three operational count budgets. -/
theorem decodeSelected_sound (budget : Budget) (cursor : Cursor) (version : VersionWord.Word)
    (afterVersion : Cursor) (view : View) (next : Cursor)
    (versionSpec : VersionWord.WireSpec cursor version afterVersion)
    (decoded : decodeSelected budget cursor version afterVersion = .ok (view, next)) :
    ViewWireSpec cursor view next ∧ view.inputs.length ≤ budget.inputs ∧
      view.outputs.length ≤ budget.outputs ∧ view.joinSplits.length ≤ budget.joinSplits := by
  cases selected : selectsEffectiveV2 version with
  | false =>
    simp [decodeSelected, selected, throw, throwThe, MonadExceptOf.throw] at decoded
  | true =>
    cases inputsDecoded :
        readCounted 41 budget.inputs Transparent.Wire.readInput afterVersion with
    | error error =>
      cases error <;>
        simp [decodeSelected, selected, inputsDecoded, liftFieldError] at decoded
    | ok inputResult =>
      rcases inputResult with ⟨inputs, afterInputs⟩
      cases outputsDecoded :
          readCounted 9 budget.outputs Transparent.Wire.readOutput afterInputs with
      | error error =>
        cases error <;>
          simp [decodeSelected, selected, inputsDecoded, outputsDecoded, liftFieldError] at decoded
      | ok outputResult =>
        rcases outputResult with ⟨outputs, afterOutputs⟩
        cases lockTimeDecoded : Words.readUInt32 afterOutputs with
        | error error =>
          cases error <;>
            simp [decodeSelected, selected, inputsDecoded, outputsDecoded, lockTimeDecoded,
              liftFieldError] at decoded
        | ok lockTimeResult =>
          rcases lockTimeResult with ⟨lockTime, afterLockTime⟩
          cases joinsDecoded :
              readCounted 1802 budget.joinSplits Pools.Sprout.Wire.read afterLockTime with
          | error error =>
            cases error <;>
              simp [decodeSelected, selected, inputsDecoded, outputsDecoded, lockTimeDecoded,
                joinsDecoded, liftFieldError] at decoded
          | ok joinResult =>
            rcases joinResult with ⟨joinSplits, afterJoinSplits⟩
            cases empty : joinSplits.isEmpty with
            | true =>
              have joinSplitsEmpty : joinSplits = [] := by
                cases joinSplits <;> simp_all
              subst joinSplits
              let parsed : View :=
                { cursor, span := { start := cursor.position, stop := afterJoinSplits.position },
                  version, inputs, outputs, lockTime, joinSplits := [], authorization := none }
              have result : (parsed, afterJoinSplits) = (view, next) := by
                simpa [parsed, decodeSelected, selected, inputsDecoded, outputsDecoded,
                  lockTimeDecoded, joinsDecoded, empty, liftFieldError] using decoded
              obtain ⟨viewEq, nextEq⟩ := Prod.mk.inj result
              subst view
              subst next
              have inputSound :=
                readCounted_sound 41 budget.inputs Transparent.Wire.readInput
                  Transparent.Wire.InputWireSpec
                  (fun before value after => Transparent.Wire.readInput_iff before value after)
                  afterVersion inputs afterInputs inputsDecoded
              have outputSound :=
                readCounted_sound 9 budget.outputs Transparent.Wire.readOutput
                  Transparent.Wire.OutputWireSpec
                  (fun before value after => Transparent.Wire.readOutput_iff before value after)
                  afterInputs outputs afterOutputs outputsDecoded
              have joinsSound :=
                readCounted_sound 1802 budget.joinSplits Pools.Sprout.Wire.read
                  Pools.Sprout.Wire.ViewWireSpec
                  (fun before value after => Zcash.Pools.Sprout.Wire.read_iff before value after)
                  afterLockTime [] afterJoinSplits joinsDecoded
              refine ⟨?_, inputSound.2, outputSound.2, joinsSound.2⟩
              refine ⟨rfl, rfl, rfl, afterVersion, afterInputs, afterOutputs, afterLockTime,
                afterJoinSplits, versionSpec, (selectsEffectiveV2_iff version).mp selected,
                inputSound.1, outputSound.1,
                (Words.readUInt32_iff afterOutputs lockTime afterLockTime).mp lockTimeDecoded,
                joinsSound.1, rfl⟩
            | false =>
              cases authorizationDecoded : readAuthorization afterJoinSplits with
              | error error =>
                cases error <;>
                  simp [decodeSelected, selected, inputsDecoded, outputsDecoded, lockTimeDecoded,
                    joinsDecoded, empty, authorizationDecoded, liftFieldError] at decoded
              | ok authorizationResult =>
                rcases authorizationResult with ⟨authorization, afterAuthorization⟩
                let parsed : View :=
                  { cursor, span := { start := cursor.position, stop := afterAuthorization.position },
                    version, inputs, outputs, lockTime, joinSplits, authorization := some authorization }
                have result : (parsed, afterAuthorization) = (view, next) := by
                  simpa [parsed, decodeSelected, selected, inputsDecoded, outputsDecoded,
                    lockTimeDecoded, joinsDecoded, empty, authorizationDecoded, liftFieldError] using decoded
                obtain ⟨viewEq, nextEq⟩ := Prod.mk.inj result
                subst view
                subst next
                have joinSplitsNonempty : joinSplits ≠ [] := by
                  intro joinSplitsEmpty
                  simp [joinSplitsEmpty] at empty
                have inputSound :=
                  readCounted_sound 41 budget.inputs Transparent.Wire.readInput
                    Transparent.Wire.InputWireSpec
                    (fun before value after => Transparent.Wire.readInput_iff before value after)
                    afterVersion inputs afterInputs inputsDecoded
                have outputSound :=
                  readCounted_sound 9 budget.outputs Transparent.Wire.readOutput
                    Transparent.Wire.OutputWireSpec
                    (fun before value after => Transparent.Wire.readOutput_iff before value after)
                    afterInputs outputs afterOutputs outputsDecoded
                have joinsSound :=
                  readCounted_sound 1802 budget.joinSplits Pools.Sprout.Wire.read
                    Pools.Sprout.Wire.ViewWireSpec
                    (fun before value after => Zcash.Pools.Sprout.Wire.read_iff before value after)
                    afterLockTime joinSplits afterJoinSplits joinsDecoded
                refine ⟨?_, inputSound.2, outputSound.2, joinsSound.2⟩
                refine ⟨rfl, rfl, rfl, afterVersion, afterInputs, afterOutputs, afterLockTime,
                  afterJoinSplits, versionSpec, (selectsEffectiveV2_iff version).mp selected,
                  inputSound.1, outputSound.1,
                  (Words.readUInt32_iff afterOutputs lockTime afterLockTime).mp lockTimeDecoded,
                  joinsSound.1, ?_⟩
                cases joinSplits with
                | nil => contradiction
                | cons head tail =>
                  exact (readAuthorization_iff afterJoinSplits authorization afterAuthorization).mp
                    authorizationDecoded

/-- An independently specified selected body is executable under any adequate
explicit budget. -/
theorem decodeSelected_complete (budget : Budget) (cursor : Cursor) (version : VersionWord.Word)
    (afterVersion : Cursor) (view : View) (next : Cursor)
    (versionSpec : VersionWord.WireSpec cursor version afterVersion)
    (specified : ViewWireSpec cursor view next)
    (inputsBudget : view.inputs.length ≤ budget.inputs)
    (outputsBudget : view.outputs.length ≤ budget.outputs)
    (joinSplitsBudget : view.joinSplits.length ≤ budget.joinSplits) :
    decodeSelected budget cursor version afterVersion = .ok (view, next) := by
  rcases view with ⟨viewCursor, span, viewVersion, inputs, outputs, lockTime, joinSplits, authorization⟩
  rcases span with ⟨start, stop⟩
  rcases specified with
    ⟨cursorEq, startEq, stopEq, specifiedAfterVersion, afterInputs, afterOutputs, afterLockTime,
      afterJoinSplits, sourceVersion, selectedSpec, inputSpec, outputSpec, lockTimeSpec,
      joinSplitsSpec, authorizationSpec⟩
  change viewCursor = cursor at cursorEq
  change start = cursor.position at startEq
  change stop = next.position at stopEq
  subst viewCursor
  subst start
  subst stop
  have versionEq : viewVersion = version := by
    have firstRead := (VersionWord.read_iff cursor viewVersion specifiedAfterVersion).mpr sourceVersion
    have secondRead := (VersionWord.read_iff cursor version afterVersion).mpr versionSpec
    exact (Prod.mk.inj (Except.ok.inj (firstRead.symm.trans secondRead))).1
  have afterVersionEq : specifiedAfterVersion = afterVersion := by
    have firstRead := (VersionWord.read_iff cursor viewVersion specifiedAfterVersion).mpr sourceVersion
    have secondRead := (VersionWord.read_iff cursor version afterVersion).mpr versionSpec
    exact (Prod.mk.inj (Except.ok.inj (firstRead.symm.trans secondRead))).2
  subst viewVersion
  subst specifiedAfterVersion
  have selected : selectsEffectiveV2 version = true :=
    (selectsEffectiveV2_iff version).mpr selectedSpec
  have inputsDecoded :
      readCounted 41 budget.inputs Transparent.Wire.readInput afterVersion = .ok (inputs, afterInputs) :=
    (readCounted_iff 41 budget.inputs Transparent.Wire.readInput Transparent.Wire.InputWireSpec
      (fun before value after => Transparent.Wire.readInput_iff before value after) (by omega)
      Transparent.Wire.inputWireMinimum afterVersion inputs afterInputs inputsBudget).mpr inputSpec
  have outputsDecoded :
      readCounted 9 budget.outputs Transparent.Wire.readOutput afterInputs = .ok (outputs, afterOutputs) :=
    (readCounted_iff 9 budget.outputs Transparent.Wire.readOutput Transparent.Wire.OutputWireSpec
      (fun before value after => Transparent.Wire.readOutput_iff before value after) (by omega)
      Transparent.Wire.outputWireMinimum afterInputs outputs afterOutputs outputsBudget).mpr outputSpec
  have lockTimeDecoded : Words.readUInt32 afterOutputs = .ok (lockTime, afterLockTime) :=
    (Words.readUInt32_iff afterOutputs lockTime afterLockTime).mpr lockTimeSpec
  have joinSplitsDecoded :
      readCounted 1802 budget.joinSplits Pools.Sprout.Wire.read afterLockTime =
        .ok (joinSplits, afterJoinSplits) :=
    (readCounted_iff 1802 budget.joinSplits Pools.Sprout.Wire.read Pools.Sprout.Wire.ViewWireSpec
      (fun before value after => Zcash.Pools.Sprout.Wire.read_iff before value after) (by omega)
      Zcash.Pools.Sprout.Wire.elementMinimum afterLockTime joinSplits afterJoinSplits joinSplitsBudget).mpr
      joinSplitsSpec
  cases joinSplits with
  | nil =>
    cases authorization with
    | none =>
      simp [AuthorizationOptionWireSpec] at authorizationSpec
      subst next
      simp [decodeSelected, selected, inputsDecoded, outputsDecoded, lockTimeDecoded,
        joinSplitsDecoded, liftFieldError]
    | some authorization => simp [AuthorizationOptionWireSpec] at authorizationSpec
  | cons joinSplit joinSplits =>
    cases authorization with
    | none => simp [AuthorizationOptionWireSpec] at authorizationSpec
    | some authorization =>
      have authorizationDecoded : readAuthorization afterJoinSplits = .ok (authorization, next) :=
        (readAuthorization_iff afterJoinSplits authorization next).mpr authorizationSpec
      simp [decodeSelected, selected, inputsDecoded, outputsDecoded, lockTimeDecoded,
        joinSplitsDecoded, authorizationDecoded, liftFieldError]
/-- Parsing the version once and passing its selected result to `decodeSelected`
is definitionally the same body parse as the public prefix decoder. -/
theorem decodeSelected_eq_decodePrefixWithBudget (budget : Budget) (cursor afterVersion : Cursor)
    (word : VersionWord.Word)
    (readWord : VersionWord.read cursor = .ok (word, afterVersion))
    (_selected : selectsEffectiveV2 word = true) :
    decodeSelected budget cursor word afterVersion = decodePrefixWithBudget budget cursor := by
  simp [decodePrefixWithBudget, readWord, liftFieldError]

/-- Successful prefix decoding refines the independent complete source grammar. -/
theorem decodePrefixWithBudget_sound (budget : Budget) (cursor : Cursor) (view : View)
    (next : Cursor) (decoded : decodePrefixWithBudget budget cursor = .ok (view, next)) :
    ViewWireSpec cursor view next ∧ view.inputs.length ≤ budget.inputs ∧
      view.outputs.length ≤ budget.outputs ∧ view.joinSplits.length ≤ budget.joinSplits := by
  cases versionDecoded : VersionWord.read cursor with
  | error error =>
    cases error <;> simp [decodePrefixWithBudget, versionDecoded, liftFieldError] at decoded
  | ok result =>
    rcases result with ⟨version, afterVersion⟩
    have versionSpec := (VersionWord.read_iff cursor version afterVersion).mp versionDecoded
    have selected := decodeSelected_sound budget cursor version afterVersion view next versionSpec
      (by simpa [decodePrefixWithBudget, versionDecoded, liftFieldError] using decoded)
    exact selected

/-- A counted sequence always advances by its mandatory canonical count byte,
including when its element list is empty. -/
private theorem counted_advances_at_least_one {α : Type}
    {elementSpec : Cursor → α → Cursor → Prop} {minimum : Nat}
    {cursor next : Cursor} {values : List α} (minimumBound : ElementMinimum minimum elementSpec)
    (specified : CountedSpec elementSpec cursor values next) :
    cursor.AdvancesAtLeast next 1 := by
  obtain ⟨valid, bytes, limit, _, endpoint⟩ := specified.advances minimumBound
  exact ⟨valid, bytes, limit, specified.count_advances minimumBound, endpoint⟩

/-- A complete effective-V2 source grammar advances by at least its fixed
eleven-byte empty-transaction representation. -/
theorem ViewWireSpec.advances {cursor next : Cursor} {view : View}
    (specified : ViewWireSpec cursor view next) :
    cursor.AdvancesAtLeast next 11 := by
  rcases specified with
    ⟨cursorEq, startEq, stopEq, afterVersion, afterInputs, afterOutputs, afterLockTime,
      afterJoinSplits, versionSpec, selectedSpec, inputSpec, outputSpec, lockTimeSpec,
      joinSplitsSpec, authorizationSpec⟩
  have versionAdvance := versionSpec.1.1.advances
  have inputAdvance :=
    counted_advances_at_least_one Transparent.Wire.inputWireMinimum inputSpec
  have outputAdvance :=
    counted_advances_at_least_one Transparent.Wire.outputWireMinimum outputSpec
  rcases lockTimeSpec with ⟨lockTimeRaw, lockTimeLE, lockTimeEq⟩
  have lockTimeAdvance := lockTimeLE.1.advances
  have joinSplitsAdvance :=
    counted_advances_at_least_one Zcash.Pools.Sprout.Wire.elementMinimum joinSplitsSpec
  have authorizationAdvance :=
    authorizationOption_advances (joinSplitsAdvance.nextValid joinSplitsAdvance.1) authorizationSpec
  have versionPosition := versionAdvance.2.2.2.1
  have inputPosition := inputAdvance.2.2.2.1
  have outputPosition := outputAdvance.2.2.2.1
  have lockTimePosition := lockTimeAdvance.2.2.2.1
  have joinSplitsPosition := joinSplitsAdvance.2.2.2.1
  have authorizationPosition := authorizationAdvance.2.2.2.1
  have finalLimit : afterJoinSplits.limit = cursor.limit :=
    joinSplitsAdvance.2.2.1.trans
      (lockTimeAdvance.2.2.1.trans
        (outputAdvance.2.2.1.trans (inputAdvance.2.2.1.trans versionAdvance.2.2.1)))
  refine ⟨versionAdvance.1,
    authorizationAdvance.2.1.trans
      (joinSplitsAdvance.2.1.trans
        (lockTimeAdvance.2.1.trans
          (outputAdvance.2.1.trans (inputAdvance.2.1.trans versionAdvance.2.1)))),
    authorizationAdvance.2.2.1.trans
      (joinSplitsAdvance.2.2.1.trans
        (lockTimeAdvance.2.2.1.trans
          (outputAdvance.2.2.1.trans (inputAdvance.2.2.1.trans versionAdvance.2.2.1)))),
    ?_, finalLimit ▸ authorizationAdvance.2.2.2.2⟩
  omega

/-- Effective-V2 transactions are positive-width framing elements. -/
theorem elementMinimum : ElementMinimum 11 ViewWireSpec :=
  fun specified => specified.advances

/-- The grammar endpoint is exactly the endpoint computed from the retained
transaction span and source cursor. -/
theorem ViewWireSpec.next_eq {cursor next : Cursor} {view : View}
    (specified : ViewWireSpec cursor view next) : view.next = next := by
  have advances := specified.advances
  rcases specified with ⟨cursorEq, startEq, stopEq, _⟩
  rcases advances with ⟨valid, bytesEq, limitEq, positionBound, endpoint⟩
  rcases view with ⟨viewCursor, span, version, inputs, outputs, lockTime, joinSplits, authorization⟩
  rcases span with ⟨spanStart, spanStop⟩
  change viewCursor = cursor at cursorEq
  change spanStop = next.position at stopEq
  subst viewCursor
  subst spanStop
  cases cursor
  cases next
  simp_all [View.next]

/-- Explicit byte-derived budgets are adequate for every independently
specified transaction in their bounded source cursor. -/
private theorem defaultBudgetAdequate (cursor : Cursor) (view : View) (next : Cursor)
    (specified : ViewWireSpec cursor view next) :
    view.inputs.length ≤ (Budget.forCursor cursor).inputs ∧
      view.outputs.length ≤ (Budget.forCursor cursor).outputs ∧
      view.joinSplits.length ≤ (Budget.forCursor cursor).joinSplits := by
  rcases specified with
    ⟨cursorEq, startEq, stopEq, afterVersion, afterInputs, afterOutputs, afterLockTime,
      afterJoinSplits, versionSpec, selectedSpec, inputSpec, outputSpec, lockTimeSpec,
      joinSplitsSpec, authorizationSpec⟩
  have versionRemaining := versionSpec.1.1.advances.remaining_le
  have inputRemaining :=
    (counted_advances_at_least_one Transparent.Wire.inputWireMinimum inputSpec).remaining_le
  have outputRemaining :=
    (counted_advances_at_least_one Transparent.Wire.outputWireMinimum outputSpec).remaining_le
  rcases lockTimeSpec with ⟨lockTimeRaw, lockTimeLE, lockTimeEq⟩
  have lockTimeRemaining := lockTimeLE.1.advances.remaining_le
  have inputsBytes :=
    countedSpec_minimum_le_remaining Transparent.Wire.inputWireMinimum inputSpec
  have outputsBytes :=
    countedSpec_minimum_le_remaining Transparent.Wire.outputWireMinimum outputSpec
  have joinSplitsBytes :=
    countedSpec_minimum_le_remaining Zcash.Pools.Sprout.Wire.elementMinimum joinSplitsSpec
  refine ⟨?_, ?_, ?_⟩
  · apply (Nat.le_div_iff_mul_le (by omega)).mpr
    exact Nat.le_trans inputsBytes versionRemaining
  · apply (Nat.le_div_iff_mul_le (by omega)).mpr
    exact Nat.le_trans outputsBytes (Nat.le_trans inputRemaining versionRemaining)
  · apply (Nat.le_div_iff_mul_le (by omega)).mpr
    exact Nat.le_trans joinSplitsBytes
      (Nat.le_trans lockTimeRemaining
        (Nat.le_trans outputRemaining (Nat.le_trans inputRemaining versionRemaining)))

/-- An independently specified effective-V2 source view is executable under an
adequate explicit operational budget. -/
theorem decodePrefixWithBudget_complete (budget : Budget) (cursor : Cursor) (view : View)
    (next : Cursor) (specified : ViewWireSpec cursor view next)
    (inputsBudget : view.inputs.length ≤ budget.inputs)
    (outputsBudget : view.outputs.length ≤ budget.outputs)
    (joinSplitsBudget : view.joinSplits.length ≤ budget.joinSplits) :
    decodePrefixWithBudget budget cursor = .ok (view, next) := by
  rcases specified with
    ⟨cursorEq, startEq, stopEq, afterVersion, afterInputs, afterOutputs, afterLockTime,
      afterJoinSplits, versionSpec, selectedSpec, inputSpec, outputSpec, lockTimeSpec,
      joinSplitsSpec, authorizationSpec⟩
  have versionDecoded : VersionWord.read cursor = .ok (view.version, afterVersion) :=
    (VersionWord.read_iff cursor view.version afterVersion).mpr versionSpec
  have selectedDecoded :=
    decodeSelected_complete budget cursor view.version afterVersion view next versionSpec
      ⟨cursorEq, startEq, stopEq, afterVersion, afterInputs, afterOutputs, afterLockTime,
        afterJoinSplits, versionSpec, selectedSpec, inputSpec, outputSpec, lockTimeSpec,
        joinSplitsSpec, authorizationSpec⟩
      inputsBudget outputsBudget joinSplitsBudget
  simp [decodePrefixWithBudget, versionDecoded, liftFieldError, selectedDecoded]

/-- Default prefix parsing is complete for the full independent grammar because
its operational budgets are derived only from positive wire minima. -/
theorem decodePrefix_complete (cursor : Cursor) (view : View) (next : Cursor)
    (specified : ViewWireSpec cursor view next) :
    decodePrefix cursor = .ok (view, next) := by
  rcases defaultBudgetAdequate cursor view next specified with ⟨inputs, outputs, joinSplits⟩
  exact decodePrefixWithBudget_complete (Budget.forCursor cursor) cursor view next specified
    inputs outputs joinSplits

/-- Default prefix decoding is equivalent to the independent complete
effective-V2 source grammar. -/
theorem decodePrefix_view_iff (cursor : Cursor) (view : View) (next : Cursor) :
    decodePrefix cursor = .ok (view, next) ↔ ViewWireSpec cursor view next := by
  constructor
  · intro decoded
    exact (decodePrefixWithBudget_sound (Budget.forCursor cursor) cursor view next decoded).1
  · exact decodePrefix_complete cursor view next

/-- Exact parsing under an explicit budget is equivalent to a whole-cursor
source grammar instance whose vectors meet that budget. -/
theorem decodeExactWithBudget_iff (budget : Budget) (cursor : Cursor) (view : View) :
    decodeExactWithBudget budget cursor = .ok view ↔
      ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
        view.inputs.length ≤ budget.inputs ∧ view.outputs.length ≤ budget.outputs ∧
          view.joinSplits.length ≤ budget.joinSplits := by
  constructor
  · intro decoded
    cases prefixDecoded : decodePrefixWithBudget budget cursor with
    | error error => simp [decodeExactWithBudget, prefixDecoded] at decoded
    | ok result =>
      rcases result with ⟨parsed, next⟩
      by_cases exact : next.position = cursor.limit
      · have viewEq : parsed = view := by
          simpa [decodeExactWithBudget, prefixDecoded, exact] using decoded
        subst view
        have source := decodePrefixWithBudget_sound budget cursor parsed next prefixDecoded
        have advances := source.1.advances
        have nextBytes := advances.2.1
        have nextLimit := advances.2.2.1
        have finalEq : next = { cursor with position := cursor.limit } := by
          cases next
          cases cursor
          simp_all
        rw [← finalEq]
        exact ⟨source.1, source.2.1, source.2.2.1, source.2.2.2⟩
      · simp [decodeExactWithBudget, prefixDecoded, exact] at decoded
  · rintro ⟨specified, inputsBudget, outputsBudget, joinSplitsBudget⟩
    let next : Cursor := { cursor with position := cursor.limit }
    have prefixDecoded :=
      decodePrefixWithBudget_complete budget cursor view next specified inputsBudget outputsBudget
        joinSplitsBudget
    simp [decodeExactWithBudget, next, prefixDecoded]

/-- Exact default parsing is equivalent to the independent grammar over the
entire bounded source view. -/
theorem decodeExact_view_iff (cursor : Cursor) (view : View) :
    decodeExact cursor = .ok view ↔
      ViewWireSpec cursor view { cursor with position := cursor.limit } := by
  constructor
  · intro decoded
    exact (decodeExactWithBudget_iff (Budget.forCursor cursor) cursor view).mp decoded |>.1
  · intro specified
    rcases defaultBudgetAdequate cursor view { cursor with position := cursor.limit } specified with
      ⟨inputs, outputs, joinSplits⟩
    exact (decodeExactWithBudget_iff (Budget.forCursor cursor) cursor view).mpr
      ⟨specified, inputs, outputs, joinSplits⟩

/-- Exact decoding produces the independent materialized value grammar. -/
theorem decodeExact_sound (cursor : Cursor) (view : View)
    (decoded : decodeExact cursor = .ok view) :
    WireSpec cursor view.materialize { cursor with position := cursor.limit } :=
  ⟨view, (decodeExact_view_iff cursor view).mp decoded, rfl⟩

/-- Exact decoding is complete for every materialized whole-view grammar
instance, independently of any native parser. -/
theorem decodeExact_complete (cursor : Cursor) (value : Value)
    (specified : WireSpec cursor value { cursor with position := cursor.limit }) :
    ∃ view, decodeExact cursor = .ok view ∧ view.materialize = value := by
  rcases specified with ⟨view, viewSpec, materialized⟩
  exact ⟨view, (decodeExact_view_iff cursor view).mpr viewSpec, materialized⟩

/-- A successful prefix records its exact source interval and leaves the
following suffix outside that interval. -/
theorem decodePrefix_span (cursor : Cursor) (view : View) (next : Cursor)
    (decoded : decodePrefix cursor = .ok (view, next)) :
    view.span.start = cursor.position ∧ view.span.stop = next.position := by
  rcases (decodePrefix_view_iff cursor view next).mp decoded with ⟨cursorEq, startEq, stopEq, _⟩
  exact ⟨startEq, stopEq⟩

/-- Exact framing rejects a proper suffix rather than silently consuming it. -/
theorem decodeExact_rejects_trailing (cursor : Cursor) (view : View) (next : Cursor)
    (parsedPrefix : decodePrefix cursor = .ok (view, next))
    (trailing : next.position ≠ cursor.limit) :
    decodeExact cursor = .error (.malformed .trailingBytes) := by
  have rawPrefix :
      decodePrefixWithBudget (Budget.forCursor cursor) cursor = .ok (view, next) := by
    simpa [decodePrefix] using parsedPrefix
  simp [decodeExact, decodeExactWithBudget, rawPrefix, trailing,
    throw, throwThe, MonadExceptOf.throw]

/-- The exact source span length is the consumed endpoint difference. -/
theorem ViewWireSpec.span_length {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) :
    view.span.length = next.position - cursor.position := by
  rcases specified with ⟨cursorEq, startEq, stopEq, _⟩
  unfold Span.length
  rw [startEq, stopEq]
end Zcash.Transaction.EffectiveV2
