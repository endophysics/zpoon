module

public import Lean.Elab.Tactic.Omega
public import Zcash.Encoding.Fields.CompositionProofs
public import Zcash.Encoding.Words.Proofs
public import Zcash.Pools.Sprout.Wire.Proofs
public import Zcash.Transaction.Envelope.Proofs
public import Zcash.Transaction.JoinSplitAuthorization.Proofs
public import Zcash.Transaction.Transparent.Wire.Proofs
public import Zcash.Transaction.V3.Exec
public import Zcash.Transaction.VersionWord.Proofs

@[expose] public section

namespace Zcash.Transaction.V3

open Zcash.Encoding
open Zcash.Encoding.Fields
open Zcash.Transaction.JoinSplitAuthorization

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure

/-- The executable selector is exactly the independent retained-word/group
predicate. -/
theorem selectsV3_iff (version : VersionWord.Word) (groupId : UInt32) :
    selectsV3 version groupId = true ↔ SelectsV3 version groupId := by
  unfold selectsV3 Envelope.selectsV3 SelectsV3 overwinterV3GroupId
  simp [and_assoc]

/-- V3 selection exposes the existing source-effective interpretation without
normalizing the original flagged word. -/
theorem selectsV3_sourceEffective {version : VersionWord.Word} {groupId : UInt32}
    (selected : SelectsV3 version groupId) : VersionWord.SourceEffective version 3 := by
  rw [VersionWord.sourceEffective_iff]
  rcases selected with ⟨flagged, raw, group⟩
  simp [VersionWord.effectiveVersion, flagged, raw]

/-- V3 selection agrees with the historical Overwinter-V3 format identity on
its retained discriminators; expiry admission is deliberately absent. -/
theorem selectsV3_historical_iff (version : VersionWord.Word) (groupId : UInt32) :
    SelectsV3 version groupId ↔
      Historical.Format.acceptsVersion .overwinteredV3 (Int.ofNat version.raw)
        version.overwintered groupId.toNat 0 = true := by
  simpa [SelectsV3, overwinterV3GroupId, Envelope.SelectsV3] using
    (Envelope.historicalFormat_iff version groupId 0).symm

/-- The independent V3 grammar exposes its selector without changing either
retained envelope discriminator. -/
theorem ViewWireSpec.selected {cursor next : Cursor} {view : View}
    (specified : ViewWireSpec cursor view next) : SelectsV3 view.version view.groupId := by
  rcases specified with ⟨cursorEq, startEq, stopEq, afterVersion, afterGroup, afterInputs,
    afterOutputs, afterLock, afterExpiry, afterJoins, version, group, selected, inputs, outputs,
    lock, expiryStart, expiry, joins, authorization⟩
  exact selected

/-- The leading source word remains bound to the V3 selector. -/
theorem ViewWireSpec.version_binding {cursor next : Cursor} {view : View}
    (specified : ViewWireSpec cursor view next) :
    ∃ afterVersion, VersionWord.WireSpec cursor view.version afterVersion ∧
      SelectsV3 view.version view.groupId := by
  rcases specified with ⟨cursorEq, startEq, stopEq, afterVersion, afterGroup, afterInputs,
    afterOutputs, afterLock, afterExpiry, afterJoins, version, group, selected, inputs, outputs,
    lock, expiryStart, expiry, joins, authorization⟩
  exact ⟨afterVersion, version, selected⟩

/-- The full V3 grammar retains both envelope scalars with their exact leading
source relation. -/
theorem ViewWireSpec.envelope_binding {cursor next : Cursor} {view : View}
    (specified : ViewWireSpec cursor view next) :
    ∃ afterEnvelope,
      Envelope.ViewWireSpec cursor
        ⟨⟨cursor.position, afterEnvelope.position⟩, ⟨view.version, some view.groupId⟩⟩
        afterEnvelope ∧ SelectsV3 view.version view.groupId := by
  rcases specified with ⟨cursorEq, startEq, stopEq, afterVersion, afterGroup, afterInputs,
    afterOutputs, afterLock, afterExpiry, afterJoins, version, group, selected, inputs,
    outputs, lock, expiryStart, expiry, joins, authorization⟩
  refine ⟨afterGroup, ?_, selected⟩
  refine ⟨rfl, rfl, afterVersion, version, ?_⟩
  rcases selected with ⟨flagged, raw, groupEq⟩
  simpa [Envelope.GroupWireSpec, flagged] using group

/-- The full grammar separately exposes the original word, group, and raw
expiry source fields in their wire order. -/
theorem ViewWireSpec.scalar_bindings {cursor next : Cursor} {view : View}
    (specified : ViewWireSpec cursor view next) :
    ∃ afterVersion afterGroup afterLock afterExpiry,
      VersionWord.WireSpec cursor view.version afterVersion ∧
      Zcash.Encoding.Words.UInt32WireSpec afterVersion view.groupId afterGroup ∧
      view.expiryStart = afterLock.position ∧
      Zcash.Encoding.Words.UInt32WireSpec afterLock view.expiryHeight afterExpiry := by
  rcases specified with ⟨cursorEq, startEq, stopEq, afterVersion, afterGroup, afterInputs,
    afterOutputs, afterLock, afterExpiry, afterJoins, version, group, selected, inputs,
    outputs, lock, expiryStart, expiry, joins, authorization⟩
  exact ⟨afterVersion, afterGroup, afterLock, afterExpiry, version, group, expiryStart, expiry⟩

/-- The public group and expiry footprints are the exact fixed-width scalar
intervals selected by the independent V3 grammar. -/
theorem ViewWireSpec.scalar_footprints {cursor next : Cursor} {view : View}
    (specified : ViewWireSpec cursor view next) :
    ∃ afterVersion afterGroup afterLock afterExpiry,
      VersionWord.WireSpec cursor view.version afterVersion ∧
      Zcash.Encoding.Words.UInt32WireSpec afterVersion view.groupId afterGroup ∧
      Zcash.Encoding.Words.UInt32WireSpec afterLock view.expiryHeight afterExpiry ∧
      view.groupSpan = ⟨afterVersion.position, afterGroup.position⟩ ∧
      view.expirySpan = ⟨afterLock.position, afterExpiry.position⟩ := by
  rcases specified with ⟨cursorEq, startEq, stopEq, afterVersion, afterGroup, afterInputs,
    afterOutputs, afterLock, afterExpiry, afterJoins, version, group, selected, inputs, outputs,
    lock, expiryStart, expiry, joins, authorization⟩
  obtain ⟨groupRaw, groupLE, groupValue⟩ := group.raw_eq_toNat
  obtain ⟨expiryRaw, expiryLE, expiryValue⟩ := expiry.raw_eq_toNat
  have versionEnd := version.1.1.position_eq
  have groupEnd := groupLE.1.position_eq
  have expiryEnd := expiryLE.1.position_eq
  refine ⟨afterVersion, afterGroup, afterLock, afterExpiry, version, group, expiry, ?_, ?_⟩
  · simp only [View.groupSpan, cursorEq, versionEnd, groupEnd]
  · simp only [View.expirySpan, expiryStart, expiryEnd]

/-- A V3 source view has an authorization tail exactly when its JoinSplit count
is nonempty. -/
theorem ViewWireSpec.authorization_iff_nonempty {cursor next : Cursor} {view : View}
    (specified : ViewWireSpec cursor view next) :
    view.authorization.isSome ↔ view.joinSplits ≠ [] := by
  rcases specified with ⟨cursorEq, startEq, stopEq, afterVersion, afterGroup, afterInputs,
    afterOutputs, afterLock, afterExpiry, afterJoins, version, group, selected, inputs,
    outputs, lock, expiryStart, expiry, joins, authorization⟩
  exact authorization.present_iff_nonempty

/-- Successful selected-body decoding refines the ordered complete grammar when
supplied the independent complete envelope that performed the handoff. -/
theorem decodeSelected_sound (budget : Budget) (cursor : Cursor) (version : VersionWord.Word)
    (groupId : UInt32) (afterEnvelope : Cursor) (view : View) (next : Cursor)
    (envelope : Envelope.ViewWireSpec cursor
      ⟨⟨cursor.position, afterEnvelope.position⟩, ⟨version, some groupId⟩⟩ afterEnvelope)
    (decoded : decodeSelected budget cursor version groupId afterEnvelope = .ok (view, next)) :
    ViewWireSpec cursor view next ∧ view.inputs.length ≤ budget.inputs ∧
      view.outputs.length ≤ budget.outputs ∧ view.joinSplits.length ≤ budget.joinSplits := by
  cases selected : selectsV3 version groupId with
  | false =>
    simp [decodeSelected, selected, throw, throwThe, MonadExceptOf.throw] at decoded
  | true =>
    have selectedSpec : SelectsV3 version groupId := (selectsV3_iff version groupId).mp selected
    rcases envelope with ⟨envelopeStart, envelopeStop, envelopeAfterVersion, envelopeVersion,
      envelopeGroup⟩
    have groupSpec : Zcash.Encoding.Words.UInt32WireSpec envelopeAfterVersion groupId afterEnvelope := by
      rcases selectedSpec with ⟨flagged, raw, groupEq⟩
      simpa [Envelope.GroupWireSpec, flagged] using envelopeGroup
    cases inputsDecoded :
        readCounted 41 budget.inputs Transparent.Wire.readInput afterEnvelope with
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
          cases expiryDecoded : Words.readUInt32 afterLockTime with
          | error error =>
            cases error <;>
              simp [decodeSelected, selected, inputsDecoded, outputsDecoded, lockTimeDecoded,
                expiryDecoded, liftFieldError] at decoded
          | ok expiryResult =>
            rcases expiryResult with ⟨expiryHeight, afterExpiry⟩
            cases joinsDecoded :
                readCounted 1802 budget.joinSplits Pools.Sprout.Wire.read afterExpiry with
            | error error =>
              cases error <;>
                simp [decodeSelected, selected, inputsDecoded, outputsDecoded, lockTimeDecoded,
                  expiryDecoded, joinsDecoded, liftFieldError] at decoded
            | ok joinResult =>
              rcases joinResult with ⟨joinSplits, afterJoinSplits⟩
              cases authorizationDecoded : readAuthorizationOption joinSplits afterJoinSplits with
              | error error =>
                cases error <;>
                  simp [decodeSelected, selected, inputsDecoded, outputsDecoded, lockTimeDecoded,
                    expiryDecoded, joinsDecoded, authorizationDecoded, liftFieldError] at decoded
              | ok authorizationResult =>
                rcases authorizationResult with ⟨authorization, afterAuthorization⟩
                let parsed : View :=
                  { cursor, span := { start := cursor.position, stop := afterAuthorization.position },
                    version, groupId, inputs, outputs, lockTime, expiryStart := afterLockTime.position,
                    expiryHeight, joinSplits, authorization }
                have result : (parsed, afterAuthorization) = (view, next) := by
                  simpa [parsed, decodeSelected, selected, inputsDecoded, outputsDecoded,
                    lockTimeDecoded, expiryDecoded, joinsDecoded, authorizationDecoded, liftFieldError]
                    using decoded
                obtain ⟨viewEq, nextEq⟩ := Prod.mk.inj result
                subst view
                subst next
                have inputSound :=
                  readCounted_sound 41 budget.inputs Transparent.Wire.readInput
                    Transparent.Wire.InputWireSpec
                    (fun before value after => Transparent.Wire.readInput_iff before value after)
                    afterEnvelope inputs afterInputs inputsDecoded
                have outputSound :=
                  readCounted_sound 9 budget.outputs Transparent.Wire.readOutput
                    Transparent.Wire.OutputWireSpec
                    (fun before value after => Transparent.Wire.readOutput_iff before value after)
                    afterInputs outputs afterOutputs outputsDecoded
                have joinsSound :=
                  readCounted_sound 1802 budget.joinSplits Pools.Sprout.Wire.read
                    Pools.Sprout.Wire.ViewWireSpec
                    (fun before value after => Zcash.Pools.Sprout.Wire.read_iff before value after)
                    afterExpiry joinSplits afterJoinSplits joinsDecoded
                refine ⟨?_, inputSound.2, outputSound.2, joinsSound.2⟩
                refine ⟨rfl, rfl, rfl, envelopeAfterVersion, afterEnvelope, afterInputs, afterOutputs,
                  afterLockTime, afterExpiry, afterJoinSplits, envelopeVersion, groupSpec, selectedSpec,
                  inputSound.1, outputSound.1,
                  (Words.readUInt32_iff afterOutputs lockTime afterLockTime).mp lockTimeDecoded,
                  rfl, (Words.readUInt32_iff afterLockTime expiryHeight afterExpiry).mp expiryDecoded,
                  joinsSound.1,
                  (readAuthorizationOption_iff joinSplits afterJoinSplits authorization afterAuthorization).mp
                    authorizationDecoded⟩

/-- An independently specified V3 body executes under any sufficient explicit
budget when given the matching complete envelope handoff. -/
theorem decodeSelected_complete (budget : Budget) (cursor : Cursor) (version : VersionWord.Word)
    (groupId : UInt32) (afterEnvelope : Cursor) (view : View) (next : Cursor)
    (envelope : Envelope.ViewWireSpec cursor
      ⟨⟨cursor.position, afterEnvelope.position⟩, ⟨version, some groupId⟩⟩ afterEnvelope)
    (specified : ViewWireSpec cursor view next)
    (inputsBudget : view.inputs.length ≤ budget.inputs)
    (outputsBudget : view.outputs.length ≤ budget.outputs)
    (joinSplitsBudget : view.joinSplits.length ≤ budget.joinSplits) :
    decodeSelected budget cursor version groupId afterEnvelope = .ok (view, next) := by
  rcases view with ⟨viewCursor, span, viewVersion, viewGroup, inputs, outputs, lockTime,
    expiryStart, expiryHeight, joinSplits, authorization⟩
  rcases span with ⟨start, stop⟩
  rcases specified with ⟨cursorEq, startEq, stopEq, specifiedAfterVersion, specifiedAfterGroup,
    afterInputs, afterOutputs, afterLockTime, afterExpiry, afterJoinSplits, sourceVersion,
    sourceGroup, selectedSpec, inputSpec, outputSpec, lockTimeSpec, expiryStartSpec, expirySpec,
    joinSplitsSpec, authorizationSpec⟩
  rcases envelope with ⟨envelopeStart, envelopeStop, envelopeAfterVersion, envelopeVersion,
    envelopeGroup⟩
  change viewCursor = cursor at cursorEq
  change start = cursor.position at startEq
  change stop = next.position at stopEq
  subst viewCursor
  subst start
  subst stop
  have versionRead : VersionWord.read cursor = .ok (version, envelopeAfterVersion) :=
    (VersionWord.read_iff cursor version envelopeAfterVersion).mpr envelopeVersion
  have sourceVersionRead : VersionWord.read cursor = .ok (viewVersion, specifiedAfterVersion) :=
    (VersionWord.read_iff cursor viewVersion specifiedAfterVersion).mpr sourceVersion
  have versionEq : viewVersion = version :=
    (Prod.mk.inj (Except.ok.inj (sourceVersionRead.symm.trans versionRead))).1
  have afterVersionEq : specifiedAfterVersion = envelopeAfterVersion :=
    (Prod.mk.inj (Except.ok.inj (sourceVersionRead.symm.trans versionRead))).2
  subst viewVersion
  subst specifiedAfterVersion
  have envelopeGroupSpec : Zcash.Encoding.Words.UInt32WireSpec envelopeAfterVersion groupId afterEnvelope := by
    rcases selectedSpec with ⟨flagged, raw, groupEq⟩
    simpa [Envelope.GroupWireSpec, flagged] using envelopeGroup
  have groupRead : Words.readUInt32 envelopeAfterVersion = .ok (groupId, afterEnvelope) :=
    (Words.readUInt32_iff envelopeAfterVersion groupId afterEnvelope).mpr envelopeGroupSpec
  have sourceGroupRead : Words.readUInt32 envelopeAfterVersion = .ok (viewGroup, specifiedAfterGroup) :=
    (Words.readUInt32_iff envelopeAfterVersion viewGroup specifiedAfterGroup).mpr sourceGroup
  have groupEq : viewGroup = groupId :=
    (Prod.mk.inj (Except.ok.inj (sourceGroupRead.symm.trans groupRead))).1
  have afterGroupEq : specifiedAfterGroup = afterEnvelope :=
    (Prod.mk.inj (Except.ok.inj (sourceGroupRead.symm.trans groupRead))).2
  subst viewGroup
  subst specifiedAfterGroup
  change expiryStart = afterLockTime.position at expiryStartSpec
  subst expiryStart
  have selected : selectsV3 version groupId = true :=
    (selectsV3_iff version groupId).mpr selectedSpec
  have inputsDecoded :
      readCounted 41 budget.inputs Transparent.Wire.readInput afterEnvelope = .ok (inputs, afterInputs) :=
    (readCounted_iff 41 budget.inputs Transparent.Wire.readInput Transparent.Wire.InputWireSpec
      (fun before value after => Transparent.Wire.readInput_iff before value after) (by omega)
      Transparent.Wire.inputWireMinimum afterEnvelope inputs afterInputs inputsBudget).mpr inputSpec
  have outputsDecoded :
      readCounted 9 budget.outputs Transparent.Wire.readOutput afterInputs = .ok (outputs, afterOutputs) :=
    (readCounted_iff 9 budget.outputs Transparent.Wire.readOutput Transparent.Wire.OutputWireSpec
      (fun before value after => Transparent.Wire.readOutput_iff before value after) (by omega)
      Transparent.Wire.outputWireMinimum afterInputs outputs afterOutputs outputsBudget).mpr outputSpec
  have lockTimeDecoded : Words.readUInt32 afterOutputs = .ok (lockTime, afterLockTime) :=
    (Words.readUInt32_iff afterOutputs lockTime afterLockTime).mpr lockTimeSpec
  have expiryDecoded : Words.readUInt32 afterLockTime = .ok (expiryHeight, afterExpiry) :=
    (Words.readUInt32_iff afterLockTime expiryHeight afterExpiry).mpr expirySpec
  have joinSplitsDecoded :
      readCounted 1802 budget.joinSplits Pools.Sprout.Wire.read afterExpiry =
        .ok (joinSplits, afterJoinSplits) :=
    (readCounted_iff 1802 budget.joinSplits Pools.Sprout.Wire.read Pools.Sprout.Wire.ViewWireSpec
      (fun before value after => Zcash.Pools.Sprout.Wire.read_iff before value after) (by omega)
      Zcash.Pools.Sprout.Wire.elementMinimum afterExpiry joinSplits afterJoinSplits joinSplitsBudget).mpr
      joinSplitsSpec
  have authorizationDecoded :
      readAuthorizationOption joinSplits afterJoinSplits = .ok (authorization, next) :=
    (readAuthorizationOption_iff joinSplits afterJoinSplits authorization next).mpr authorizationSpec
  simp [decodeSelected, selected, inputsDecoded, outputsDecoded, lockTimeDecoded, expiryDecoded,
    joinSplitsDecoded, authorizationDecoded, liftFieldError]

/-- Public prefix decoding is the selected-body decoder after independently
reading exactly the envelope. -/
theorem decodeSelected_eq_decodePrefixWithBudget (budget : Budget) (cursor afterEnvelope : Cursor)
    (version : VersionWord.Word) (groupId : UInt32)
    (readEnvelope : Envelope.read cursor = .ok
      (⟨⟨cursor.position, afterEnvelope.position⟩, ⟨version, some groupId⟩⟩, afterEnvelope)) :
    decodeSelected budget cursor version groupId afterEnvelope =
      decodePrefixWithBudget budget cursor := by
  simp [decodePrefixWithBudget, readEnvelope, Except.mapError]

/-- Successful prefix decoding refines the complete independent V3 grammar. -/
theorem decodePrefixWithBudget_sound (budget : Budget) (cursor : Cursor) (view : View)
    (next : Cursor) (decoded : decodePrefixWithBudget budget cursor = .ok (view, next)) :
    ViewWireSpec cursor view next ∧ view.inputs.length ≤ budget.inputs ∧
      view.outputs.length ≤ budget.outputs ∧ view.joinSplits.length ≤ budget.joinSplits := by
  cases envelopeDecoded : Envelope.read cursor with
  | error error =>
    cases error <;> simp [decodePrefixWithBudget, envelopeDecoded, Except.mapError] at decoded
  | ok envelopeResult =>
    rcases envelopeResult with ⟨envelopeView, afterEnvelope⟩
    rcases envelopeView with ⟨envelopeSpan, envelopeValue⟩
    rcases envelopeSpan with ⟨envelopeStart, envelopeStop⟩
    rcases envelopeValue with ⟨version, groupOption⟩
    have envelopeSpec := (Envelope.read_iff cursor
      ⟨⟨envelopeStart, envelopeStop⟩, ⟨version, groupOption⟩⟩ afterEnvelope).mp envelopeDecoded
    rcases envelopeSpec with ⟨startEq, stopEq, afterVersion, versionSpec, groupSpec⟩
    change envelopeStart = cursor.position at startEq
    change envelopeStop = afterEnvelope.position at stopEq
    subst envelopeStart
    subst envelopeStop
    cases groupOption with
    | none => simp [decodePrefixWithBudget, envelopeDecoded, Except.mapError] at decoded
    | some groupId =>
      have selected := decodeSelected_sound budget cursor version groupId afterEnvelope view next
        ⟨rfl, rfl, afterVersion, versionSpec, groupSpec⟩
        (by simpa [decodePrefixWithBudget, envelopeDecoded, Except.mapError] using decoded)
      exact selected

/-- A counted sequence advances over at least its canonical count byte, even
when its element list is empty. -/
private theorem counted_advances_at_least_one {α : Type}
    {elementSpec : Cursor → α → Cursor → Prop} {minimum : Nat}
    {cursor next : Cursor} {values : List α} (minimumBound : ElementMinimum minimum elementSpec)
    (specified : CountedSpec elementSpec cursor values next) :
    cursor.AdvancesAtLeast next 1 := by
  obtain ⟨valid, bytes, limit, _, endpoint⟩ := specified.advances minimumBound
  exact ⟨valid, bytes, limit, specified.count_advances minimumBound, endpoint⟩

/-- A complete V3 grammar advances by the 19-byte empty-transaction minimum. -/
theorem ViewWireSpec.advances {cursor next : Cursor} {view : View}
    (specified : ViewWireSpec cursor view next) : cursor.AdvancesAtLeast next 19 := by
  rcases specified with ⟨cursorEq, startEq, stopEq, afterVersion, afterGroup, afterInputs,
    afterOutputs, afterLock, afterExpiry, afterJoins, version, group, selected, inputs, outputs,
    lock, expiryStart, expiry, joins, authorization⟩
  have versionAdvance := version.1.1.advances
  obtain ⟨groupRaw, groupLE, groupValue⟩ := group.raw_eq_toNat
  have groupAdvance := groupLE.1.advances
  have inputAdvance := counted_advances_at_least_one Transparent.Wire.inputWireMinimum inputs
  have outputAdvance := counted_advances_at_least_one Transparent.Wire.outputWireMinimum outputs
  rcases lock with ⟨lockRaw, lockLE, lockEq⟩
  rcases expiry with ⟨expiryRaw, expiryLE, expiryEq⟩
  have lockAdvance := lockLE.1.advances
  have expiryAdvance := expiryLE.1.advances
  have joinsAdvance := counted_advances_at_least_one Zcash.Pools.Sprout.Wire.elementMinimum joins
  have authorizationAdvance := authorizationOption_advances (joinsAdvance.nextValid joinsAdvance.1) authorization
  have versionPosition := versionAdvance.2.2.2.1
  have groupPosition := groupAdvance.2.2.2.1
  have inputPosition := inputAdvance.2.2.2.1
  have outputPosition := outputAdvance.2.2.2.1
  have lockPosition := lockAdvance.2.2.2.1
  have expiryPosition := expiryAdvance.2.2.2.1
  have joinsPosition := joinsAdvance.2.2.2.1
  have authorizationPosition := authorizationAdvance.2.2.2.1
  have finalLimit : afterJoins.limit = cursor.limit :=
    joinsAdvance.2.2.1.trans (expiryAdvance.2.2.1.trans (lockAdvance.2.2.1.trans
      (outputAdvance.2.2.1.trans (inputAdvance.2.2.1.trans
        (groupAdvance.2.2.1.trans versionAdvance.2.2.1)))))
  refine ⟨versionAdvance.1,
    authorizationAdvance.2.1.trans (joinsAdvance.2.1.trans (expiryAdvance.2.1.trans
      (lockAdvance.2.1.trans (outputAdvance.2.1.trans (inputAdvance.2.1.trans
        (groupAdvance.2.1.trans versionAdvance.2.1)))))),
    authorizationAdvance.2.2.1.trans (joinsAdvance.2.2.1.trans (expiryAdvance.2.2.1.trans
      (lockAdvance.2.2.1.trans (outputAdvance.2.2.1.trans (inputAdvance.2.2.1.trans
        (groupAdvance.2.2.1.trans versionAdvance.2.2.1)))))), ?_,
    finalLimit ▸ authorizationAdvance.2.2.2.2⟩
  omega

/-- V3 transactions are positive-width framing elements. -/
theorem elementMinimum : ElementMinimum 19 ViewWireSpec := fun specified => specified.advances

/-- The grammar endpoint agrees with the endpoint recorded in the retained view. -/
theorem ViewWireSpec.next_eq {cursor next : Cursor} {view : View}
    (specified : ViewWireSpec cursor view next) : view.next = next := by
  have advances := specified.advances
  rcases specified with ⟨cursorEq, startEq, stopEq, _⟩
  rcases advances with ⟨valid, bytesEq, limitEq, positionBound, endpoint⟩
  rcases view with ⟨viewCursor, span, version, groupId, inputs, outputs, lockTime, expiryStart,
    expiryHeight, joinSplits, authorization⟩
  rcases span with ⟨spanStart, spanStop⟩
  change viewCursor = cursor at cursorEq
  change spanStop = next.position at stopEq
  subst viewCursor
  subst spanStop
  cases cursor
  cases next
  simp_all [View.next]

/-- Explicit byte-derived budgets suffice for every independently specified V3
transaction in its bounded source cursor. -/
private theorem defaultBudgetAdequate (cursor : Cursor) (view : View) (next : Cursor)
    (specified : ViewWireSpec cursor view next) :
    view.inputs.length ≤ (Budget.forCursor cursor).inputs ∧
      view.outputs.length ≤ (Budget.forCursor cursor).outputs ∧
      view.joinSplits.length ≤ (Budget.forCursor cursor).joinSplits := by
  rcases specified with ⟨cursorEq, startEq, stopEq, afterVersion, afterGroup, afterInputs,
    afterOutputs, afterLock, afterExpiry, afterJoins, version, group, selected, inputs, outputs,
    lock, expiryStart, expiry, joins, authorization⟩
  have versionRemaining := version.1.1.advances.remaining_le
  obtain ⟨groupRaw, groupLE, groupValue⟩ := group.raw_eq_toNat
  have groupRemaining := groupLE.1.advances.remaining_le
  have inputRemaining := (counted_advances_at_least_one Transparent.Wire.inputWireMinimum inputs).remaining_le
  have outputRemaining := (counted_advances_at_least_one Transparent.Wire.outputWireMinimum outputs).remaining_le
  rcases lock with ⟨lockRaw, lockLE, lockEq⟩
  rcases expiry with ⟨expiryRaw, expiryLE, expiryEq⟩
  have lockRemaining := lockLE.1.advances.remaining_le
  have expiryRemaining := expiryLE.1.advances.remaining_le
  have inputsBytes := countedSpec_minimum_le_remaining Transparent.Wire.inputWireMinimum inputs
  have outputsBytes := countedSpec_minimum_le_remaining Transparent.Wire.outputWireMinimum outputs
  have joinsBytes := countedSpec_minimum_le_remaining Zcash.Pools.Sprout.Wire.elementMinimum joins
  refine ⟨?_, ?_, ?_⟩
  · apply (Nat.le_div_iff_mul_le (by omega)).mpr
    exact Nat.le_trans inputsBytes (Nat.le_trans groupRemaining versionRemaining)
  · apply (Nat.le_div_iff_mul_le (by omega)).mpr
    exact Nat.le_trans outputsBytes (Nat.le_trans inputRemaining
      (Nat.le_trans groupRemaining versionRemaining))
  · apply (Nat.le_div_iff_mul_le (by omega)).mpr
    exact Nat.le_trans joinsBytes (Nat.le_trans expiryRemaining (Nat.le_trans lockRemaining
      (Nat.le_trans outputRemaining (Nat.le_trans inputRemaining
        (Nat.le_trans groupRemaining versionRemaining)))))

/-- Prefix decoding is complete under every adequate explicit budget. -/
theorem decodePrefixWithBudget_complete (budget : Budget) (cursor : Cursor) (view : View)
    (next : Cursor) (specified : ViewWireSpec cursor view next)
    (inputsBudget : view.inputs.length ≤ budget.inputs)
    (outputsBudget : view.outputs.length ≤ budget.outputs)
    (joinSplitsBudget : view.joinSplits.length ≤ budget.joinSplits) :
    decodePrefixWithBudget budget cursor = .ok (view, next) := by
  obtain ⟨afterEnvelope, envelope, selected⟩ := specified.envelope_binding
  have envelopeRead : Envelope.read cursor = .ok
      (⟨⟨cursor.position, afterEnvelope.position⟩,
        ⟨view.version, some view.groupId⟩⟩, afterEnvelope) :=
    (Envelope.read_iff cursor _ afterEnvelope).mpr envelope
  have bodyDecoded := decodeSelected_complete budget cursor view.version view.groupId afterEnvelope
    view next envelope specified inputsBudget outputsBudget joinSplitsBudget
  simpa [decodePrefixWithBudget, envelopeRead, Except.mapError] using bodyDecoded

/-- Default prefix decoding is complete because its budgets are derived from
positive element minima and bounded available bytes. -/
theorem decodePrefix_complete (cursor : Cursor) (view : View) (next : Cursor)
    (specified : ViewWireSpec cursor view next) : decodePrefix cursor = .ok (view, next) := by
  rcases defaultBudgetAdequate cursor view next specified with ⟨inputs, outputs, joins⟩
  exact decodePrefixWithBudget_complete (Budget.forCursor cursor) cursor view next specified inputs outputs joins

/-- Default prefix decoding is equivalent to the independent complete grammar. -/
theorem decodePrefix_view_iff (cursor : Cursor) (view : View) (next : Cursor) :
    decodePrefix cursor = .ok (view, next) ↔ ViewWireSpec cursor view next := by
  constructor
  · intro decoded
    exact (decodePrefixWithBudget_sound (Budget.forCursor cursor) cursor view next decoded).1
  · exact decodePrefix_complete cursor view next

/-- Exact explicit-budget decoding is equivalent to an entire-cursor grammar
instance whose counted vectors meet that budget. -/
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
    have prefixDecoded := decodePrefixWithBudget_complete budget cursor view next specified
      inputsBudget outputsBudget joinSplitsBudget
    simp [decodeExactWithBudget, next, prefixDecoded]

/-- Exact default parsing is equivalent to the independent grammar over the
whole bounded source cursor. -/
theorem decodeExact_view_iff (cursor : Cursor) (view : View) :
    decodeExact cursor = .ok view ↔
      ViewWireSpec cursor view { cursor with position := cursor.limit } := by
  constructor
  · intro decoded
    exact (decodeExactWithBudget_iff (Budget.forCursor cursor) cursor view).mp decoded |>.1
  · intro specified
    rcases defaultBudgetAdequate cursor view { cursor with position := cursor.limit } specified with
      ⟨inputs, outputs, joins⟩
    exact (decodeExactWithBudget_iff (Budget.forCursor cursor) cursor view).mpr
      ⟨specified, inputs, outputs, joins⟩

/-- Exact decoding produces the independent materialized value grammar. -/
theorem decodeExact_sound (cursor : Cursor) (view : View)
    (decoded : decodeExact cursor = .ok view) :
    WireSpec cursor view.materialize { cursor with position := cursor.limit } :=
  ⟨view, (decodeExact_view_iff cursor view).mp decoded, rfl⟩

/-- Exact decoding is complete for every materialized whole-view grammar
instance. -/
theorem decodeExact_complete (cursor : Cursor) (value : Value)
    (specified : WireSpec cursor value { cursor with position := cursor.limit }) :
    ∃ view, decodeExact cursor = .ok view ∧ view.materialize = value := by
  rcases specified with ⟨view, viewSpec, materialized⟩
  exact ⟨view, (decodeExact_view_iff cursor view).mpr viewSpec, materialized⟩

/-- A successful prefix records its exact source interval. -/
theorem decodePrefix_span (cursor : Cursor) (view : View) (next : Cursor)
    (decoded : decodePrefix cursor = .ok (view, next)) :
    view.span.start = cursor.position ∧ view.span.stop = next.position := by
  rcases (decodePrefix_view_iff cursor view next).mp decoded with ⟨cursorEq, startEq, stopEq, _⟩
  exact ⟨startEq, stopEq⟩

/-- Exact framing rejects a proper nonempty suffix. -/
theorem decodeExact_rejects_trailing (cursor : Cursor) (view : View) (next : Cursor)
    (parsedPrefix : decodePrefix cursor = .ok (view, next))
    (trailing : next.position ≠ cursor.limit) :
    decodeExact cursor = .error (.malformed .trailingBytes) := by
  have rawPrefix : decodePrefixWithBudget (Budget.forCursor cursor) cursor = .ok (view, next) := by
    simpa [decodePrefix] using parsedPrefix
  simp [decodeExact, decodeExactWithBudget, rawPrefix, trailing, throw, throwThe, MonadExceptOf.throw]

/-- The exact source span length is its grammar endpoint difference. -/
theorem ViewWireSpec.span_length {cursor : Cursor} {view : View} {next : Cursor}
    (specified : ViewWireSpec cursor view next) :
    view.span.length = next.position - cursor.position := by
  rcases specified with ⟨cursorEq, startEq, stopEq, _⟩
  unfold Span.length
  rw [startEq, stopEq]

end Zcash.Transaction.V3
