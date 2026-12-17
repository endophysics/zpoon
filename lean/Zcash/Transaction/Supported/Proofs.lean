module

public import Lean.Elab.Tactic.Omega
public import Zcash.Transaction.Envelope.Proofs
public import Zcash.Transaction.Legacy.Proofs
public import Zcash.Transaction.Supported.Exec
public import Zcash.Transaction.V3.Proofs
public import Zcash.Transaction.V4.Proofs
public import Zcash.Transaction.V5.Proofs
public import Zcash.Transaction.V6.Proofs

@[expose] public section

namespace Zcash.Transaction.Supported

open Zcash.Encoding.Fields

attribute [local simp] bind pure Except.bind Except.pure

private theorem v1_not_effective (word : VersionWord.Word) (selected : V1.SelectsV1 word) :
    ¬ EffectiveV2.SelectsEffectiveV2 word := by
  obtain ⟨_, rawOne⟩ := selected
  rintro ⟨_, atLeastTwo⟩
  omega

private theorem v3_not_v4 (version : VersionWord.Word) (groupId : UInt32)
    (selected : V3.SelectsV3 version groupId) : ¬ V4.SelectsV4 version groupId := by
  obtain ⟨_, rawThree, _⟩ := selected
  rintro ⟨_, rawFour, _⟩
  omega

private theorem v3_not_v5 (version : VersionWord.Word) (groupId : UInt32)
    (selected : V3.SelectsV3 version groupId) : ¬ V5.SelectsV5 version groupId := by
  obtain ⟨_, rawThree, _⟩ := selected
  rintro ⟨_, rawFive, _⟩
  omega

private theorem v4_not_v5 (version : VersionWord.Word) (groupId : UInt32)
    (selected : V4.SelectsV4 version groupId) : ¬ V5.SelectsV5 version groupId := by
  obtain ⟨_, rawFour, _⟩ := selected
  rintro ⟨_, rawFive, _⟩
  omega

private theorem v3_not_v6 (version : VersionWord.Word) (groupId : UInt32)
    (selected : V3.SelectsV3 version groupId) : ¬ V6.SelectsV6 version groupId := by
  obtain ⟨_, rawThree, _⟩ := selected
  rintro ⟨_, rawSix, _⟩
  omega

private theorem v4_not_v6 (version : VersionWord.Word) (groupId : UInt32)
    (selected : V4.SelectsV4 version groupId) : ¬ V6.SelectsV6 version groupId := by
  obtain ⟨_, rawFour, _⟩ := selected
  rintro ⟨_, rawSix, _⟩
  omega

private theorem v5_not_v6 (version : VersionWord.Word) (groupId : UInt32)
    (selected : V5.SelectsV5 version groupId) : ¬ V6.SelectsV6 version groupId := by
  obtain ⟨_, rawFive, _⟩ := selected
  rintro ⟨_, rawSix, _⟩
  omega

/-- The executable classifier is exactly the six supported envelope/body
relations. In particular, unflagged raw three remains effective-V2. -/
theorem bodyFormat_iff (envelope : Envelope.Value) (format : BodyFormat) :
    bodyFormat envelope = some format ↔ format.Source envelope := by
  cases present : envelope.groupId with
  | none =>
    cases format with
    | v1 =>
      constructor
      · intro classified
        have selected : V1.selectsV1 envelope.version = true := by
          simpa [bodyFormat, present] using classified
        exact ⟨present, (V1.selectsV1_iff _).1 selected⟩
      · rintro ⟨_, selected⟩
        simp [bodyFormat, present, (V1.selectsV1_iff _).2 selected]
    | effectiveV2 =>
      constructor
      · intro classified
        by_cases v1 : V1.selectsV1 envelope.version = true
        · simp [bodyFormat, present, v1] at classified
        · have selected : EffectiveV2.selectsEffectiveV2 envelope.version = true := by
            simpa [bodyFormat, present, v1] using classified
          exact ⟨present, (EffectiveV2.selectsEffectiveV2_iff _).1 selected⟩
      · rintro ⟨_, selected⟩
        have noV1 : V1.selectsV1 envelope.version = false := by
          apply Bool.eq_false_iff.mpr
          intro v1
          exact v1_not_effective _ ((V1.selectsV1_iff _).1 v1) selected
        simp [bodyFormat, present, noV1, (EffectiveV2.selectsEffectiveV2_iff _).2 selected]
    | v3 =>
      cases v1 : V1.selectsV1 envelope.version <;>
        cases v2 : EffectiveV2.selectsEffectiveV2 envelope.version <;>
        simp [bodyFormat, BodyFormat.Source, present, v1, v2]
    | v4 =>
      cases v1 : V1.selectsV1 envelope.version <;>
        cases v2 : EffectiveV2.selectsEffectiveV2 envelope.version <;>
        simp [bodyFormat, BodyFormat.Source, present, v1, v2]
    | v5 =>
      cases v1 : V1.selectsV1 envelope.version <;>
        cases v2 : EffectiveV2.selectsEffectiveV2 envelope.version <;>
        simp [bodyFormat, BodyFormat.Source, present, v1, v2]
    | v6 =>
      cases v1 : V1.selectsV1 envelope.version <;>
        cases v2 : EffectiveV2.selectsEffectiveV2 envelope.version <;>
        simp [bodyFormat, BodyFormat.Source, present, v1, v2]
  | some groupId =>
    cases format with
    | v1 =>
      cases v3 : V3.selectsV3 envelope.version groupId <;>
        cases v4 : V4.selectsV4 envelope.version groupId <;>
        cases v5 : V5.selectsV5 envelope.version groupId <;>
        cases v6 : V6.selectsV6 envelope.version groupId <;>
        simp [bodyFormat, BodyFormat.Source, present, v3, v4, v5, v6]
    | effectiveV2 =>
      cases v3 : V3.selectsV3 envelope.version groupId <;>
        cases v4 : V4.selectsV4 envelope.version groupId <;>
        cases v5 : V5.selectsV5 envelope.version groupId <;>
        cases v6 : V6.selectsV6 envelope.version groupId <;>
        simp [bodyFormat, BodyFormat.Source, present, v3, v4, v5, v6]
    | v3 =>
      constructor
      · intro classified
        by_cases selected : V3.selectsV3 envelope.version groupId = true
        · exact ⟨groupId, present, (V3.selectsV3_iff _ _).1 selected⟩
        · cases v4 : V4.selectsV4 envelope.version groupId <;>
            cases v5 : V5.selectsV5 envelope.version groupId <;>
            cases v6 : V6.selectsV6 envelope.version groupId <;>
            simp [bodyFormat, present, selected, v4, v5, v6] at classified
      · rintro ⟨group, same, selected⟩
        have groupEq : group = groupId := Option.some.inj (same.symm.trans present)
        subst group
        simp [bodyFormat, present, (V3.selectsV3_iff _ _).2 selected]
    | v4 =>
      constructor
      · intro classified
        by_cases v3 : V3.selectsV3 envelope.version groupId = true
        · simp [bodyFormat, present, v3] at classified
        · by_cases selected : V4.selectsV4 envelope.version groupId = true
          · exact ⟨groupId, present, (V4.selectsV4_iff _ _).1 selected⟩
          · cases v5 : V5.selectsV5 envelope.version groupId <;>
              cases v6 : V6.selectsV6 envelope.version groupId <;>
              simp [bodyFormat, present, v3, selected, v5, v6] at classified
      · rintro ⟨group, same, selected⟩
        have groupEq : group = groupId := Option.some.inj (same.symm.trans present)
        subst group
        have noV3 : V3.selectsV3 envelope.version groupId = false := by
          apply Bool.eq_false_iff.mpr
          intro v3
          exact v3_not_v4 _ _ ((V3.selectsV3_iff _ _).1 v3) selected
        simp [bodyFormat, present, noV3, (V4.selectsV4_iff _ _).2 selected]
    | v5 =>
      constructor
      · intro classified
        by_cases v3 : V3.selectsV3 envelope.version groupId = true
        · simp [bodyFormat, present, v3] at classified
        · by_cases v4 : V4.selectsV4 envelope.version groupId = true
          · simp [bodyFormat, present, v3, v4] at classified
          · by_cases selected : V5.selectsV5 envelope.version groupId = true
            · exact ⟨groupId, present, (V5.selectsV5_iff _ _).1 selected⟩
            · cases v6 : V6.selectsV6 envelope.version groupId <;>
                simp [bodyFormat, present, v3, v4, selected, v6] at classified
      · rintro ⟨group, same, selected⟩
        have groupEq : group = groupId := Option.some.inj (same.symm.trans present)
        subst group
        have noV3 : V3.selectsV3 envelope.version groupId = false := by
          apply Bool.eq_false_iff.mpr
          intro v3
          exact v3_not_v5 _ _ ((V3.selectsV3_iff _ _).1 v3) selected
        have noV4 : V4.selectsV4 envelope.version groupId = false := by
          apply Bool.eq_false_iff.mpr
          intro v4
          exact v4_not_v5 _ _ ((V4.selectsV4_iff _ _).1 v4) selected
        simp [bodyFormat, present, noV3, noV4, (V5.selectsV5_iff _ _).2 selected]
    | v6 =>
      constructor
      · intro classified
        by_cases v3 : V3.selectsV3 envelope.version groupId = true
        · simp [bodyFormat, present, v3] at classified
        · by_cases v4 : V4.selectsV4 envelope.version groupId = true
          · simp [bodyFormat, present, v3, v4] at classified
          · by_cases v5 : V5.selectsV5 envelope.version groupId = true
            · simp [bodyFormat, present, v3, v4, v5] at classified
            · have selected : V6.selectsV6 envelope.version groupId = true := by
                simpa [bodyFormat, present, v3, v4, v5] using classified
              exact ⟨groupId, present, (V6.selectsV6_iff _ _).1 selected⟩
      · rintro ⟨group, same, selected⟩
        have groupEq : group = groupId := Option.some.inj (same.symm.trans present)
        subst group
        have noV3 : V3.selectsV3 envelope.version groupId = false := by
          apply Bool.eq_false_iff.mpr
          intro v3
          exact v3_not_v6 _ _ ((V3.selectsV3_iff _ _).1 v3) selected
        have noV4 : V4.selectsV4 envelope.version groupId = false := by
          apply Bool.eq_false_iff.mpr
          intro v4
          exact v4_not_v6 _ _ ((V4.selectsV4_iff _ _).1 v4) selected
        have noV5 : V5.selectsV5 envelope.version groupId = false := by
          apply Bool.eq_false_iff.mpr
          intro v5
          exact v5_not_v6 _ _ ((V5.selectsV5_iff _ _).1 v5) selected
        simp [bodyFormat, present, noV3, noV4, noV5, (V6.selectsV6_iff _ _).2 selected]

private theorem wrapV1_ok {result : Except V1.Error (V1.View × Cursor)} {view : View} {next : Cursor} :
    wrapV1 result = .ok (view, next) ↔
      ∃ body, result = .ok (body, next) ∧ view = .legacy (.v1 body) := by
  cases result with
  | error => simp [wrapV1]
  | ok pair =>
    obtain ⟨body, endpoint⟩ := pair
    simp only [wrapV1, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨body, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩

private theorem wrapEffectiveV2_ok {result : Except EffectiveV2.Error (EffectiveV2.View × Cursor)}
    {view : View} {next : Cursor} :
    wrapEffectiveV2 result = .ok (view, next) ↔
      ∃ body, result = .ok (body, next) ∧ view = .legacy (.effectiveV2 body) := by
  cases result with
  | error => simp [wrapEffectiveV2]
  | ok pair =>
    obtain ⟨body, endpoint⟩ := pair
    simp only [wrapEffectiveV2, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨body, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩

private theorem wrapV3_ok {result : Except V3.Error (V3.View × Cursor)} {view : View} {next : Cursor} :
    wrapV3 result = .ok (view, next) ↔
      ∃ body, result = .ok (body, next) ∧ view = .v3 body := by
  cases result with
  | error => simp [wrapV3]
  | ok pair =>
    obtain ⟨body, endpoint⟩ := pair
    simp only [wrapV3, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨body, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩

private theorem wrapV4_ok {result : Except V4.Error (V4.View × Cursor)} {view : View} {next : Cursor} :
    wrapV4 result = .ok (view, next) ↔
      ∃ body, result = .ok (body, next) ∧ view = .v4 body := by
  cases result with
  | error => simp [wrapV4]
  | ok pair =>
    obtain ⟨body, endpoint⟩ := pair
    simp only [wrapV4, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨body, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩

private theorem wrapV5_ok {result : Except V5.Error (V5.View × Cursor)} {view : View} {next : Cursor} :
    wrapV5 result = .ok (view, next) ↔
      ∃ body, result = .ok (body, next) ∧ view = .v5 body := by
  cases result with
  | error => simp [wrapV5]
  | ok pair =>
    obtain ⟨body, endpoint⟩ := pair
    simp only [wrapV5, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨body, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩

private theorem wrapV6_ok {result : Except V6.Error (V6.View × Cursor)} {view : View} {next : Cursor} :
    wrapV6 result = .ok (view, next) ↔
      ∃ body, result = .ok (body, next) ∧ view = .v6 body := by
  cases result with
  | error => simp [wrapV6]
  | ok pair =>
    obtain ⟨body, endpoint⟩ := pair
    simp only [wrapV6, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨body, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩

private theorem wrapV1_not_unsupported (result : Except V1.Error (V1.View × Cursor))
    (value : Envelope.Value) : wrapV1 result ≠ .error (.unsupported value) := by
  cases result <;> simp [wrapV1]

private theorem wrapEffectiveV2_not_unsupported
    (result : Except EffectiveV2.Error (EffectiveV2.View × Cursor)) (value : Envelope.Value) :
    wrapEffectiveV2 result ≠ .error (.unsupported value) := by
  cases result <;> simp [wrapEffectiveV2]

private theorem wrapV3_not_unsupported (result : Except V3.Error (V3.View × Cursor))
    (value : Envelope.Value) : wrapV3 result ≠ .error (.unsupported value) := by
  cases result <;> simp [wrapV3]

private theorem wrapV4_not_unsupported (result : Except V4.Error (V4.View × Cursor))
    (value : Envelope.Value) : wrapV4 result ≠ .error (.unsupported value) := by
  cases result <;> simp [wrapV4]

private theorem wrapV5_not_unsupported (result : Except V5.Error (V5.View × Cursor))
    (value : Envelope.Value) : wrapV5 result ≠ .error (.unsupported value) := by
  cases result <;> simp [wrapV5]

private theorem wrapV6_not_unsupported (result : Except V6.Error (V6.View × Cursor))
    (value : Envelope.Value) : wrapV6 result ≠ .error (.unsupported value) := by
  cases result <;> simp [wrapV6]

private theorem onV1 {cursor afterEnvelope : Cursor} {envelope : Envelope.View}
    (readEnvelope : Envelope.read cursor = .ok (envelope, afterEnvelope))
    (formatted : bodyFormat envelope.value = some .v1) :
    decodePrefix cursor = wrapV1 (V1.decodePrefix cursor) := by
  have envelopeWire := (Envelope.read_iff _ _ _).1 readEnvelope
  have source := (bodyFormat_iff _ _).1 formatted
  obtain ⟨groupAbsent, selected⟩ := source
  obtain ⟨_, _, afterWord, word, group⟩ := envelopeWire
  have afterEq : afterEnvelope = afterWord := by
    simpa [Envelope.GroupWireSpec, groupAbsent, selected.1] using group
  have wordRead : VersionWord.read cursor = .ok (envelope.value.version, afterWord) :=
    (VersionWord.read_iff _ _ _).2 word
  have selectedBool : V1.selectsV1 envelope.value.version = true :=
    (V1.selectsV1_iff _).2 selected
  have handoff : V1.decodeSelected (V1.Budget.forCursor cursor) cursor envelope.value.version afterEnvelope =
      V1.decodePrefix cursor := by
    rw [afterEq]
    simpa [V1.decodePrefix] using V1.decodeSelected_eq_decodePrefixWithBudget
      (V1.Budget.forCursor cursor) cursor afterWord envelope.value.version wordRead selectedBool
  simpa [decodePrefix, readEnvelope, formatted] using congrArg wrapV1 handoff

private theorem onEffectiveV2 {cursor afterEnvelope : Cursor} {envelope : Envelope.View}
    (readEnvelope : Envelope.read cursor = .ok (envelope, afterEnvelope))
    (formatted : bodyFormat envelope.value = some .effectiveV2) :
    decodePrefix cursor = wrapEffectiveV2 (EffectiveV2.decodePrefix cursor) := by
  have envelopeWire := (Envelope.read_iff _ _ _).1 readEnvelope
  have source := (bodyFormat_iff _ _).1 formatted
  obtain ⟨groupAbsent, selected⟩ := source
  obtain ⟨_, _, afterWord, word, group⟩ := envelopeWire
  have afterEq : afterEnvelope = afterWord := by
    simpa [Envelope.GroupWireSpec, groupAbsent, selected.1] using group
  have wordRead : VersionWord.read cursor = .ok (envelope.value.version, afterWord) :=
    (VersionWord.read_iff _ _ _).2 word
  have selectedBool : EffectiveV2.selectsEffectiveV2 envelope.value.version = true :=
    (EffectiveV2.selectsEffectiveV2_iff _).2 selected
  have handoff : EffectiveV2.decodeSelected (EffectiveV2.Budget.forCursor cursor) cursor
      envelope.value.version afterEnvelope = EffectiveV2.decodePrefix cursor := by
    rw [afterEq]
    simpa [EffectiveV2.decodePrefix] using EffectiveV2.decodeSelected_eq_decodePrefixWithBudget
      (EffectiveV2.Budget.forCursor cursor) cursor afterWord envelope.value.version wordRead selectedBool
  simpa [decodePrefix, readEnvelope, formatted] using congrArg wrapEffectiveV2 handoff

private theorem onV3 {cursor afterEnvelope : Cursor} {envelope : Envelope.View}
    (readEnvelope : Envelope.read cursor = .ok (envelope, afterEnvelope))
    (formatted : bodyFormat envelope.value = some .v3) :
    decodePrefix cursor = wrapV3 (V3.decodePrefix cursor) := by
  obtain ⟨groupId, present, _⟩ := (bodyFormat_iff _ _).1 formatted
  cases envelope with
  | mk span value =>
    cases value with
    | mk version group =>
      change group = some groupId at present
      subst group
      simp [decodePrefix, V3.decodePrefix, V3.decodePrefixWithBudget, readEnvelope, formatted,
        Except.mapError]

private theorem onV4 {cursor afterEnvelope : Cursor} {envelope : Envelope.View}
    (readEnvelope : Envelope.read cursor = .ok (envelope, afterEnvelope))
    (formatted : bodyFormat envelope.value = some .v4) :
    decodePrefix cursor = wrapV4 (V4.decodePrefix cursor) := by
  obtain ⟨groupId, present, _⟩ := (bodyFormat_iff _ _).1 formatted
  cases envelope with
  | mk span value =>
    cases value with
    | mk version group =>
      change group = some groupId at present
      subst group
      simp [decodePrefix, V4.decodePrefix, V4.decodePrefixWithBudget, readEnvelope, formatted,
        Except.mapError]

private theorem onV5 {cursor afterEnvelope : Cursor} {envelope : Envelope.View}
    (readEnvelope : Envelope.read cursor = .ok (envelope, afterEnvelope))
    (formatted : bodyFormat envelope.value = some .v5) :
    decodePrefix cursor = wrapV5 (V5.decodePrefix cursor) := by
  obtain ⟨groupId, present, _⟩ := (bodyFormat_iff _ _).1 formatted
  cases envelope with
  | mk span value =>
    cases value with
    | mk version group =>
      change group = some groupId at present
      subst group
      simp [decodePrefix, V5.decodePrefix, V5.decodePrefixWithBudget, readEnvelope, formatted,
        Except.mapError]

private theorem onV6 {cursor afterEnvelope : Cursor} {envelope : Envelope.View}
    (readEnvelope : Envelope.read cursor = .ok (envelope, afterEnvelope))
    (formatted : bodyFormat envelope.value = some .v6) :
    decodePrefix cursor = wrapV6 (V6.decodePrefix cursor) := by
  obtain ⟨groupId, present, _⟩ := (bodyFormat_iff _ _).1 formatted
  cases envelope with
  | mk span value =>
    cases value with
    | mk version group =>
      change group = some groupId at present
      subst group
      simp [decodePrefix, V6.decodePrefix, V6.decodePrefixWithBudget, readEnvelope, formatted,
        Except.mapError]

/-- Prefix execution reads the complete envelope before selecting exactly one
supported grammar. -/
theorem decodePrefix_view_iff (cursor : Cursor) (view : View) (next : Cursor) :
    decodePrefix cursor = .ok (view, next) ↔ ViewWireSpec cursor view next := by
  constructor
  · intro decoded
    cases envelopeRead : Envelope.read cursor with
    | error error => simp [decodePrefix, envelopeRead] at decoded
    | ok pair =>
      obtain ⟨envelope, afterEnvelope⟩ := pair
      cases formatted : bodyFormat envelope.value with
      | none => simp [decodePrefix, envelopeRead, formatted] at decoded
      | some format =>
        cases format with
        | v1 =>
          rw [onV1 envelopeRead formatted, wrapV1_ok] at decoded
          obtain ⟨body, child, rfl⟩ := decoded
          exact (V1.decodePrefix_view_iff _ _ _).1 child
        | effectiveV2 =>
          rw [onEffectiveV2 envelopeRead formatted, wrapEffectiveV2_ok] at decoded
          obtain ⟨body, child, rfl⟩ := decoded
          exact (EffectiveV2.decodePrefix_view_iff _ _ _).1 child
        | v3 =>
          rw [onV3 envelopeRead formatted, wrapV3_ok] at decoded
          obtain ⟨body, child, rfl⟩ := decoded
          exact (V3.decodePrefix_view_iff _ _ _).1 child
        | v4 =>
          rw [onV4 envelopeRead formatted, wrapV4_ok] at decoded
          obtain ⟨body, child, rfl⟩ := decoded
          exact (V4.decodePrefix_view_iff _ _ _).1 child
        | v5 =>
          rw [onV5 envelopeRead formatted, wrapV5_ok] at decoded
          obtain ⟨body, child, rfl⟩ := decoded
          exact (V5.decodePrefix_view_iff _ _ _).1 child
        | v6 =>
          rw [onV6 envelopeRead formatted, wrapV6_ok] at decoded
          obtain ⟨body, child, rfl⟩ := decoded
          exact (V6.decodePrefix_view_iff _ _ _).1 child
  · intro source
    cases view with
    | legacy body =>
      cases body with
      | v1 body =>
        have child : V1.ViewWireSpec cursor body next := source
        obtain ⟨afterWord, _, _, word, selected, _, _, _⟩ := child.2.2.2
        let envelope : Envelope.View :=
          ⟨⟨cursor.position, afterWord.position⟩, ⟨body.version, none⟩⟩
        have envelopeWire : Envelope.ViewWireSpec cursor envelope afterWord := by
          refine ⟨rfl, rfl, afterWord, word, ?_⟩
          simp [envelope, Envelope.GroupWireSpec, selected.1]
        have envelopeRead : Envelope.read cursor = .ok (envelope, afterWord) :=
          (Envelope.read_iff _ _ _).2 envelopeWire
        have formatted : bodyFormat envelope.value = some .v1 :=
          (bodyFormat_iff _ _).2 ⟨rfl, selected⟩
        rw [onV1 envelopeRead formatted, wrapV1_ok]
        exact ⟨body, (V1.decodePrefix_view_iff _ _ _).2 child, rfl⟩
      | effectiveV2 body =>
        have child : EffectiveV2.ViewWireSpec cursor body next := source
        obtain ⟨afterWord, word, selected⟩ := child.version_binding
        let envelope : Envelope.View :=
          ⟨⟨cursor.position, afterWord.position⟩, ⟨body.version, none⟩⟩
        have envelopeWire : Envelope.ViewWireSpec cursor envelope afterWord := by
          refine ⟨rfl, rfl, afterWord, word, ?_⟩
          simp [envelope, Envelope.GroupWireSpec, selected.1]
        have envelopeRead : Envelope.read cursor = .ok (envelope, afterWord) :=
          (Envelope.read_iff _ _ _).2 envelopeWire
        have formatted : bodyFormat envelope.value = some .effectiveV2 :=
          (bodyFormat_iff _ _).2 ⟨rfl, selected⟩
        rw [onEffectiveV2 envelopeRead formatted, wrapEffectiveV2_ok]
        exact ⟨body, (EffectiveV2.decodePrefix_view_iff _ _ _).2 child, rfl⟩
    | v3 body =>
      have child : V3.ViewWireSpec cursor body next := source
      obtain ⟨afterGroup, envelopeWire, selected⟩ := child.envelope_binding
      let envelope : Envelope.View :=
        ⟨⟨cursor.position, afterGroup.position⟩, ⟨body.version, some body.groupId⟩⟩
      have matchedEnvelope : Envelope.ViewWireSpec cursor envelope afterGroup := by
        simpa [envelope] using envelopeWire
      have envelopeRead : Envelope.read cursor = .ok (envelope, afterGroup) :=
        (Envelope.read_iff _ _ _).2 matchedEnvelope
      have formatted : bodyFormat envelope.value = some .v3 :=
        (bodyFormat_iff _ _).2 ⟨body.groupId, rfl, selected⟩
      rw [onV3 envelopeRead formatted, wrapV3_ok]
      exact ⟨body, (V3.decodePrefix_view_iff _ _ _).2 child, rfl⟩
    | v4 body =>
      have child : V4.ViewWireSpec cursor body next := source
      obtain ⟨afterGroup, envelopeWire, selected⟩ := child.envelope_binding
      let envelope : Envelope.View :=
        ⟨⟨cursor.position, afterGroup.position⟩, ⟨body.version, some body.groupId⟩⟩
      have matchedEnvelope : Envelope.ViewWireSpec cursor envelope afterGroup := by
        simpa [envelope] using envelopeWire
      have envelopeRead : Envelope.read cursor = .ok (envelope, afterGroup) :=
        (Envelope.read_iff _ _ _).2 matchedEnvelope
      have formatted : bodyFormat envelope.value = some .v4 :=
        (bodyFormat_iff _ _).2 ⟨body.groupId, rfl, selected⟩
      rw [onV4 envelopeRead formatted, wrapV4_ok]
      exact ⟨body, (V4.decodePrefix_view_iff _ _ _).2 child, rfl⟩
    | v5 body =>
      have child : V5.ViewWireSpec cursor body next := source
      obtain ⟨afterGroup, envelopeWire, selected⟩ := child.envelope_binding
      let envelope : Envelope.View :=
        ⟨⟨cursor.position, afterGroup.position⟩, ⟨body.version, some body.groupId⟩⟩
      have matchedEnvelope : Envelope.ViewWireSpec cursor envelope afterGroup := by
        simpa [envelope] using envelopeWire
      have envelopeRead : Envelope.read cursor = .ok (envelope, afterGroup) :=
        (Envelope.read_iff _ _ _).2 matchedEnvelope
      have formatted : bodyFormat envelope.value = some .v5 :=
        (bodyFormat_iff _ _).2 ⟨body.groupId, rfl, selected⟩
      rw [onV5 envelopeRead formatted, wrapV5_ok]
      exact ⟨body, (V5.decodePrefix_view_iff _ _ _).2 child, rfl⟩
    | v6 body =>
      have child : V6.ViewWireSpec cursor body next := source
      obtain ⟨afterGroup, envelopeWire, selected⟩ := child.envelope_binding
      let envelope : Envelope.View :=
        ⟨⟨cursor.position, afterGroup.position⟩, ⟨body.version, some body.groupId⟩⟩
      have matchedEnvelope : Envelope.ViewWireSpec cursor envelope afterGroup := by
        simpa [envelope] using envelopeWire
      have envelopeRead : Envelope.read cursor = .ok (envelope, afterGroup) :=
        (Envelope.read_iff _ _ _).2 matchedEnvelope
      have formatted : bodyFormat envelope.value = some .v6 :=
        (bodyFormat_iff _ _).2 ⟨body.groupId, rfl, selected⟩
      rw [onV6 envelopeRead formatted, wrapV6_ok]
      exact ⟨body, (V6.decodePrefix_view_iff _ _ _).2 child, rfl⟩

/-- An unsupported result is a complete envelope whose retained discriminators
select no supported body; the result never fabricates a body endpoint. -/
theorem decodePrefix_unsupported_iff (cursor : Cursor) (value : Envelope.Value) :
    decodePrefix cursor = .error (.unsupported value) ↔
      ∃ envelope afterEnvelope, Envelope.read cursor = .ok (envelope, afterEnvelope) ∧
        envelope.value = value ∧ bodyFormat value = none := by
  constructor
  · intro decoded
    cases envelopeRead : Envelope.read cursor with
    | error error => simp [decodePrefix, envelopeRead] at decoded
    | ok pair =>
      obtain ⟨envelope, afterEnvelope⟩ := pair
      cases formatted : bodyFormat envelope.value with
      | none =>
        have same : envelope.value = value := by
          simpa [decodePrefix, envelopeRead, formatted] using decoded
        subst value
        exact ⟨envelope, afterEnvelope, rfl, rfl, formatted⟩
      | some format =>
        cases format with
        | v1 =>
          exact (wrapV1_not_unsupported
            (V1.decodeSelected (V1.Budget.forCursor cursor) cursor envelope.value.version afterEnvelope)
            value (by simpa [decodePrefix, envelopeRead, formatted] using decoded)).elim
        | effectiveV2 =>
          exact (wrapEffectiveV2_not_unsupported
            (EffectiveV2.decodeSelected (EffectiveV2.Budget.forCursor cursor) cursor envelope.value.version
              afterEnvelope)
            value (by simpa [decodePrefix, envelopeRead, formatted] using decoded)).elim
        | v3 =>
          obtain ⟨groupId, present, _⟩ := (bodyFormat_iff _ _).1 formatted
          exact (wrapV3_not_unsupported
            (V3.decodeSelected (V3.Budget.forCursor cursor) cursor envelope.value.version groupId afterEnvelope)
            value (by simpa [decodePrefix, envelopeRead, formatted, present] using decoded)).elim
        | v4 =>
          obtain ⟨groupId, present, _⟩ := (bodyFormat_iff _ _).1 formatted
          exact (wrapV4_not_unsupported
            (V4.decodeSelected (V4.Budget.forCursor cursor) cursor envelope.value.version groupId afterEnvelope)
            value (by simpa [decodePrefix, envelopeRead, formatted, present] using decoded)).elim
        | v5 =>
          obtain ⟨groupId, present, _⟩ := (bodyFormat_iff _ _).1 formatted
          exact (wrapV5_not_unsupported
            (V5.decodeSelected (V5.Budget.forCursor cursor) cursor envelope.value.version groupId afterEnvelope)
            value (by simpa [decodePrefix, envelopeRead, formatted, present] using decoded)).elim
        | v6 =>
          obtain ⟨groupId, present, _⟩ := (bodyFormat_iff _ _).1 formatted
          exact (wrapV6_not_unsupported
            (V6.decodeSelected (V6.Budget.forCursor cursor) cursor envelope.value.version groupId afterEnvelope)
            value (by simpa [decodePrefix, envelopeRead, formatted, present] using decoded)).elim
  · rintro ⟨envelope, afterEnvelope, envelopeRead, same, unselected⟩
    subst value
    simp [decodePrefix, envelopeRead, unselected]

variable {cursor next replacement : Cursor} {view : View}

theorem ViewWireSpec.fromV1 {body : V1.View} (source : V1.ViewWireSpec cursor body next) :
    ViewWireSpec cursor (View.fromV1 body) next := by
  change V1.ViewWireSpec cursor body next
  exact source

theorem ViewWireSpec.fromEffectiveV2 {body : EffectiveV2.View}
    (source : EffectiveV2.ViewWireSpec cursor body next) :
    ViewWireSpec cursor (View.fromEffectiveV2 body) next := by
  change Legacy.ViewWireSpec cursor (.effectiveV2 body) next
  exact source

theorem ViewWireSpec.fromV3 {body : V3.View} (source : V3.ViewWireSpec cursor body next) :
    ViewWireSpec cursor (View.fromV3 body) next := by
  change V3.ViewWireSpec cursor body next
  exact source

theorem ViewWireSpec.fromV4 {body : V4.View} (source : V4.ViewWireSpec cursor body next) :
    ViewWireSpec cursor (View.fromV4 body) next := by
  change V4.ViewWireSpec cursor body next
  exact source

theorem ViewWireSpec.fromV5 {body : V5.View} (source : V5.ViewWireSpec cursor body next) :
    ViewWireSpec cursor (View.fromV5 body) next := by
  change V5.ViewWireSpec cursor body next
  exact source

theorem ViewWireSpec.fromV6 {body : V6.View} (source : V6.ViewWireSpec cursor body next) :
    ViewWireSpec cursor (View.fromV6 body) next := by
  change V6.ViewWireSpec cursor body next
  exact source

theorem decodePrefix_includesV1 {body : V1.View}
    (parsed : V1.decodePrefix cursor = .ok (body, next)) :
    decodePrefix cursor = .ok (View.fromV1 body, next) :=
  (decodePrefix_view_iff _ _ _).2
    (ViewWireSpec.fromV1 ((V1.decodePrefix_view_iff _ _ _).1 parsed))

theorem decodeExact_includesV1 {body : V1.View} (parsed : V1.decodeExact cursor = .ok body) :
    decodeExact cursor = .ok (View.fromV1 body) := by
  have source := ViewWireSpec.fromV1 ((V1.decodeExact_view_iff _ _).1 parsed)
  have parsedPrefix := (decodePrefix_view_iff _ _ _).2 source
  simp [decodeExact, parsedPrefix]

theorem decodePrefix_includesEffectiveV2 {body : EffectiveV2.View}
    (parsed : EffectiveV2.decodePrefix cursor = .ok (body, next)) :
    decodePrefix cursor = .ok (View.fromEffectiveV2 body, next) :=
  (decodePrefix_view_iff _ _ _).2
    (ViewWireSpec.fromEffectiveV2 ((EffectiveV2.decodePrefix_view_iff _ _ _).1 parsed))

theorem decodeExact_includesEffectiveV2 {body : EffectiveV2.View}
    (parsed : EffectiveV2.decodeExact cursor = .ok body) :
    decodeExact cursor = .ok (View.fromEffectiveV2 body) := by
  have source := ViewWireSpec.fromEffectiveV2 ((EffectiveV2.decodeExact_view_iff _ _).1 parsed)
  have parsedPrefix := (decodePrefix_view_iff _ _ _).2 source
  simp [decodeExact, parsedPrefix]

theorem decodePrefix_includesV3 {body : V3.View}
    (parsed : V3.decodePrefix cursor = .ok (body, next)) :
    decodePrefix cursor = .ok (View.fromV3 body, next) :=
  (decodePrefix_view_iff _ _ _).2
    (ViewWireSpec.fromV3 ((V3.decodePrefix_view_iff _ _ _).1 parsed))

theorem decodeExact_includesV3 {body : V3.View} (parsed : V3.decodeExact cursor = .ok body) :
    decodeExact cursor = .ok (View.fromV3 body) := by
  have source := ViewWireSpec.fromV3 ((V3.decodeExact_view_iff _ _).1 parsed)
  have parsedPrefix := (decodePrefix_view_iff _ _ _).2 source
  simp [decodeExact, parsedPrefix]

theorem decodePrefix_includesV4 {body : V4.View}
    (parsed : V4.decodePrefix cursor = .ok (body, next)) :
    decodePrefix cursor = .ok (View.fromV4 body, next) :=
  (decodePrefix_view_iff _ _ _).2
    (ViewWireSpec.fromV4 ((V4.decodePrefix_view_iff _ _ _).1 parsed))

theorem decodeExact_includesV4 {body : V4.View} (parsed : V4.decodeExact cursor = .ok body) :
    decodeExact cursor = .ok (View.fromV4 body) := by
  have source := ViewWireSpec.fromV4 ((V4.decodeExact_view_iff _ _).1 parsed)
  have parsedPrefix := (decodePrefix_view_iff _ _ _).2 source
  simp [decodeExact, parsedPrefix]

theorem decodePrefix_includesV5 {body : V5.View}
    (parsed : V5.decodePrefix cursor = .ok (body, next)) :
    decodePrefix cursor = .ok (View.fromV5 body, next) :=
  (decodePrefix_view_iff _ _ _).2
    (ViewWireSpec.fromV5 ((V5.decodePrefix_view_iff _ _ _).1 parsed))

theorem decodeExact_includesV5 {body : V5.View} (parsed : V5.decodeExact cursor = .ok body) :
    decodeExact cursor = .ok (View.fromV5 body) := by
  have source := ViewWireSpec.fromV5 ((V5.decodeExact_view_iff _ _).1 parsed)
  have parsedPrefix := (decodePrefix_view_iff _ _ _).2 source
  simp [decodeExact, parsedPrefix]

theorem decodePrefix_includesV6 {body : V6.View}
    (parsed : V6.decodePrefix cursor = .ok (body, next)) :
    decodePrefix cursor = .ok (View.fromV6 body, next) :=
  (decodePrefix_view_iff _ _ _).2
    (ViewWireSpec.fromV6 ((V6.decodePrefix_view_iff _ _ _).1 parsed))

theorem decodeExact_includesV6 {body : V6.View} (parsed : V6.decodeExact cursor = .ok body) :
    decodeExact cursor = .ok (View.fromV6 body) := by
  have source := ViewWireSpec.fromV6 ((V6.decodeExact_view_iff _ _).1 parsed)
  have parsedPrefix := (decodePrefix_view_iff _ _ _).2 source
  simp [decodeExact, parsedPrefix]

theorem View.materialize_fromV1 (body : V1.View) :
    (View.fromV1 body).materialize = Value.fromV1 body.materialize := rfl

theorem View.materialize_fromEffectiveV2 (body : EffectiveV2.View) :
    (View.fromEffectiveV2 body).materialize = Value.fromEffectiveV2 body.materialize := rfl

theorem View.materialize_fromV3 (body : V3.View) :
    (View.fromV3 body).materialize = Value.fromV3 body.materialize := rfl

theorem View.materialize_fromV4 (body : V4.View) :
    (View.fromV4 body).materialize = Value.fromV4 body.materialize := rfl

theorem View.materialize_fromV5 (body : V5.View) :
    (View.fromV5 body).materialize = Value.fromV5 body.materialize := rfl

theorem View.materialize_fromV6 (body : V6.View) :
    (View.fromV6 body).materialize = Value.fromV6 body.materialize := rfl

theorem ViewWireSpec.cursor_eq (source : ViewWireSpec cursor view next) : view.cursor = cursor := by
  cases view with
  | legacy body => exact (show Legacy.ViewWireSpec cursor body next from source).cursor_eq
  | v3 body => exact (show V3.ViewWireSpec cursor body next from source).1
  | v4 body => exact (show V4.ViewWireSpec cursor body next from source).1
  | v5 body => exact (show V5.ViewWireSpec cursor body next from source).1
  | v6 body => exact (show V6.ViewWireSpec cursor body next from source).cursor_eq

theorem ViewWireSpec.start_eq (source : ViewWireSpec cursor view next) : view.span.start = cursor.position := by
  cases view with
  | legacy body => exact (show Legacy.ViewWireSpec cursor body next from source).start_eq
  | v3 body => exact (show V3.ViewWireSpec cursor body next from source).2.1
  | v4 body => exact (show V4.ViewWireSpec cursor body next from source).2.1
  | v5 body => exact (show V5.ViewWireSpec cursor body next from source).2.1
  | v6 body => exact (show V6.ViewWireSpec cursor body next from source).start_eq

theorem ViewWireSpec.stop_eq (source : ViewWireSpec cursor view next) : view.span.stop = next.position := by
  cases view with
  | legacy body => exact (show Legacy.ViewWireSpec cursor body next from source).stop_eq
  | v3 body => exact (show V3.ViewWireSpec cursor body next from source).2.2.1
  | v4 body => exact (show V4.ViewWireSpec cursor body next from source).2.2.1
  | v5 body => exact (show V5.ViewWireSpec cursor body next from source).2.2.1
  | v6 body => exact (show V6.ViewWireSpec cursor body next from source).stop_eq

theorem ViewWireSpec.next_eq (source : ViewWireSpec cursor view next) : view.next = next := by
  cases view with
  | legacy body => exact (show Legacy.ViewWireSpec cursor body next from source).next_eq
  | v3 body => exact (show V3.ViewWireSpec cursor body next from source).next_eq
  | v4 body => exact (show V4.ViewWireSpec cursor body next from source).next_eq
  | v5 body => exact (show V5.ViewWireSpec cursor body next from source).next_eq
  | v6 body => exact (show V6.ViewWireSpec cursor body next from source).next_eq

/-- The V1 lower bound remains the union's lower bound. -/
theorem ViewWireSpec.advances (source : ViewWireSpec cursor view next) : cursor.AdvancesAtLeast next 10 := by
  cases view with
  | legacy body => exact (show Legacy.ViewWireSpec cursor body next from source).advances
  | v3 body =>
    obtain ⟨valid, bytes, limit, minimum, stop⟩ :=
      V3.elementMinimum (show V3.ViewWireSpec cursor body next from source)
    exact ⟨valid, bytes, limit, by omega, stop⟩
  | v4 body =>
    obtain ⟨valid, bytes, limit, minimum, stop⟩ :=
      (show V4.ViewWireSpec cursor body next from source).advances
    exact ⟨valid, bytes, limit, by omega, stop⟩
  | v5 body =>
    obtain ⟨valid, bytes, limit, minimum, stop⟩ :=
      (show V5.ViewWireSpec cursor body next from source).advances
    exact ⟨valid, bytes, limit, by omega, stop⟩
  | v6 body =>
    obtain ⟨valid, bytes, limit, minimum, stop⟩ :=
      (show V6.ViewWireSpec cursor body next from source).advances
    exact ⟨valid, bytes, limit, by omega, stop⟩

theorem elementMinimum : ElementMinimum 10 ViewWireSpec := fun source => source.advances

theorem ViewWireSpec.version_binding (source : ViewWireSpec cursor view next) :
    ∃ afterWord, VersionWord.WireSpec cursor view.version afterWord ∧
      match view with
      | .legacy body =>
        match body with
        | .v1 body => V1.SelectsV1 body.version
        | .effectiveV2 body => EffectiveV2.SelectsEffectiveV2 body.version
      | .v3 body => V3.SelectsV3 body.version body.groupId
      | .v4 body => V4.SelectsV4 body.version body.groupId
      | .v5 body => V5.SelectsV5 body.version body.groupId
      | .v6 body => V6.SelectsV6 body.version body.groupId := by
  cases view with
  | legacy body =>
    cases body with
    | v1 body =>
      have child : V1.ViewWireSpec cursor body next := source
      obtain ⟨afterWord, _, _, word, selected, _, _, _⟩ := child.2.2.2
      exact ⟨afterWord, word, selected⟩
    | effectiveV2 body =>
      obtain ⟨afterWord, word, selected⟩ :=
        (show EffectiveV2.ViewWireSpec cursor body next from source).version_binding
      exact ⟨afterWord, word, selected⟩
  | v3 body =>
    have child : V3.ViewWireSpec cursor body next := source
    obtain ⟨afterWord, _, _, _, versionWire, _, _⟩ := child.scalar_bindings
    obtain ⟨_, _, selected⟩ := child.envelope_binding
    exact ⟨afterWord, versionWire, selected⟩
  | v4 body =>
    have child : V4.ViewWireSpec cursor body next := source
    obtain ⟨_, envelopeWire, selected⟩ := child.envelope_binding
    obtain ⟨_, _, afterWord, word, _⟩ := envelopeWire
    exact ⟨afterWord, word, selected⟩
  | v5 body =>
    have child : V5.ViewWireSpec cursor body next := source
    obtain ⟨_, envelopeWire, selected⟩ := child.envelope_binding
    obtain ⟨_, _, afterWord, word, _⟩ := envelopeWire
    exact ⟨afterWord, word, selected⟩
  | v6 body =>
    have child : V6.ViewWireSpec cursor body next := source
    obtain ⟨_, envelopeWire, selected⟩ := child.envelope_binding
    obtain ⟨_, _, afterWord, word, _⟩ := envelopeWire
    exact ⟨afterWord, word, selected⟩

/-- Exact decoding consumes exactly the supplied bounded source. -/
theorem decodeExact_view_iff (cursor : Cursor) (view : View) :
    decodeExact cursor = .ok view ↔ ViewWireSpec cursor view { cursor with position := cursor.limit } := by
  constructor
  · intro decoded
    unfold decodeExact at decoded
    cases parsed : decodePrefix cursor with
    | error error => simp [parsed] at decoded
    | ok pair =>
      obtain ⟨child, endpoint⟩ := pair
      by_cases last : endpoint.position = cursor.limit
      · have equal : child = view := by simpa [parsed, last] using decoded
        subst child
        have source := (decodePrefix_view_iff _ _ _).1 parsed
        have endpointEq : endpoint = { cursor with position := cursor.limit } := by
          rw [← source.next_eq]
          simp only [View.next, source.cursor_eq, source.stop_eq, last]
        simpa only [endpointEq] using source
      · simp [parsed, last, throw, throwThe, MonadExceptOf.throw] at decoded
  · intro source
    have parsed := (decodePrefix_view_iff _ _ _).2 source
    simp [decodeExact, parsed]

theorem decodeExact_rejects_trailing (decoded : decodePrefix cursor = .ok (view, next))
    (trailing : next.position < cursor.limit) : decodeExact cursor = .error .trailingBytes := by
  simp [decodeExact, decoded, Nat.ne_of_lt trailing, throw, throwThe, MonadExceptOf.throw]

end Zcash.Transaction.Supported
