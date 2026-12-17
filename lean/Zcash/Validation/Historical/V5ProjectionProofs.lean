module

public import Zcash.Block.Supported.Proofs
public import Zcash.Transaction.V5.Proofs
public import Zcash.Transaction.V5.LayoutProofs
public import Zcash.Transaction.V5.ValueReadbackProofs
public import Zcash.Pools.Sapling.WireV5.ReaderProofs
public import Zcash.Validation.Historical.Spec
public import Zcash.Validation.Historical.V5ProjectionExec

@[expose] public section

namespace Zcash.Validation.Historical.V5Projection
open Zcash.Encoding.Fields (Cursor Span BytesSpec CompactSize64Spec littleEndianValue)
open Zcash.Encoding.Words (Hash32WireSpec)
open Zcash.Transaction

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

theorem decodePrefix_iff (cursor : Cursor) (body : Body) (next : Cursor) :
    decodePrefix cursor = .ok (body, next) ↔
      ∃ view, V5.ViewWireSpec cursor view next ∧ body = fields view := by
  constructor
  · intro decoded
    unfold decodePrefix at decoded
    cases parsed : V5.decodePrefix cursor with
    | error error => simp [parsed] at decoded
    | ok result =>
      obtain ⟨view, actualNext⟩ := result
      have equal : (fields view, actualNext) = (body, next) := by
        simpa [parsed] using decoded
      obtain ⟨bodyEqual, nextEqual⟩ := Prod.mk.inj equal
      refine ⟨view, ?_, bodyEqual.symm⟩
      exact nextEqual ▸ (V5.decodePrefix_view_iff cursor view actualNext).mp parsed
  · rintro ⟨view, source, rfl⟩
    simp [decodePrefix, (V5.decodePrefix_view_iff cursor view next).mpr source]

theorem decodeExact_iff (cursor : Cursor) (body : Body) :
    decodeExact cursor = .ok body ↔ ExactSource cursor body := by
  constructor
  · intro decoded
    unfold decodeExact at decoded
    cases parsed : V5.decodeExact cursor with
    | error error => simp [parsed] at decoded
    | ok view =>
      have equal : fields view = body := by simpa [parsed] using decoded
      exact ⟨view, (V5.decodeExact_view_iff cursor view).mp parsed, equal.symm⟩
  · rintro ⟨view, source, rfl⟩
    simp [decodeExact, (V5.decodeExact_view_iff cursor view).mpr source]

theorem decodeExact_refines_prefix {cursor : Cursor} {body : Body}
    (exact : decodeExact cursor = .ok body) :
    decodePrefix cursor = .ok (body, { cursor with position := cursor.limit }) := by
  obtain ⟨view, source, fieldsEqual⟩ := (decodeExact_iff cursor body).mp exact
  exact (decodePrefix_iff cursor body { cursor with position := cursor.limit }).mpr
    ⟨view, source, fieldsEqual⟩

theorem exact_source_slice {cursor : Cursor} {body : Body} (source : ExactSource cursor body) :
    body.span.extract body.bytes = cursor.bytes.extract cursor.position cursor.limit ∧
      body.size = cursor.limit - cursor.position := by
  obtain ⟨view, wire, rfl⟩ := source
  constructor
  · change view.cursor.bytes.extract view.span.start view.span.stop =
      cursor.bytes.extract cursor.position cursor.limit
    rw [wire.cursor_eq, wire.start_eq, wire.stop_eq]
  · change view.span.length = cursor.limit - cursor.position
    unfold Span.length
    rw [wire.start_eq, wire.stop_eq]

theorem sourceAt_scope_slice {scope : Scope} {view : V5.View} {body : Body}
    (source : SourceAt scope view body) :
    scope.extract = body.bytes.extract body.span.start body.span.stop := by
  obtain ⟨bytes, start, stop⟩ := source.1
  unfold Scope.extract
  rw [bytes, start, stop]

theorem fields_scalars (view : V5.View) :
    (fields view).version = view.version ∧ (fields view).groupId = view.groupId ∧
      (fields view).branchId = view.branchId ∧ (fields view).lockTime = view.lockTime ∧
        (fields view).expiryHeight = view.expiryHeight ∧ (fields view).inputs = view.inputs ∧
          (fields view).outputs = view.outputs ∧ (fields view).sapling = view.sapling ∧
            (fields view).orchard = view.orchard := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fields_absent_regions (view : V5.View) :
    (fields view).sprout = [] ∧ (fields view).ironwood = none := ⟨rfl, rfl⟩

theorem fields_contextual_accessors (view : V5.View) :
    (fields view).transparentInputs =
      view.inputs.map (fun input =>
        { point := input.previousOutput
          sequence := input.sequence.toNat
          scriptSig := input.scriptSig.extract view.bytes }) ∧
      (fields view).transparentOutputs =
        view.outputs.map (fun output =>
          { value := output.value
            scriptPubKey := output.scriptPubKey.extract view.bytes }) ∧
        (fields view).saplingBalance =
          (match view.sapling.balance with
          | none => 0
          | some (balance, _) => balance) ∧
          (fields view).saplingSpends =
            view.sapling.anchor.map (fun (anchor, _) =>
              view.sapling.spends.map (fun spend => { anchor, nullifier := spend.nullifier })) ∧
            (fields view).saplingCommitments = view.sapling.outputs.map (·.cmu) ∧
              (fields view).orchardBundle =
                view.orchard.tail.map (fun tail =>
                  { enableSpends := OrchardFlags.enableSpends tail.flags
                    enableOutputs := OrchardFlags.enableOutputs tail.flags
                    valueBalance := tail.balance
                    anchor := tail.anchor
                    actions := view.orchard.actions.map (fun action =>
                      { nullifier := action.nullifier, commitment := action.cmx })
                    proofLength := tail.proof.length
                    enableCrossAddress := false }) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fields_word_readback {cursor next : Cursor} {view : V5.View}
    (source : V5.ViewWireSpec cursor view next) :
    (fields view).version.original.toNat = littleEndianValue cursor.bytes view.versionSpan.start 4 ∧
      (fields view).groupId.toNat = littleEndianValue cursor.bytes view.groupSpan.start 4 ∧
        (fields view).branchId.toNat = littleEndianValue cursor.bytes view.branchSpan.start 4 ∧
          (fields view).lockTime.toNat = littleEndianValue cursor.bytes view.lockSpan.start 4 ∧
            (fields view).expiryHeight.toNat =
              littleEndianValue cursor.bytes view.expirySpan.start 4 := by
  simpa [fields] using source.word_readback

theorem fields_transparent_input_at {cursor next : Cursor} {view : V5.View}
    (source : V5.ViewWireSpec cursor view next) {index : Nat}
    {input : Transparent.Wire.InputView}
    (present : (fields view).inputs[index]? = some input) :
    ∃ first last, Transparent.Wire.InputWireSpec first input last ∧
      first.bytes = cursor.bytes ∧ first.limit = cursor.limit ∧
        (⟨first.position, last.position⟩ : Span).Within view.span ∧
          input.scriptSig.ValidFor cursor.bytes ∧
            first.position ≤ input.scriptSig.start ∧ input.scriptSig.stop ≤ last.position := by
  change view.inputs[index]? = some input at present
  obtain ⟨first, last, inputWire, bytes, limit, within⟩ :=
    source.transparent_input_at present
  obtain ⟨valid, lower, upper⟩ :=
    Zcash.Transaction.Transparent.Wire.inputWireSpec_script_bounds inputWire
  rw [bytes] at valid
  exact ⟨first, last, inputWire, bytes, limit, within, valid, lower, upper⟩

theorem fields_transparent_output_at {cursor next : Cursor} {view : V5.View}
    (source : V5.ViewWireSpec cursor view next) {index : Nat}
    {output : Transparent.Wire.OutputView}
    (present : (fields view).outputs[index]? = some output) :
    ∃ first last, Transparent.Wire.OutputWireSpec first output last ∧
      first.bytes = cursor.bytes ∧ first.limit = cursor.limit ∧
        (⟨first.position, last.position⟩ : Span).Within view.span ∧
          output.scriptPubKey.ValidFor cursor.bytes ∧
            first.position ≤ output.scriptPubKey.start ∧ output.scriptPubKey.stop ≤ last.position := by
  change view.outputs[index]? = some output at present
  obtain ⟨first, last, outputWire, bytes, limit, within⟩ :=
    source.transparent_output_at present
  obtain ⟨valid, lower, upper⟩ :=
    Zcash.Transaction.Transparent.Wire.outputWireSpec_script_bounds outputWire
  rw [bytes] at valid
  exact ⟨first, last, outputWire, bytes, limit, within, valid, lower, upper⟩

theorem fields_orchard_flags (view : V5.View) :
    (fields view).orchardFlags = view.orchard.tail.map (·.flags) ∧
      (fields view).orchardEnableSpends =
        view.orchard.tail.map (fun tail => OrchardFlags.enableSpends tail.flags) ∧
        (fields view).orchardEnableOutputs =
          view.orchard.tail.map (fun tail => OrchardFlags.enableOutputs tail.flags) := by
  simp [fields, Body.orchardFlags, Body.orchardEnableSpends, Body.orchardEnableOutputs,
    Function.comp_def]

theorem fields_orchard_proof_length (view : V5.View) :
    (fields view).orchardProofLength = view.orchard.tail.map (fun tail => tail.proof.length) := rfl

private theorem sapling_source_cursor {cursor next : Cursor} {view : V5.View}
    (source : V5.ViewWireSpec cursor view next) :
    ∃ saplingStart saplingNext,
      Zcash.Pools.Sapling.WireV5.ViewWireSpec saplingStart view.sapling saplingNext ∧
        saplingStart.bytes = cursor.bytes ∧ saplingStart.limit = cursor.limit ∧
          cursor.position ≤ saplingStart.position ∧ saplingNext.position ≤ next.position := by
  obtain ⟨_, _, _, _, envelope, _, body⟩ := source
  obtain ⟨afterBranch, afterLock, afterExpiry, afterInputs, afterOutputs, afterSapling,
    branch, lock, expiry, inputs, outputs, sapling, orchard⟩ := body
  have envelopeStep := envelope.advances
  have branchStep := (V5.wordConsumes branch).advances
  have lockStep := (V5.wordConsumes lock).advances
  have expiryStep := (V5.wordConsumes expiry).advances
  have inputStep := inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum
  have outputStep := outputs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum
  have orchardStep := orchard.advances
  exact ⟨afterOutputs, afterSapling, sapling,
    outputStep.2.1.trans (inputStep.2.1.trans (expiryStep.2.1.trans
      (lockStep.2.1.trans (branchStep.2.1.trans envelopeStep.2.1)))),
    outputStep.2.2.1.trans (inputStep.2.2.1.trans (expiryStep.2.2.1.trans
      (lockStep.2.2.1.trans (branchStep.2.2.1.trans envelopeStep.2.2.1)))),
    Nat.le_trans envelopeStep.position_le
      (Nat.le_trans branchStep.position_le
        (Nat.le_trans lockStep.position_le
          (Nat.le_trans expiryStep.position_le
            (Nat.le_trans inputStep.position_le outputStep.position_le)))),
    orchardStep.position_le⟩

/-- A source-valid spend ordinal discovers, rather than trusts caller-supplied,
the proof and authorization-signature spans at that same ordinal. -/
theorem fields_sapling_spend_proof_signature {cursor next : Cursor} {view : V5.View}
    (source : V5.ViewWireSpec cursor view next) {index : Nat}
    {spend : Zcash.Pools.Sapling.WireV5.Spend.View}
    (spendAt : (fields view).sapling.spends[index]? = some spend) :
    ∃ proof signature spendStart spendNext proofStart proofNext signatureStart signatureNext,
      (fields view).sapling.spendProofs[index]? = some proof ∧
        (fields view).sapling.spendAuthSigs[index]? = some signature ∧
          Zcash.Pools.Sapling.WireV5.Spend.ViewWireSpec spendStart spend spendNext ∧
            BytesSpec Zcash.Pools.Sapling.WireV5.proofBytes proofStart proof proofNext ∧
              BytesSpec Zcash.Pools.Sapling.WireV5.spendAuthSigBytes
                signatureStart signature signatureNext ∧
                spendStart.bytes = cursor.bytes ∧ proofStart.bytes = cursor.bytes ∧
                  signatureStart.bytes = cursor.bytes ∧ spendStart.limit = cursor.limit ∧
                    proofStart.limit = cursor.limit ∧ signatureStart.limit = cursor.limit := by
  change view.sapling.spends[index]? = some spend at spendAt
  obtain ⟨saplingStart, saplingNext, saplingSource, sourceBytes, sourceLimit, _, _⟩ :=
    sapling_source_cursor source
  obtain ⟨proof, signature, spendStart, spendNext, proofStart, proofNext,
    signatureStart, signatureNext, proofAt, signatureAt, spendWire, proofWire, signatureWire,
    spendBytes, proofBytes, signatureBytes, spendLimit, proofLimit, signatureLimit⟩ :=
      saplingSource.spend_proof_signature_association spendAt
  have associated :
      ∃ proof signature spendStart spendNext proofStart proofNext signatureStart signatureNext,
        view.sapling.spendProofs[index]? = some proof ∧
          view.sapling.spendAuthSigs[index]? = some signature ∧
            Zcash.Pools.Sapling.WireV5.Spend.ViewWireSpec spendStart spend spendNext ∧
              BytesSpec Zcash.Pools.Sapling.WireV5.proofBytes proofStart proof proofNext ∧
                BytesSpec Zcash.Pools.Sapling.WireV5.spendAuthSigBytes
                  signatureStart signature signatureNext ∧
                  spendStart.bytes = cursor.bytes ∧ proofStart.bytes = cursor.bytes ∧
                    signatureStart.bytes = cursor.bytes ∧ spendStart.limit = cursor.limit ∧
                      proofStart.limit = cursor.limit ∧ signatureStart.limit = cursor.limit :=
    ⟨proof, signature, spendStart, spendNext, proofStart, proofNext, signatureStart,
      signatureNext, proofAt, signatureAt, spendWire, proofWire, signatureWire,
      spendBytes.trans sourceBytes, proofBytes.trans sourceBytes, signatureBytes.trans sourceBytes,
      spendLimit.trans sourceLimit, proofLimit.trans sourceLimit, signatureLimit.trans sourceLimit⟩
  simpa [fields] using associated

/-- The source-selected Sapling authorization signature stays within the
selected V5 transaction as well as within its original backing cursor. -/
theorem fields_sapling_spend_authorization_source {cursor next : Cursor} {view : V5.View}
    {index : Nat} {spend : Zcash.Pools.Sapling.WireV5.Spend.View} {signature : Span}
    (source : V5.ViewWireSpec cursor view next)
    (spendAt : (fields view).sapling.spends[index]? = some spend)
    (signatureAt : (fields view).sapling.spendAuthSigs[index]? = some signature) :
    ∃ first last,
      BytesSpec Zcash.Pools.Sapling.WireV5.spendAuthSigBytes first signature last ∧
        first.bytes = cursor.bytes ∧ first.limit = cursor.limit ∧
          (⟨first.position, last.position⟩ : Span).Within view.span := by
  change view.sapling.spends[index]? = some spend at spendAt
  change view.sapling.spendAuthSigs[index]? = some signature at signatureAt
  obtain ⟨saplingStart, saplingNext, saplingSource, sourceBytes, sourceLimit,
    saplingLower, saplingUpper⟩ := sapling_source_cursor source
  have viewStart := source.start_eq
  have viewStop := source.stop_eq
  rcases saplingSource with ⟨_, _, afterSpends, afterOutputs, spends, outputs, tails⟩
  cases hSpends : view.sapling.spends with
  | nil => simp [hSpends] at spendAt
  | cons first rest =>
    have spendsNonempty : view.sapling.spends ≠ [] := by simp [hSpends]
    simp only [hSpends] at tails
    unfold Zcash.Pools.Sapling.WireV5.ActiveTailWireSpec at tails
    rcases tails with ⟨balance, balanceSpan, afterBalance, balanceAt, balanceWire,
      balanceStart, balanceStop, body⟩
    rw [ite_eq_right spendsNonempty] at body
    rcases body with ⟨anchor, anchorSpan, afterAnchor, anchorAt, anchorWire,
      anchorStart, anchorStop, authorizations⟩
    rcases authorizations with ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
      proofLength, proofSteps, signatureLength, signatureSteps, outputLength, outputSteps,
      binding, bindingAt, bindingWire⟩
    obtain ⟨signatureStart, signatureNext, signatureWire, signatureBytes, signatureLimit,
      signatureLower, signatureUpper⟩ :=
      signatureSteps.at_index (fun source => source.1.advances) signatureAt
    have spendAdvance := spends.advances Zcash.Pools.Sapling.WireV5.Spend.elementMinimum
    have outputAdvance := outputs.advances Zcash.Pools.Sapling.WireV5.Output.elementMinimum
    have proofView := Zcash.Encoding.Fields.steps_preserve_view
      (fun source => source.1.advances) proofSteps
    have outputProofView := Zcash.Encoding.Fields.steps_preserve_view
      (fun source => source.1.advances) outputSteps
    obtain ⟨anchorRaw, anchorSpec, anchorValue⟩ := anchorWire
    have anchorAdvance := anchorSpec.1.advances
    have within : (⟨signatureStart.position, signatureNext.position⟩ : Span).Within view.span := by
      change view.span.start ≤ signatureStart.position ∧ signatureNext.position ≤ view.span.stop
      rw [viewStart, viewStop]
      exact ⟨Nat.le_trans saplingLower
        (Nat.le_trans spendAdvance.position_le
          (Nat.le_trans outputAdvance.position_le
            (Nat.le_trans balanceWire.1.advances.position_le
              (Nat.le_trans anchorAdvance.position_le
                (Nat.le_trans proofView.2.2 signatureLower))))),
        Nat.le_trans signatureUpper
          (Nat.le_trans outputProofView.2.2
            (Nat.le_trans bindingWire.1.advances.position_le saplingUpper))⟩
    exact ⟨signatureStart, signatureNext, signatureWire,
      signatureBytes.trans (proofView.1.trans (anchorSpec.1.bytes_eq.trans
        (balanceWire.1.bytes_eq.trans (outputAdvance.2.1.trans
          (spendAdvance.2.1.trans sourceBytes))))),
      signatureLimit.trans (proofView.2.1.trans (anchorSpec.1.limit_eq.trans
        (balanceWire.1.limit_eq.trans (outputAdvance.2.2.1.trans
          (spendAdvance.2.2.1.trans sourceLimit))))),
      within⟩

/-- A nonempty Sapling bundle's binding signature is its final fixed-width
source field, not a separately supplied byte claim. -/
theorem fields_sapling_binding_signature {cursor next : Cursor} {view : V5.View}
    {signature : Span} (source : V5.ViewWireSpec cursor view next)
    (active : (fields view).sapling.spends ≠ [] ∨ (fields view).sapling.outputs ≠ [])
    (binding : (fields view).sapling.bindingSig = some signature) :
    ∃ first last, BytesSpec Zcash.Pools.Sapling.WireV5.bindingSigBytes first signature last ∧
      first.bytes = cursor.bytes ∧ first.limit = cursor.limit := by
  obtain ⟨saplingStart, saplingNext, saplingSource, sourceBytes, sourceLimit, _, _⟩ :=
    sapling_source_cursor source
  change view.sapling.spends ≠ [] ∨ view.sapling.outputs ≠ [] at active
  change view.sapling.bindingSig = some signature at binding
  have sourceAdvance := saplingSource.consumes
  rcases saplingSource with ⟨_, _, _, _, spends, outputs, tails⟩
  cases hSpends : view.sapling.spends with
  | nil =>
    cases hOutputs : view.sapling.outputs with
    | nil => simp [hSpends, hOutputs] at active
    | cons output outputs =>
      simp only [hSpends, hOutputs] at tails
      rcases tails with ⟨balance, balanceSpan, afterBalance, balanceAt, balanceWire,
        balanceStart, balanceStop, body⟩
      rw [ite_eq_left hSpends] at body
      rcases body with ⟨anchorNone, authorizations⟩
      rcases authorizations with ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
        proofLength, proofSteps, signatureLength, signatureSteps, outputLength, outputSteps,
        selected, selectedAt, selectedWire⟩
      have selectedEq : selected = signature := Option.some.inj (selectedAt.symm.trans binding)
      subst selected
      exact ⟨afterOutputProofs, saplingNext, selectedWire,
        selectedWire.1.bytes_eq.symm.trans (sourceAdvance.bytes_eq.trans sourceBytes),
        selectedWire.1.limit_eq.symm.trans (sourceAdvance.limit_eq.trans sourceLimit)⟩
  | cons spend spendTail =>
    cases hOutputs : view.sapling.outputs with
    | nil =>
      simp only [hSpends, hOutputs] at tails
      have nonempty : view.sapling.spends ≠ [] := by simp [hSpends]
      rcases tails with ⟨balance, balanceSpan, afterBalance, balanceAt, balanceWire,
        balanceStart, balanceStop, body⟩
      rw [ite_eq_right nonempty] at body
      rcases body with ⟨anchor, anchorSpan, afterAnchor, anchorAt, anchorWire,
        anchorStart, anchorStop, authorizations⟩
      rcases authorizations with ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
        proofLength, proofSteps, signatureLength, signatureSteps, outputLength, outputSteps,
        selected, selectedAt, selectedWire⟩
      have selectedEq : selected = signature := Option.some.inj (selectedAt.symm.trans binding)
      subst selected
      exact ⟨afterOutputProofs, saplingNext, selectedWire,
        selectedWire.1.bytes_eq.symm.trans (sourceAdvance.bytes_eq.trans sourceBytes),
        selectedWire.1.limit_eq.symm.trans (sourceAdvance.limit_eq.trans sourceLimit)⟩
    | cons output outputs =>
      simp only [hSpends, hOutputs] at tails
      have nonempty : view.sapling.spends ≠ [] := by simp [hSpends]
      rcases tails with ⟨balance, balanceSpan, afterBalance, balanceAt, balanceWire,
        balanceStart, balanceStop, body⟩
      rw [ite_eq_right nonempty] at body
      rcases body with ⟨anchor, anchorSpan, afterAnchor, anchorAt, anchorWire,
        anchorStart, anchorStop, authorizations⟩
      rcases authorizations with ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
        proofLength, proofSteps, signatureLength, signatureSteps, outputLength, outputSteps,
        selected, selectedAt, selectedWire⟩
      have selectedEq : selected = signature := Option.some.inj (selectedAt.symm.trans binding)
      subst selected
      exact ⟨afterOutputProofs, saplingNext, selectedWire,
        selectedWire.1.bytes_eq.symm.trans (sourceAdvance.bytes_eq.trans sourceBytes),
        selectedWire.1.limit_eq.symm.trans (sourceAdvance.limit_eq.trans sourceLimit)⟩

/-- A selected Sapling binding signature has both its exact source field and
its selected-transaction interval, including output-only bundles. -/
theorem fields_sapling_binding_signature_source {cursor next : Cursor} {view : V5.View}
    {signature : Span} (source : V5.ViewWireSpec cursor view next)
    (active : (fields view).sapling.spends ≠ [] ∨ (fields view).sapling.outputs ≠ [])
    (binding : (fields view).sapling.bindingSig = some signature) :
    ∃ first last, BytesSpec Zcash.Pools.Sapling.WireV5.bindingSigBytes first signature last ∧
      first.bytes = cursor.bytes ∧ first.limit = cursor.limit ∧
        (⟨first.position, last.position⟩ : Span).Within view.span := by
  obtain ⟨first, last, sourceField, sourceBytes, sourceLimit⟩ :=
    fields_sapling_binding_signature source active binding
  change view.sapling.spends ≠ [] ∨ view.sapling.outputs ≠ [] at active
  change view.sapling.bindingSig = some signature at binding
  obtain ⟨saplingStart, saplingNext, saplingSource, saplingBytes, saplingLimit,
    saplingLower, saplingUpper⟩ := sapling_source_cursor source
  have viewStart := source.start_eq
  have viewStop := source.stop_eq
  rcases saplingSource with ⟨_, _, afterSpends, afterOutputs, spends, outputs, tails⟩
  cases hSpends : view.sapling.spends with
  | nil =>
    cases hOutputs : view.sapling.outputs with
    | nil => simp [hSpends, hOutputs] at active
    | cons output outputTail =>
      simp only [hSpends, hOutputs] at tails
      rcases tails with ⟨balance, balanceSpan, afterBalance, balanceAt, balanceWire,
        balanceStart, balanceStop, body⟩
      rw [ite_eq_left hSpends] at body
      rcases body with ⟨anchorNone, authorizations⟩
      rcases authorizations with ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
        proofLength, proofSteps, signatureLength, signatureSteps, outputLength, outputSteps,
        selected, selectedAt, selectedWire⟩
      have selectedEq : selected = signature := Option.some.inj (selectedAt.symm.trans binding)
      subst selected
      have spendAdvance := spends.advances Zcash.Pools.Sapling.WireV5.Spend.elementMinimum
      have outputAdvance := outputs.advances Zcash.Pools.Sapling.WireV5.Output.elementMinimum
      have proofView := Zcash.Encoding.Fields.steps_preserve_view
        (fun source => source.1.advances) proofSteps
      have signatureView := Zcash.Encoding.Fields.steps_preserve_view
        (fun source => source.1.advances) signatureSteps
      have outputProofView := Zcash.Encoding.Fields.steps_preserve_view
        (fun source => source.1.advances) outputSteps
      have within : signature.Within view.span := by
        constructor
        · rw [selectedWire.2.1, viewStart]
          exact Nat.le_trans saplingLower
            (Nat.le_trans spendAdvance.position_le
              (Nat.le_trans outputAdvance.position_le
                (Nat.le_trans balanceWire.1.advances.position_le
                  (Nat.le_trans proofView.2.2
                    (Nat.le_trans signatureView.2.2 outputProofView.2.2)))))
        · rw [selectedWire.2.2, viewStop]
          exact saplingUpper
      refine ⟨first, last, sourceField, sourceBytes, sourceLimit, ?_⟩
      change view.span.start ≤ first.position ∧ last.position ≤ view.span.stop
      rw [← sourceField.2.1, ← sourceField.2.2]
      exact within
  | cons spend spendTail =>
    cases hOutputs : view.sapling.outputs with
    | nil =>
      simp only [hSpends, hOutputs] at tails
      have nonempty : view.sapling.spends ≠ [] := by simp [hSpends]
      rcases tails with ⟨balance, balanceSpan, afterBalance, balanceAt, balanceWire,
        balanceStart, balanceStop, body⟩
      rw [ite_eq_right nonempty] at body
      rcases body with ⟨anchor, anchorSpan, afterAnchor, anchorAt, anchorWire,
        anchorStart, anchorStop, authorizations⟩
      rcases authorizations with ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
        proofLength, proofSteps, signatureLength, signatureSteps, outputLength, outputSteps,
        selected, selectedAt, selectedWire⟩
      have selectedEq : selected = signature := Option.some.inj (selectedAt.symm.trans binding)
      subst selected
      have spendAdvance := spends.advances Zcash.Pools.Sapling.WireV5.Spend.elementMinimum
      have outputAdvance := outputs.advances Zcash.Pools.Sapling.WireV5.Output.elementMinimum
      have proofView := Zcash.Encoding.Fields.steps_preserve_view
        (fun source => source.1.advances) proofSteps
      have signatureView := Zcash.Encoding.Fields.steps_preserve_view
        (fun source => source.1.advances) signatureSteps
      have outputProofView := Zcash.Encoding.Fields.steps_preserve_view
        (fun source => source.1.advances) outputSteps
      obtain ⟨anchorRaw, anchorSpec, anchorValue⟩ := anchorWire
      have anchorAdvance := anchorSpec.1.advances
      have within : signature.Within view.span := by
        constructor
        · rw [selectedWire.2.1, viewStart]
          exact Nat.le_trans saplingLower
            (Nat.le_trans spendAdvance.position_le
              (Nat.le_trans outputAdvance.position_le
                (Nat.le_trans balanceWire.1.advances.position_le
                  (Nat.le_trans anchorAdvance.position_le
                    (Nat.le_trans proofView.2.2
                      (Nat.le_trans signatureView.2.2 outputProofView.2.2))))))
        · rw [selectedWire.2.2, viewStop]
          exact saplingUpper
      refine ⟨first, last, sourceField, sourceBytes, sourceLimit, ?_⟩
      change view.span.start ≤ first.position ∧ last.position ≤ view.span.stop
      rw [← sourceField.2.1, ← sourceField.2.2]
      exact within
    | cons output outputTail =>
      simp only [hSpends, hOutputs] at tails
      have nonempty : view.sapling.spends ≠ [] := by simp [hSpends]
      rcases tails with ⟨balance, balanceSpan, afterBalance, balanceAt, balanceWire,
        balanceStart, balanceStop, body⟩
      rw [ite_eq_right nonempty] at body
      rcases body with ⟨anchor, anchorSpan, afterAnchor, anchorAt, anchorWire,
        anchorStart, anchorStop, authorizations⟩
      rcases authorizations with ⟨afterSpendProofs, afterSpendAuthSigs, afterOutputProofs,
        proofLength, proofSteps, signatureLength, signatureSteps, outputLength, outputSteps,
        selected, selectedAt, selectedWire⟩
      have selectedEq : selected = signature := Option.some.inj (selectedAt.symm.trans binding)
      subst selected
      have spendAdvance := spends.advances Zcash.Pools.Sapling.WireV5.Spend.elementMinimum
      have outputAdvance := outputs.advances Zcash.Pools.Sapling.WireV5.Output.elementMinimum
      have proofView := Zcash.Encoding.Fields.steps_preserve_view
        (fun source => source.1.advances) proofSteps
      have signatureView := Zcash.Encoding.Fields.steps_preserve_view
        (fun source => source.1.advances) signatureSteps
      have outputProofView := Zcash.Encoding.Fields.steps_preserve_view
        (fun source => source.1.advances) outputSteps
      obtain ⟨anchorRaw, anchorSpec, anchorValue⟩ := anchorWire
      have anchorAdvance := anchorSpec.1.advances
      have within : signature.Within view.span := by
        constructor
        · rw [selectedWire.2.1, viewStart]
          exact Nat.le_trans saplingLower
            (Nat.le_trans spendAdvance.position_le
              (Nat.le_trans outputAdvance.position_le
                (Nat.le_trans balanceWire.1.advances.position_le
                  (Nat.le_trans anchorAdvance.position_le
                    (Nat.le_trans proofView.2.2
                      (Nat.le_trans signatureView.2.2 outputProofView.2.2))))))
        · rw [selectedWire.2.2, viewStop]
          exact saplingUpper
      refine ⟨first, last, sourceField, sourceBytes, sourceLimit, ?_⟩
      change view.span.start ≤ first.position ∧ last.position ≤ view.span.stop
      rw [← sourceField.2.1, ← sourceField.2.2]
      exact within

/-- Every valid spend ordinal names the physical shared anchor retained by the
pool source; no independent per-spend anchor is invented. -/
theorem fields_sapling_shared_anchor {cursor next : Cursor} {view : V5.View}
    (source : V5.ViewWireSpec cursor view next) {index : Nat}
    {spend : Zcash.Pools.Sapling.WireV5.Spend.View}
    (spendAt : (fields view).sapling.spends[index]? = some spend) :
    ∃ anchor anchorSpan anchorStart anchorNext,
      (fields view).sapling.anchor = some (anchor, anchorSpan) ∧
        (fields view).sapling.spendAnchor index = some (anchor, anchorSpan) ∧
          Hash32WireSpec anchorStart anchor anchorNext ∧
            anchorStart.bytes = cursor.bytes ∧ anchorStart.limit = cursor.limit ∧
              anchorSpan.start = anchorStart.position ∧ anchorSpan.stop = anchorNext.position := by
  change view.sapling.spends[index]? = some spend at spendAt
  obtain ⟨saplingStart, saplingNext, saplingSource, sourceBytes, sourceLimit, _, _⟩ :=
    sapling_source_cursor source
  obtain ⟨anchor, anchorSpan, anchorStart, anchorNext, anchorAt, spendAnchorAt, anchorWire,
    anchorBytes, anchorLimit, _, _, anchorStartEq, anchorStopEq⟩ :=
      saplingSource.spend_shared_anchor spendAt
  have associated :
      ∃ anchor anchorSpan anchorStart anchorNext,
        view.sapling.anchor = some (anchor, anchorSpan) ∧
          view.sapling.spendAnchor index = some (anchor, anchorSpan) ∧
            Hash32WireSpec anchorStart anchor anchorNext ∧
              anchorStart.bytes = cursor.bytes ∧ anchorStart.limit = cursor.limit ∧
                anchorSpan.start = anchorStart.position ∧ anchorSpan.stop = anchorNext.position :=
    ⟨anchor, anchorSpan, anchorStart, anchorNext, anchorAt, spendAnchorAt, anchorWire,
      anchorBytes.trans sourceBytes, anchorLimit.trans sourceLimit, anchorStartEq, anchorStopEq⟩
  simpa [fields] using associated

/-- A source-valid output ordinal likewise discovers its same-index serialized
proof without accepting a separate proof-coordinate claim. -/
theorem fields_sapling_output_proof {cursor next : Cursor} {view : V5.View}
    (source : V5.ViewWireSpec cursor view next) {index : Nat}
    {output : Zcash.Pools.Sapling.WireV5.Output.View}
    (outputAt : (fields view).sapling.outputs[index]? = some output) :
    ∃ proof outputStart outputNext proofStart proofNext,
      (fields view).sapling.outputProofs[index]? = some proof ∧
        Zcash.Pools.Sapling.WireV5.Output.ViewWireSpec outputStart output outputNext ∧
          BytesSpec Zcash.Pools.Sapling.WireV5.proofBytes proofStart proof proofNext ∧
            outputStart.bytes = cursor.bytes ∧ proofStart.bytes = cursor.bytes ∧
              outputStart.limit = cursor.limit ∧ proofStart.limit = cursor.limit := by
  change view.sapling.outputs[index]? = some output at outputAt
  obtain ⟨saplingStart, saplingNext, saplingSource, sourceBytes, sourceLimit, _, _⟩ :=
    sapling_source_cursor source
  obtain ⟨proof, outputStart, outputNext, proofStart, proofNext, proofAt, outputWire, proofWire,
    outputBytes, proofBytes, outputLimit, proofLimit⟩ :=
      saplingSource.output_proof_association outputAt
  have associated :
      ∃ proof outputStart outputNext proofStart proofNext,
        view.sapling.outputProofs[index]? = some proof ∧
          Zcash.Pools.Sapling.WireV5.Output.ViewWireSpec outputStart output outputNext ∧
            BytesSpec Zcash.Pools.Sapling.WireV5.proofBytes proofStart proof proofNext ∧
              outputStart.bytes = cursor.bytes ∧ proofStart.bytes = cursor.bytes ∧
                outputStart.limit = cursor.limit ∧ proofStart.limit = cursor.limit :=
    ⟨proof, outputStart, outputNext, proofStart, proofNext, proofAt, outputWire, proofWire,
      outputBytes.trans sourceBytes, proofBytes.trans sourceBytes,
      outputLimit.trans sourceLimit, proofLimit.trans sourceLimit⟩
  simpa [fields] using associated

theorem fields_sapling_anchor_none_iff_spends_nil {cursor next : Cursor} {view : V5.View}
    (source : V5.ViewWireSpec cursor view next) :
    (fields view).sapling.anchor = none ↔ (fields view).sapling.spends = [] := by
  obtain ⟨_, _, saplingSource, _, _, _, _⟩ := sapling_source_cursor source
  simpa [fields] using saplingSource.anchor_none_iff_spends_nil

private theorem orchard_tail_of_source {cursor next : Cursor} {view : V5.View}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (source : V5.ViewWireSpec cursor view next)
    (present : (fields view).orchard.tail = some tail) :
    ∃ afterActions, Zcash.Pools.Orchard.WireV5.Tail.ViewWireSpec
      view.orchard.actions.length afterActions tail next := by
  change view.orchard.tail = some tail at present
  obtain ⟨_, _, _, _, _, _, body⟩ := source
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, orchard⟩ := body
  obtain ⟨_, _, afterActions, _, tailSpec⟩ := orchard
  cases actions : view.orchard.actions with
  | nil => simp [actions, present] at tailSpec
  | cons action actions =>
    exact ⟨afterActions, by simpa [actions, present] using tailSpec⟩

theorem fields_orchard_action_at {cursor next : Cursor} {view : V5.View}
    (source : V5.ViewWireSpec cursor view next) {index : Nat}
    {action : Zcash.Pools.Orchard.WireV5.Action.View}
    (present : (fields view).orchard.actions[index]? = some action) :
    ∃ first last, Zcash.Pools.Orchard.WireV5.Action.ViewWireSpec first action last ∧
      first.bytes = cursor.bytes ∧ first.limit = cursor.limit := by
  change view.orchard.actions[index]? = some action at present
  obtain ⟨_, _, _, afterEnvelope, envelope, _, body⟩ := source
  obtain ⟨afterBranch, afterLock, afterExpiry, afterInputs, afterOutputs, afterSapling,
    branch, lock, expiry, inputs, outputs, sapling, orchard⟩ := body
  obtain ⟨_, _, _, actions, _⟩ := orchard
  obtain ⟨first, last, actionWire, actionBytes, actionLimit, _, _⟩ :=
    actions.at_index Zcash.Pools.Orchard.WireV5.Action.elementMinimum present
  have envelopeStep := envelope.advances
  have branchStep := (V5.wordConsumes branch).advances
  have lockStep := (V5.wordConsumes lock).advances
  have expiryStep := (V5.wordConsumes expiry).advances
  have inputStep := inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum
  have outputStep := outputs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum
  have saplingStep := sapling.advances
  exact ⟨first, last, actionWire,
    actionBytes.trans (saplingStep.2.1.trans (outputStep.2.1.trans
      (inputStep.2.1.trans (expiryStep.2.1.trans (lockStep.2.1.trans
        (branchStep.2.1.trans envelopeStep.2.1)))))),
    actionLimit.trans (saplingStep.2.2.1.trans (outputStep.2.2.1.trans
      (inputStep.2.2.1.trans (expiryStep.2.2.1.trans (lockStep.2.2.1.trans
        (branchStep.2.2.1.trans envelopeStep.2.2.1))))))⟩

theorem fields_orchard_action_signature_at {cursor next : Cursor} {view : V5.View}
    (source : V5.ViewWireSpec cursor view next) {index : Nat}
    {action : Zcash.Pools.Orchard.WireV5.Action.View}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View} {signature : Span}
    (actionAt : (fields view).orchard.actions[index]? = some action)
    (tailPresent : (fields view).orchard.tail = some tail)
    (signatureAt : tail.actionSigs[index]? = some signature) :
    ∃ actionFirst actionLast afterActions signatureFirst signatureLast,
      Zcash.Pools.Orchard.WireV5.Action.ViewWireSpec actionFirst action actionLast ∧
        Zcash.Pools.Orchard.WireV5.Tail.ViewWireSpec
          view.orchard.actions.length afterActions tail next ∧
          BytesSpec Zcash.Pools.Orchard.WireV5.Tail.actionSigBytes
            signatureFirst signature signatureLast := by
  obtain ⟨actionFirst, actionLast, actionWire, _, _⟩ :=
    fields_orchard_action_at source actionAt
  obtain ⟨afterActions, tailWire⟩ := orchard_tail_of_source source tailPresent
  obtain ⟨signatureFirst, signatureLast, signatureWire, _, _, _, _⟩ :=
    tailWire.actionSig_at_index signatureAt
  exact ⟨actionFirst, actionLast, afterActions, signatureFirst, signatureLast,
    actionWire, tailWire, signatureWire⟩

private theorem orchard_source_cursor {cursor next : Cursor} {view : V5.View}
    (source : V5.ViewWireSpec cursor view next) :
    ∃ orchardStart, Zcash.Pools.Orchard.WireV5.ViewWireSpec orchardStart view.orchard next ∧
      orchardStart.bytes = cursor.bytes ∧ orchardStart.limit = cursor.limit ∧
        cursor.position ≤ orchardStart.position := by
  obtain ⟨_, _, _, afterEnvelope, envelope, _, body⟩ := source
  obtain ⟨afterBranch, afterLock, afterExpiry, afterInputs, afterOutputs, afterSapling,
    branch, lock, expiry, inputs, outputs, sapling, orchard⟩ := body
  have envelopeStep := envelope.advances
  have branchStep := (V5.wordConsumes branch).advances
  have lockStep := (V5.wordConsumes lock).advances
  have expiryStep := (V5.wordConsumes expiry).advances
  have inputStep := inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum
  have outputStep := outputs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum
  have saplingStep := sapling.advances
  exact ⟨afterSapling, orchard,
    saplingStep.2.1.trans (outputStep.2.1.trans
      (inputStep.2.1.trans (expiryStep.2.1.trans (lockStep.2.1.trans
        (branchStep.2.1.trans envelopeStep.2.1))))),
    saplingStep.2.2.1.trans (outputStep.2.2.1.trans
      (inputStep.2.2.1.trans (expiryStep.2.2.1.trans (lockStep.2.2.1.trans
        (branchStep.2.2.1.trans envelopeStep.2.2.1))))),
    Nat.le_trans envelopeStep.position_le
      (Nat.le_trans branchStep.position_le
        (Nat.le_trans lockStep.position_le
          (Nat.le_trans expiryStep.position_le
            (Nat.le_trans inputStep.position_le
              (Nat.le_trans outputStep.position_le saplingStep.position_le)))))⟩


/-- A present Orchard tail's binding signature is its final fixed-width source
field, attached to the original transaction cursor. -/
theorem fields_orchard_binding_signature {cursor next : Cursor} {view : V5.View}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (source : V5.ViewWireSpec cursor view next)
    (present : (fields view).orchard.tail = some tail) :
    ∃ first last,
      BytesSpec Zcash.Pools.Orchard.WireV5.Tail.bindingSigBytes first tail.bindingSig last ∧
        first.bytes = cursor.bytes ∧ first.limit = cursor.limit := by
  obtain ⟨orchardStart, orchardSource, sourceBytes, sourceLimit, sourceLower⟩ :=
    orchard_source_cursor source
  have sourceAdvance := orchardSource.advances
  obtain ⟨afterActions, tailSource⟩ := orchard_tail_of_source source present
  rcases tailSource with ⟨_, _, _, _, _, _, _, afterActionSigs, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, binding⟩
  exact ⟨afterActionSigs, next, binding,
    binding.1.bytes_eq.symm.trans (sourceAdvance.2.1.trans sourceBytes),
    binding.1.limit_eq.symm.trans (sourceAdvance.2.2.1.trans sourceLimit)⟩

/-- A present Orchard binding signature carries its exact source field and
stays inside the selected V5 transaction interval. -/
theorem fields_orchard_binding_signature_source {cursor next : Cursor} {view : V5.View}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (source : V5.ViewWireSpec cursor view next)
    (present : (fields view).orchard.tail = some tail) :
    ∃ first last,
      BytesSpec Zcash.Pools.Orchard.WireV5.Tail.bindingSigBytes first tail.bindingSig last ∧
        first.bytes = cursor.bytes ∧ first.limit = cursor.limit ∧
          (⟨first.position, last.position⟩ : Span).Within view.span := by
  obtain ⟨first, last, sourceField, sourceBytes, sourceLimit⟩ :=
    fields_orchard_binding_signature source present
  change view.orchard.tail = some tail at present
  obtain ⟨orchardStart, orchardSource, orchardBytes, orchardLimit, orchardLower⟩ :=
    orchard_source_cursor source
  have viewStart := source.start_eq
  have viewStop := source.stop_eq
  rcases orchardSource with ⟨_, _, afterActions, actions, tailSource⟩
  cases hActions : view.orchard.actions with
  | nil => simp [hActions, present] at tailSource
  | cons action actionTail =>
    have tailWire : Zcash.Pools.Orchard.WireV5.Tail.ViewWireSpec
        view.orchard.actions.length afterActions tail next := by
      simpa [hActions, present] using tailSource
    rcases tailWire with ⟨_, _, afterFlags, afterBalance, afterAnchor, afterProofLength, afterProof,
      afterActionSigs, flags, flagsStart, flagsStop, balance, balanceStart, balanceStop, anchor,
      anchorStart, anchorStop, proofLength, lengthStart, lengthStop, proof, signatures, binding⟩
    obtain ⟨rawFlags, flagsWire, flagsValue⟩ := flags
    obtain ⟨rawAnchor, anchorWire, anchorValue⟩ := anchor
    have beforeSignatures := Cursor.Consumes.trans
      (Cursor.Consumes.trans
        (Cursor.Consumes.trans
          (Cursor.Consumes.trans flagsWire.1 balance.1) anchorWire.1) proofLength.consumes)
        proof.1
    have signatureView := Zcash.Encoding.Fields.steps_preserve_view
      Zcash.Pools.Orchard.WireV5.Tail.actionSigMinimum signatures
    have actionAdvance := actions.advances Zcash.Pools.Orchard.WireV5.Action.elementMinimum
    have within : tail.bindingSig.Within view.span := by
      constructor
      · rw [binding.2.1, viewStart]
        exact Nat.le_trans orchardLower
          (Nat.le_trans actionAdvance.position_le
            (Nat.le_trans beforeSignatures.advances.position_le signatureView.2.2))
      · rw [binding.2.2, viewStop]
        exact Nat.le_refl _
    refine ⟨first, last, sourceField, sourceBytes, sourceLimit, ?_⟩
    change view.span.start ≤ first.position ∧ last.position ≤ view.span.stop
    rw [← sourceField.2.1, ← sourceField.2.2]
    exact within
/-- A source-valid Orchard action ordinal discovers its present tail and
same-index authorization signature without trusting either lookup from a caller. -/
theorem fields_orchard_action_signature_association {cursor next : Cursor} {view : V5.View}
    (source : V5.ViewWireSpec cursor view next) {index : Nat}
    {action : Zcash.Pools.Orchard.WireV5.Action.View}
    (actionAt : (fields view).orchard.actions[index]? = some action) :
    ∃ tail signature actionFirst actionLast afterActions signatureFirst signatureLast,
      (fields view).orchard.tail = some tail ∧
        tail.actionSigs[index]? = some signature ∧
          Zcash.Pools.Orchard.WireV5.Action.ViewWireSpec actionFirst action actionLast ∧
            Zcash.Pools.Orchard.WireV5.Tail.ViewWireSpec
              (fields view).orchard.actions.length afterActions tail next ∧
              BytesSpec Zcash.Pools.Orchard.WireV5.Tail.actionSigBytes
                signatureFirst signature signatureLast ∧
                actionFirst.bytes = cursor.bytes ∧ signatureFirst.bytes = cursor.bytes ∧
                  actionFirst.limit = cursor.limit ∧ signatureFirst.limit = cursor.limit ∧
                    cursor.position ≤ actionFirst.position ∧
                      actionLast.position ≤ signatureFirst.position ∧
                        signatureLast.position ≤ next.position := by
  change view.orchard.actions[index]? = some action at actionAt
  obtain ⟨orchardStart, orchardSource, orchardBytes, orchardLimit, orchardLower⟩ :=
    orchard_source_cursor source
  obtain ⟨tail, signature, actionFirst, actionLast, afterActions, signatureFirst, signatureLast,
    tailPresent, signatureAt, actionWire, tailWire, signatureWire, actionBytes, signatureBytes,
    actionLimit, signatureLimit, actionLower, actionBeforeSignature, signatureUpper⟩ :=
      orchardSource.action_signature_association actionAt
  exact ⟨tail, signature, actionFirst, actionLast, afterActions, signatureFirst, signatureLast,
    by simpa [fields] using tailPresent, signatureAt, actionWire, by simpa [fields] using tailWire,
    signatureWire, actionBytes.trans orchardBytes, signatureBytes.trans orchardBytes,
    actionLimit.trans orchardLimit, signatureLimit.trans orchardLimit,
    Nat.le_trans orchardLower actionLower, actionBeforeSignature, signatureUpper⟩

theorem fields_orchard_proof_extent_and_length {cursor next : Cursor} {view : V5.View}
    (source : V5.ViewWireSpec cursor view next)
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (present : (fields view).orchard.tail = some tail) :
    ∃ afterActions afterAnchor afterProofLength,
      Zcash.Pools.Orchard.WireV5.Tail.ViewWireSpec
        view.orchard.actions.length afterActions tail next ∧
        afterActions.position ≤ tail.proof.start ∧ tail.proof.stop ≤ next.position ∧
          CompactSize64Spec afterAnchor tail.proof.length afterProofLength ∧
            tail.proofLengthSpan.start = afterAnchor.position ∧
              tail.proofLengthSpan.stop = afterProofLength.position := by
  obtain ⟨afterActions, tailWire⟩ := orchard_tail_of_source source present
  obtain ⟨lower, upper⟩ := tailWire.proof_extent
  obtain ⟨afterAnchor, afterProofLength, lengthWire, lengthStart, lengthStop⟩ :=
    tailWire.proof_length_source
  exact ⟨afterActions, afterAnchor, afterProofLength, tailWire, lower, upper,
    lengthWire, lengthStart, lengthStop⟩

theorem assemble_scalar_binding (roles : Roles) (scope : Scope) (body : Body)
    (admission : DTOAdmission body) (bound : Scope.FromBody scope body) :
    let transaction := assemble roles scope body admission bound
    transaction.version = Int.ofNat body.version.raw ∧
      transaction.overwintered = body.version.overwintered ∧
        transaction.versionGroupId = body.groupId.toNat ∧
          transaction.consensusBranchId = some body.branchId.toNat ∧
            transaction.authDigest = some (roles.authorizationDigest scope.index scope.extract) ∧
              transaction.rawSize = body.size ∧ transaction.joinSplits = [] ∧
                transaction.ironwood = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem dto_admission_flags {body : Body} (admission : DTOAdmission body) {tail}
    (present : body.orchard.tail = some tail) : tail.flags.toNat < 4 :=
  admission.orchardFlags tail present

theorem reserved_orchard_flag_preserved_dto_refused {body : Body}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (present : body.orchard.tail = some tail) (reserved : 4 ≤ tail.flags.toNat) :
    body.orchardFlags = some tail.flags ∧ ¬ DTOAdmission body := by
  constructor
  · simp [Body.orchardFlags, present]
  · intro admission
    exact (Nat.not_lt_of_ge reserved) (admission.orchardFlags tail present)

theorem orchard_flag_bit2_preserved_dto_refused {body : Body}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (present : body.orchard.tail = some tail) (bit2 : tail.flags = 4) :
    body.orchardFlags = some tail.flags ∧ ¬ DTOAdmission body :=
  reserved_orchard_flag_preserved_dto_refused present (by simp [bit2])

theorem disabled_orchard_flags_retain_actions {body : Body}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (present : body.orchard.tail = some tail)
    (_spendsDisabled : body.orchardEnableSpends = some false)
    (_outputsDisabled : body.orchardEnableOutputs = some false) :
    body.orchardBundle.map (·.actions) =
      some (body.orchard.actions.map fun action =>
        { nullifier := action.nullifier, commitment := action.cmx }) := by
  simp [Body.orchardBundle, present]

theorem actual_orchard_proof_length {body : Body}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (present : body.orchard.tail = some tail) :
    body.orchardProofLength = some tail.proof.length := by
  simp [Body.orchardProofLength, present]

theorem source_noncanonical_orchard_length_retained
    {cursor next : Cursor} {view : V5.View}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (_source : V5.ViewWireSpec cursor view next)
    (present : (fields view).orchard.tail = some tail)
    (noncanonical : tail.proof.length ≠
      Zcash.Pools.Orchard.Historical.canonicalProofLength (fields view).orchard.actions.length) :
    (fields view).orchardProofLength = some tail.proof.length ∧
      ¬ Zcash.Pools.Orchard.Historical.SourceCanonicalProofLength
        (fields view).orchardBundle :=
by
  constructor
  · exact actual_orchard_proof_length present
  · intro canonical
    apply noncanonical
    simpa [Body.orchardBundle, present,
      Zcash.Pools.Orchard.Historical.SourceCanonicalProofLength,
      Zcash.Pools.Orchard.Historical.SourceProofLength,
      Zcash.Pools.Orchard.Historical.canonicalProofLength] using canonical

theorem noncanonical_orchard_length_not_sourceCanonical {body : Body}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (present : body.orchard.tail = some tail)
    (noncanonical : tail.proof.length ≠
      Zcash.Pools.Orchard.Historical.canonicalProofLength body.orchard.actions.length) :
    ¬ Zcash.Pools.Orchard.Historical.SourceCanonicalProofLength body.orchardBundle := by
  intro canonical
  apply noncanonical
  simpa [Body.orchardBundle, present,
    Zcash.Pools.Orchard.Historical.SourceCanonicalProofLength,
    Zcash.Pools.Orchard.Historical.SourceProofLength,
    Zcash.Pools.Orchard.Historical.canonicalProofLength] using canonical

theorem sourceTransactionContext_preNu62_vacuous
    (consensus : Zcash.Network.Historical.Consensus) (height : Nat)
    (transaction : Zcash.Validation.Historical.Transaction)
    (nu62Inactive : Zcash.Network.Historical.activeAt consensus.activations.nu6_2 height = false)
    (nu63Inactive : Zcash.Network.Historical.activeAt consensus.activations.nu6_3 height = false)
    (ironwood : Zcash.Pools.Orchard.Historical.SourceCanonicalProofLength transaction.ironwood) :
    Zcash.Validation.Historical.SourceTransactionContext consensus height transaction := by
  refine ⟨?_, ironwood, ?_⟩
  · intro active
    simp [nu62Inactive] at active
  · intro active
    simp [nu63Inactive] at active

theorem sourceTransactionContext_postNu62_fails
    (consensus : Zcash.Network.Historical.Consensus) (height : Nat)
    (transaction : Zcash.Validation.Historical.Transaction)
    (nu62Active : Zcash.Network.Historical.activeAt consensus.activations.nu6_2 height = true)
    (noncanonical : ¬ Zcash.Pools.Orchard.Historical.SourceCanonicalProofLength transaction.orchard) :
    ¬ Zcash.Validation.Historical.SourceTransactionContext consensus height transaction := by
  intro context
  exact noncanonical (context.1 nu62Active)

/-- The same exact original V5 transaction reconstructs at both heights. Only
the historical source-length policy changes; no proof validity is asserted. -/
theorem exact_noncanonical_orchard_length_across_nu62
    (roles : Roles) (index : Nat) (consensus : Zcash.Network.Historical.Consensus)
    {cursor : Cursor} {view : V5.View} (decoded : V5.decodeExact cursor = .ok view)
    (admission : DTOAdmission (fields view)) {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (present : (fields view).orchard.tail = some tail)
    (noncanonical : tail.proof.length ≠
      Zcash.Pools.Orchard.Historical.canonicalProofLength (fields view).orchard.actions.length)
    {before after : Nat}
    (before62 : Zcash.Network.Historical.activeAt consensus.activations.nu6_2 before = false)
    (before63 : Zcash.Network.Historical.activeAt consensus.activations.nu6_3 before = false)
    (from62 : Zcash.Network.Historical.activeAt consensus.activations.nu6_2 after = true) :
    let scope := Scope.ofView index view
    let transaction := assemble roles scope (fields view) admission ⟨rfl, rfl, rfl⟩
    V5.encode view.materialize = some (view.span.extract view.bytes) ∧
      (fields view).orchardProofLength = some tail.proof.length ∧
      Zcash.Validation.Historical.SourceTransactionContext consensus before transaction ∧
      ¬ Zcash.Validation.Historical.SourceTransactionContext consensus after transaction := by
  intro scope transaction
  have source := (V5.decodeExact_view_iff _ _).mp decoded
  obtain ⟨length, wrongLength⟩ := source_noncanonical_orchard_length_retained source present noncanonical
  exact ⟨source.encode_original, length,
    sourceTransactionContext_preNu62_vacuous consensus before transaction before62 before63 trivial,
    sourceTransactionContext_postNu62_fails consensus after transaction from62 wrongLength⟩

theorem assemble_roles (roles : Roles) (scope : Scope) (body : Body) (admission : DTOAdmission body)
    (bound : Scope.FromBody scope body) :
    (assemble roles scope body admission bound).hash = roles.transactionId scope.index scope.extract ∧
      (assemble roles scope body admission bound).authDigest =
        some (roles.authorizationDigest scope.index scope.extract) :=
  ⟨rfl, rfl⟩

theorem bodyAt_v5 (block : Zcash.Block.Supported.View) (index : Nat) (view : V5.View)
    (selected : block.transactions[index]? = some (.v5 view)) :
    bodyAt block index = some (Scope.ofView index view, fields view) := by
  simp [bodyAt, selected]

theorem bodyAt_v5_exact_slice {cursor next : Cursor} {block : Zcash.Block.Supported.View}
    {index : Nat} {view : V5.View}
    (blockSource : Zcash.Block.Supported.ViewWireSpec cursor block next)
    (selected : block.transactions[index]? = some (.v5 view)) :
    ∃ scope body,
      bodyAt block index = some (scope, body) ∧ Scope.FromBody scope body ∧
        V5.ViewWireSpec view.cursor view view.next ∧
          scope.extract = cursor.bytes.extract view.span.start view.span.stop := by
  obtain ⟨source, sourceBytes, _, _⟩ := blockSource.transaction_at selected
  have v5Source : V5.ViewWireSpec view.cursor view view.next := by
    change V5.ViewWireSpec view.cursor view view.next at source
    exact source
  refine ⟨Scope.ofView index view, fields view, bodyAt_v5 block index view selected,
    ⟨rfl, rfl, rfl⟩, v5Source, ?_⟩
  change view.cursor.bytes.extract view.span.start view.span.stop =
    cursor.bytes.extract view.span.start view.span.stop
  change view.cursor.bytes = cursor.bytes at sourceBytes
  rw [sourceBytes]

end Zcash.Validation.Historical.V5Projection
