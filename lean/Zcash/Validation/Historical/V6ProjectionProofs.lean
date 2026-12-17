module

public import Zcash.Block.Supported.Proofs
public import Zcash.Pools.Sapling.WireV5.ReaderProofs
public import Zcash.Transaction.V6.LocalityProofs
public import Zcash.Transaction.V6.LayoutProofs
public import Zcash.Validation.Historical.V6ProjectionExec
public import Zcash.Validation.Historical.Exec

@[expose] public section

namespace Zcash.Validation.Historical.V6Projection

open Zcash.Encoding.Fields (Cursor Span BytesSpec CompactSize64Spec littleEndianValue)
open Zcash.Encoding.Words (Hash32WireSpec)
open Zcash.Transaction

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

/-- The ID-free prefix reader has exactly the V6 source relation. -/
theorem decodePrefix_iff (cursor : Cursor) (body : Body) (next : Cursor) :
    decodePrefix cursor = .ok (body, next) ↔
      ∃ view, V6.ViewWireSpec cursor view next ∧ body = fields view := by
  constructor
  · intro decoded
    unfold decodePrefix at decoded
    cases parsed : V6.decodePrefix cursor with
    | error error => simp [parsed] at decoded
    | ok result =>
      obtain ⟨view, actualNext⟩ := result
      have equal : (fields view, actualNext) = (body, next) := by simpa [parsed] using decoded
      obtain ⟨bodyEqual, nextEqual⟩ := Prod.mk.inj equal
      refine ⟨view, ?_, bodyEqual.symm⟩
      exact nextEqual ▸ (V6.decodePrefix_view_iff cursor view actualNext).mp parsed
  · rintro ⟨view, source, rfl⟩
    simp [decodePrefix, (V6.decodePrefix_view_iff cursor view next).mpr source]

/-- Exact projection keeps only the caller-selected original interval. -/
theorem decodeExact_iff (cursor : Cursor) (body : Body) :
    decodeExact cursor = .ok body ↔ ExactSource cursor body := by
  constructor
  · intro decoded
    unfold decodeExact at decoded
    cases parsed : V6.decodeExact cursor with
    | error error => simp [parsed] at decoded
    | ok view =>
      have equal : fields view = body := by simpa [parsed] using decoded
      exact ⟨view, (V6.decodeExact_view_iff cursor view).mp parsed, equal.symm⟩
  · rintro ⟨view, source, rfl⟩
    simp [decodeExact, (V6.decodeExact_view_iff cursor view).mpr source]

theorem exact_source_slice {cursor : Cursor} {body : Body} (source : ExactSource cursor body) :
    body.span.extract body.bytes = cursor.bytes.extract cursor.position cursor.limit ∧
      body.size = cursor.limit - cursor.position := by
  obtain ⟨view, wire, rfl⟩ := source
  constructor
  · change view.common.cursor.bytes.extract view.common.span.start view.stop =
      cursor.bytes.extract cursor.position cursor.limit
    have cursorEq : view.common.cursor = cursor := wire.cursor_eq
    have startEq : view.common.span.start = cursor.position := wire.start_eq
    have stopEq : view.stop = cursor.limit := wire.stop_eq
    rw [cursorEq, startEq, stopEq]
  · change view.stop - view.common.span.start = cursor.limit - cursor.position
    have startEq : view.common.span.start = cursor.position := wire.start_eq
    have stopEq : view.stop = cursor.limit := wire.stop_eq
    rw [startEq, stopEq]

theorem sourceAt_scope_slice {scope : Scope} {view : V6.View} {body : Body}
    (source : SourceAt scope view body) :
    scope.extract = body.bytes.extract body.span.start body.span.stop := by
  obtain ⟨bytes, start, stop⟩ := source.1
  unfold Scope.extract
  rw [bytes, start, stop]

/-- All scalar and region accessors are definitionally the retained V6 view. -/
theorem fields_scalars (view : V6.View) :
    (fields view).version = view.version ∧ (fields view).groupId = view.groupId ∧
      (fields view).branchId = view.branchId ∧ (fields view).lockTime = view.lockTime ∧
        (fields view).expiryHeight = view.expiryHeight ∧ (fields view).inputs = view.inputs ∧
          (fields view).outputs = view.outputs ∧ (fields view).sapling = view.sapling ∧
            (fields view).orchard = view.orchard ∧ (fields view).ironwood = view.ironwood :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fields_word_readback {cursor next : Cursor} {view : V6.View}
    (source : V6.ViewWireSpec cursor view next) :
    (fields view).version.original.toNat = littleEndianValue cursor.bytes view.versionSpan.start 4 ∧
      (fields view).groupId.toNat = littleEndianValue cursor.bytes view.groupSpan.start 4 ∧
        (fields view).branchId.toNat = littleEndianValue cursor.bytes view.branchSpan.start 4 ∧
          (fields view).lockTime.toNat = littleEndianValue cursor.bytes view.lockSpan.start 4 ∧
            (fields view).expiryHeight.toNat =
              littleEndianValue cursor.bytes view.expirySpan.start 4 := by
  simpa [fields, Body.version, Body.groupId, Body.branchId, Body.lockTime, Body.expiryHeight] using
    source.word_readback

/-- A valid transparent input index is tied to the V6 transaction source, not
to a later historical DTO. -/
theorem fields_transparent_input_at {cursor next : Cursor} {view : V6.View}
    (source : V6.ViewWireSpec cursor view next) {index : Nat} {input : Transparent.Wire.InputView}
    (present : (fields view).inputs[index]? = some input) :
    ∃ first last, Transparent.Wire.InputWireSpec first input last ∧
      first.bytes = cursor.bytes ∧ first.limit = cursor.limit := by
  change view.inputs[index]? = some input at present
  obtain ⟨middle, front⟩ := source.front_source
  obtain ⟨first, last, inputWire, bytes, limit, _, _⟩ := front.transparent_input_at present
  exact ⟨first, last, inputWire, bytes, limit⟩

theorem fields_transparent_output_at {cursor next : Cursor} {view : V6.View}
    (source : V6.ViewWireSpec cursor view next) {index : Nat} {output : Transparent.Wire.OutputView}
    (present : (fields view).outputs[index]? = some output) :
    ∃ first last, Transparent.Wire.OutputWireSpec first output last ∧
      first.bytes = cursor.bytes ∧ first.limit = cursor.limit := by
  change view.outputs[index]? = some output at present
  obtain ⟨middle, front⟩ := source.front_source
  obtain ⟨first, last, outputWire, bytes, limit, _, _⟩ := front.transparent_output_at present
  exact ⟨first, last, outputWire, bytes, limit⟩

/-- A Sapling spend index constructively obtains its equal-index proof and
authorization signature from the V6 source. -/
theorem fields_sapling_spend_proof_signature {cursor next : Cursor} {view : V6.View}
    (source : V6.ViewWireSpec cursor view next) {index : Nat}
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
  obtain ⟨middle, front⟩ := source.front_source
  obtain ⟨saplingStart, saplingNext, saplingSource, sourceBytes, sourceLimit⟩ := front.sapling_source
  obtain ⟨proof, signature, spendStart, spendNext, proofStart, proofNext, signatureStart, signatureNext,
    proofAt, signatureAt, spendWire, proofWire, signatureWire, spendBytes, proofBytes, signatureBytes,
    spendLimit, proofLimit, signatureLimit⟩ := saplingSource.spend_proof_signature_association spendAt
  exact ⟨proof, signature, spendStart, spendNext, proofStart, proofNext, signatureStart, signatureNext,
    proofAt, signatureAt, spendWire, proofWire, signatureWire,
    spendBytes.trans sourceBytes, proofBytes.trans sourceBytes, signatureBytes.trans sourceBytes,
    spendLimit.trans sourceLimit, proofLimit.trans sourceLimit, signatureLimit.trans sourceLimit⟩

/-- A Sapling output index constructively obtains its equal-index proof from
its original source sequence. -/
theorem fields_sapling_output_proof {cursor next : Cursor} {view : V6.View}
    (source : V6.ViewWireSpec cursor view next) {index : Nat}
    {output : Zcash.Pools.Sapling.WireV5.Output.View}
    (outputAt : (fields view).sapling.outputs[index]? = some output) :
    ∃ proof outputStart outputNext proofStart proofNext,
      (fields view).sapling.outputProofs[index]? = some proof ∧
        Zcash.Pools.Sapling.WireV5.Output.ViewWireSpec outputStart output outputNext ∧
          BytesSpec Zcash.Pools.Sapling.WireV5.proofBytes proofStart proof proofNext ∧
            outputStart.bytes = cursor.bytes ∧ proofStart.bytes = cursor.bytes ∧
              outputStart.limit = cursor.limit ∧ proofStart.limit = cursor.limit := by
  change view.sapling.outputs[index]? = some output at outputAt
  obtain ⟨middle, front⟩ := source.front_source
  obtain ⟨saplingStart, saplingNext, saplingSource, sourceBytes, sourceLimit⟩ := front.sapling_source
  obtain ⟨proof, outputStart, outputNext, proofStart, proofNext, proofAt, outputWire, proofWire,
    outputBytes, proofBytes, outputLimit, proofLimit⟩ := saplingSource.output_proof_association outputAt
  exact ⟨proof, outputStart, outputNext, proofStart, proofNext, proofAt, outputWire, proofWire,
    outputBytes.trans sourceBytes, proofBytes.trans sourceBytes,
    outputLimit.trans sourceLimit, proofLimit.trans sourceLimit⟩

/-- Output-only Sapling bundles retain the physical absence of the shared
anchor; no zero anchor is invented. -/
theorem fields_sapling_anchor_none_iff_spends_nil {cursor next : Cursor} {view : V6.View}
    (source : V6.ViewWireSpec cursor view next) :
    (fields view).sapling.anchor = none ↔ (fields view).sapling.spends = [] := by
  obtain ⟨middle, front⟩ := source.front_source
  obtain ⟨saplingStart, saplingNext, saplingSource, _, _⟩ := front.sapling_source
  exact saplingSource.anchor_none_iff_spends_nil

/-- A source-valid Orchard Action ordinal discovers its own common-component
tail and equal-index authorization signature. -/
theorem fields_orchard_action_signature_association {cursor next : Cursor} {view : V6.View}
    (source : V6.ViewWireSpec cursor view next) {index : Nat}
    {action : Zcash.Pools.Orchard.WireV5.Action.View}
    (actionAt : (fields view).orchard.actions[index]? = some action) :
    ∃ middle tail signature actionFirst actionLast afterActions signatureFirst signatureLast,
      (fields view).orchard.tail = some tail ∧ tail.actionSigs[index]? = some signature ∧
        Zcash.Pools.Orchard.WireV5.Action.ViewWireSpec actionFirst action actionLast ∧
          Zcash.Pools.Orchard.WireV5.Tail.ViewWireSpec
            (fields view).orchard.actions.length afterActions tail middle ∧
            BytesSpec Zcash.Pools.Orchard.WireV5.Tail.actionSigBytes
              signatureFirst signature signatureLast ∧
              actionFirst.bytes = cursor.bytes ∧ signatureFirst.bytes = cursor.bytes ∧
                actionFirst.limit = cursor.limit ∧ signatureFirst.limit = cursor.limit ∧
                  actionLast.position ≤ signatureFirst.position ∧ signatureLast.position ≤ middle.position := by
  change view.orchard.actions[index]? = some action at actionAt
  obtain ⟨middle, front⟩ := source.front_source
  obtain ⟨orchardStart, orchardSource, sourceBytes, sourceLimit⟩ := front.orchard_source
  obtain ⟨tail, signature, actionFirst, actionLast, afterActions, signatureFirst, signatureLast,
    tailPresent, signatureAt, actionWire, tailWire, signatureWire, actionBytes, signatureBytes,
    actionLimit, signatureLimit, actionLower, actionBeforeSignature, signatureUpper⟩ :=
      orchardSource.action_signature_association actionAt
  exact ⟨middle, tail, signature, actionFirst, actionLast, afterActions, signatureFirst, signatureLast,
    tailPresent, signatureAt, actionWire, tailWire, signatureWire,
    actionBytes.trans sourceBytes, signatureBytes.trans sourceBytes,
    actionLimit.trans sourceLimit, signatureLimit.trans sourceLimit,
    actionBeforeSignature, signatureUpper⟩

/-- A source-valid Ironwood Action ordinal discovers its equal-index
signature from the separately named second component. -/
theorem fields_ironwood_action_signature_association {cursor next : Cursor} {view : V6.View}
    (source : V6.ViewWireSpec cursor view next) {index : Nat}
    {action : Zcash.Pools.Orchard.WireV5.Action.View}
    (actionAt : (fields view).ironwood.actions[index]? = some action) :
    ∃ tail signature actionFirst actionLast afterActions signatureFirst signatureLast,
      (fields view).ironwood.tail = some tail ∧ tail.actionSigs[index]? = some signature ∧
        Zcash.Pools.Orchard.WireV5.Action.ViewWireSpec actionFirst action actionLast ∧
          Zcash.Pools.Orchard.WireV5.Tail.ViewWireSpec
            (fields view).ironwood.actions.length afterActions tail next ∧
            BytesSpec Zcash.Pools.Orchard.WireV5.Tail.actionSigBytes
              signatureFirst signature signatureLast ∧
              actionFirst.bytes = cursor.bytes ∧ signatureFirst.bytes = cursor.bytes ∧
                actionFirst.limit = cursor.limit ∧ signatureFirst.limit = cursor.limit ∧
                  cursor.position ≤ actionFirst.position ∧
                    actionLast.position ≤ signatureFirst.position ∧ signatureLast.position ≤ next.position := by
  change view.ironwood.actions[index]? = some action at actionAt
  exact source.ironwood_action_signature_association actionAt

private theorem orchard_tail_source {cursor middle : Cursor} {view : V6.View}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (front : V5.FrontWireSpec cursor view.common middle)
    (present : view.orchard.tail = some tail) :
    ∃ afterActions,
      Zcash.Pools.Orchard.WireV5.Tail.ViewWireSpec
        view.orchard.actions.length afterActions tail middle := by
  change view.common.orchard.tail = some tail at present
  obtain ⟨orchardStart, orchardSource, _, _⟩ := front.orchard_source
  obtain ⟨_, _, afterActions, actions, tailSource⟩ := orchardSource
  cases actionValues : view.common.orchard.actions with
  | nil => simp [actionValues, present] at tailSource
  | cons action rest =>
      refine ⟨afterActions, ?_⟩
      change Zcash.Pools.Orchard.WireV5.Tail.ViewWireSpec
        view.common.orchard.actions.length afterActions tail middle
      simpa [actionValues, present] using tailSource

/-- Orchard retains its own aggregate proof extent and CompactSize source,
separate from Ironwood's following component. -/
theorem fields_orchard_proof_extent_and_length {cursor next : Cursor} {view : V6.View}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (source : V6.ViewWireSpec cursor view next)
    (present : (fields view).orchard.tail = some tail) :
    ∃ middle afterActions afterAnchor afterProofLength,
      Zcash.Pools.Orchard.WireV5.Tail.ViewWireSpec
        (fields view).orchard.actions.length afterActions tail middle ∧
        afterActions.position ≤ tail.proof.start ∧ tail.proof.stop ≤ middle.position ∧
          CompactSize64Spec afterAnchor tail.proof.length afterProofLength ∧
            tail.proofLengthSpan.start = afterAnchor.position ∧
              tail.proofLengthSpan.stop = afterProofLength.position := by
  change view.orchard.tail = some tail at present
  obtain ⟨middle, front⟩ := source.front_source
  obtain ⟨afterActions, tailWire⟩ := orchard_tail_source front present
  obtain ⟨lower, upper⟩ := tailWire.proof_extent
  obtain ⟨afterAnchor, afterProofLength, lengthWire, lengthStart, lengthStop⟩ :=
    tailWire.proof_length_source
  exact ⟨middle, afterActions, afterAnchor, afterProofLength, tailWire, lower, upper,
    lengthWire, lengthStart, lengthStop⟩

/-- Ironwood has an independent aggregate-proof length prefix and payload. -/
theorem fields_ironwood_proof_extent_and_length {cursor next : Cursor} {view : V6.View}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (source : V6.ViewWireSpec cursor view next)
    (present : (fields view).ironwood.tail = some tail) :
    ∃ afterActions afterAnchor afterProofLength,
      Zcash.Pools.Orchard.WireV5.Tail.ViewWireSpec
        (fields view).ironwood.actions.length afterActions tail next ∧
        afterActions.position ≤ tail.proof.start ∧ tail.proof.stop ≤ next.position ∧
          CompactSize64Spec afterAnchor tail.proof.length afterProofLength ∧
            tail.proofLengthSpan.start = afterAnchor.position ∧
              tail.proofLengthSpan.stop = afterProofLength.position := by
  change view.ironwood.tail = some tail at present
  exact source.ironwood_proof_extent_and_length present

/-- A common-component binding signature has an exact original field extent. -/
theorem fields_orchard_binding_signature {cursor next : Cursor} {view : V6.View}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (source : V6.ViewWireSpec cursor view next)
    (present : (fields view).orchard.tail = some tail) :
    ∃ first last,
      BytesSpec Zcash.Pools.Orchard.WireV5.Tail.bindingSigBytes first tail.bindingSig last ∧
        first.bytes = cursor.bytes ∧ first.limit = cursor.limit := by
  change view.orchard.tail = some tail at present
  obtain ⟨middle, front⟩ := source.front_source
  obtain ⟨orchardStart, orchardSource, sourceBytes, sourceLimit⟩ := front.orchard_source
  obtain ⟨afterActions, tailWire⟩ := orchard_tail_source front present
  rcases tailWire with ⟨_, _, _, _, _, _, _, afterActionSigs, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, binding⟩
  have orchardAdvance := orchardSource.advances
  exact ⟨afterActionSigs, middle, binding,
    binding.1.bytes_eq.symm.trans (orchardAdvance.2.1.trans sourceBytes),
    binding.1.limit_eq.symm.trans (orchardAdvance.2.2.1.trans sourceLimit)⟩

/-- Ironwood's binding signature is a distinct field in its second-component
tail and is never borrowed from Orchard. -/
theorem fields_ironwood_binding_signature {cursor next : Cursor} {view : V6.View}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (source : V6.ViewWireSpec cursor view next)
    (present : (fields view).ironwood.tail = some tail) :
    ∃ first last,
      BytesSpec Zcash.Pools.Orchard.WireV5.Tail.bindingSigBytes first tail.bindingSig last ∧
        first.bytes = cursor.bytes ∧ first.limit = cursor.limit := by
  change view.ironwood.tail = some tail at present
  exact source.ironwood_binding_signature present

/-- The raw historical body retains the physical proof lengths separately for
Orchard and Ironwood. -/
theorem fields_component_proof_lengths (view : V6.View) :
    (fields view).orchardProofLength = view.orchard.tail.map (fun tail => tail.proof.length) ∧
      (fields view).ironwoodProofLength = view.ironwood.tail.map (fun tail => tail.proof.length) :=
  ⟨rfl, rfl⟩

/-- Orchard bit 2 remains visible in the raw body and narrow DTO, while its
separate contextual `< 4` guard explicitly rejects that flag value. -/
theorem orchard_bit2_retained_contextual_refused {view : V6.View}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (present : (fields view).orchard.tail = some tail) (bit2 : tail.flags = 4) :
    (fields view).orchardFlags = some tail.flags ∧
      (fields view).orchardBundle.map (·.enableCrossAddress) = some true ∧
        ¬ OrchardContextualFlags (fields view) := by
  change view.common.orchard.tail = some tail at present
  constructor
  · change view.common.orchard.tail.map (fun bundle => bundle.flags) = some tail.flags
    simp [present]
  constructor
  · simp only [fields, Body.orchardBundle, Body.componentBundle, Body.orchard, V6.View.orchard]
    rw [present]
    simp [bit2, Body.enableCrossAddress]
  · intro contextual
    change componentFlagsBelow 4 view.common.orchard at contextual
    simp [componentFlagsBelow, present, bit2] at contextual

/-- Ironwood bit 2 is likewise source-preserved, but its distinct `< 8`
contextual guard admits the three defined low flag bits. -/
theorem ironwood_bit2_retained_contextual_admitted {view : V6.View}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (present : (fields view).ironwood.tail = some tail) (bit2 : tail.flags = 4) :
    (fields view).ironwoodFlags = some tail.flags ∧
      (fields view).ironwoodBundle.map (·.enableCrossAddress) = some true ∧
        IronwoodContextualFlags (fields view) := by
  change view.ironwood.tail = some tail at present
  constructor
  · change view.ironwood.tail.map (fun bundle => bundle.flags) = some tail.flags
    simp [present]
  constructor
  · simp only [fields, Body.ironwoodBundle, Body.componentBundle, Body.ironwood]
    rw [present]
    simp [bit2, Body.enableCrossAddress]
  · change componentFlagsBelow 8 view.ironwood
    simp [componentFlagsBelow, present, bit2]

theorem noncanonical_orchard_length_not_sourceCanonical {view : V6.View}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (present : (fields view).orchard.tail = some tail)
    (noncanonical : tail.proof.length ≠
      Zcash.Pools.Orchard.Historical.canonicalProofLength (fields view).orchard.actions.length) :
    ¬ Zcash.Pools.Orchard.Historical.SourceCanonicalProofLength (fields view).orchardBundle := by
  change view.common.orchard.tail = some tail at present
  change tail.proof.length ≠
    Zcash.Pools.Orchard.Historical.canonicalProofLength view.common.orchard.actions.length at noncanonical
  intro canonical
  simp only [fields, Body.orchardBundle, Body.componentBundle, Body.orchard, V6.View.orchard] at canonical
  rw [present] at canonical
  apply noncanonical
  simpa [Zcash.Pools.Orchard.Historical.SourceCanonicalProofLength,
    Zcash.Pools.Orchard.Historical.SourceProofLength,
    Zcash.Pools.Orchard.Historical.canonicalProofLength] using canonical

theorem noncanonical_ironwood_length_not_sourceCanonical {view : V6.View}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (present : (fields view).ironwood.tail = some tail)
    (noncanonical : tail.proof.length ≠
      Zcash.Pools.Orchard.Historical.canonicalProofLength (fields view).ironwood.actions.length) :
    ¬ Zcash.Pools.Orchard.Historical.SourceCanonicalProofLength (fields view).ironwoodBundle := by
  change view.ironwood.tail = some tail at present
  change tail.proof.length ≠
    Zcash.Pools.Orchard.Historical.canonicalProofLength view.ironwood.actions.length at noncanonical
  intro canonical
  simp only [fields, Body.ironwoodBundle, Body.componentBundle, Body.ironwood] at canonical
  rw [present] at canonical
  apply noncanonical
  simpa [Zcash.Pools.Orchard.Historical.SourceCanonicalProofLength,
    Zcash.Pools.Orchard.Historical.SourceProofLength,
    Zcash.Pools.Orchard.Historical.canonicalProofLength] using canonical

theorem noncanonical_orchard_length_rejected_by_canonicalProofLengthValid {view : V6.View}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (present : (fields view).orchard.tail = some tail)
    (noncanonical : tail.proof.length ≠
      Zcash.Pools.Orchard.Historical.canonicalProofLength (fields view).orchard.actions.length) :
    Zcash.Pools.Orchard.Historical.canonicalProofLengthValid (fields view).orchardBundle = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  exact noncanonical_orchard_length_not_sourceCanonical present noncanonical
    ((Zcash.Pools.Orchard.Historical.canonicalProofLengthValid_iff _).mp accepted)

theorem noncanonical_ironwood_length_rejected_by_canonicalProofLengthValid {view : V6.View}
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (present : (fields view).ironwood.tail = some tail)
    (noncanonical : tail.proof.length ≠
      Zcash.Pools.Orchard.Historical.canonicalProofLength (fields view).ironwood.actions.length) :
    Zcash.Pools.Orchard.Historical.canonicalProofLengthValid (fields view).ironwoodBundle = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  exact noncanonical_ironwood_length_not_sourceCanonical present noncanonical
    ((Zcash.Pools.Orchard.Historical.canonicalProofLengthValid_iff _).mp accepted)

/-- A successful executable guard carries exactly the source-level narrowing
facts used by the DTO constructor. -/
theorem checkAdmission_ok_source {body : Body} {admission : PLift (DTOAdmission body)}
    (_accepted : checkAdmission body = .ok admission) : DTOAdmission body :=
  admission.down

/-- Admission succeeds exactly for the explicitly retained DTO narrowing
predicate; its successful value is only the lifted proof witness. -/
theorem checkAdmission_success_iff (body : Body) :
    (∃ admission : PLift (DTOAdmission body), checkAdmission body = .ok admission) ↔
      DTOAdmission body := by
  constructor
  · rintro ⟨admission, _⟩
    exact admission.down
  · intro admitted
    have noOverflow : ¬ UInt32.size < body.outputs.length :=
      Nat.not_lt.mpr admitted.1
    have saplingSafe : ¬ (body.sapling.anchor = none ∧ body.sapling.spends ≠ []) := by
      rintro ⟨missing, nonempty⟩
      exact nonempty (admitted.2.1 missing)
    refine ⟨⟨admitted⟩, ?_⟩
    simp [checkAdmission, noOverflow, saplingSafe, admitted.2.2.1, admitted.2.2.2]

theorem bodyAt_v6 (block : Zcash.Block.Supported.View) (index : Nat) (view : V6.View)
    (selected : block.transactions[index]? = some (.v6 view)) :
    bodyAt block index =
      some (Scope.ofView index (restrictOccurrence view), fields (restrictOccurrence view)) := by
  simp [bodyAt, selected]

/-- Exact block framing supplies the same index and backing bytes as the
selected occurrence, then `bodyAt` restricts its V6 source to that exact
occurrence instead of the enclosing block. -/
theorem bodyAt_v6_exact_slice {cursor next : Cursor} {block : Zcash.Block.Supported.View}
    {index : Nat} {view : V6.View}
    (blockSource : Zcash.Block.Supported.ViewWireSpec cursor block next)
    (selected : block.transactions[index]? = some (.v6 view)) :
    ∃ scope body,
      bodyAt block index = some (scope, body) ∧ Scope.FromBody scope body ∧
        V6.ViewWireSpec (restrictOccurrence view).cursor (restrictOccurrence view)
          (restrictOccurrence view).next ∧
          scope.extract = cursor.bytes.extract view.span.start view.span.stop := by
  obtain ⟨source, sourceBytes, _, _⟩ := blockSource.transaction_at selected
  have v6Source : V6.ViewWireSpec view.cursor view view.next := by
    change V6.ViewWireSpec view.cursor view view.next at source
    exact source
  have restrictedSource :
      V6.ViewWireSpec (restrictOccurrence view).cursor (restrictOccurrence view)
        (restrictOccurrence view).next := by
    change V6.ViewWireSpec { view.cursor with limit := view.stop }
      (view.replaceSource { view.cursor with limit := view.stop })
      { view.cursor with position := view.stop, limit := view.stop }
    exact v6Source.restrict_exact
  refine ⟨Scope.ofView index (restrictOccurrence view), fields (restrictOccurrence view),
    bodyAt_v6 block index view selected, ⟨rfl, rfl, rfl⟩, restrictedSource, ?_⟩
  change view.cursor.bytes.extract view.span.start view.span.stop =
    cursor.bytes.extract view.span.start view.span.stop
  change view.cursor.bytes = cursor.bytes at sourceBytes
  rw [sourceBytes]

theorem assemble_roles (roles : Roles) (scope : Scope) (body : Body)
    (admission : DTOAdmission body) (bound : Scope.FromBody scope body) :
    (assemble roles scope body admission bound).hash = roles.transactionId scope.index scope.extract ∧
      (assemble roles scope body admission bound).authDigest =
        some (roles.authorizationDigest scope.index scope.extract) :=
  ⟨rfl, rfl⟩


/-- Guarded assembly succeeds exactly for an actual indexed V6 occurrence
whose restricted source body satisfies the DTO admission predicate. -/
theorem assembleAt_iff (roles : Roles) (block : Zcash.Block.Supported.View) (index : Nat)
    (transaction : Zcash.Validation.Historical.Transaction) :
    assembleAt roles block index = .ok transaction ↔
      AssembledAt roles block index transaction := by
  constructor
  · intro accepted
    cases occurrence : block.transactions[index]? with
    | none => simp [assembleAt, occurrence] at accepted
    | some selected =>
        cases selected with
        | legacy body => simp [assembleAt, occurrence] at accepted
        | v3 body => simp [assembleAt, occurrence] at accepted
        | v4 body => simp [assembleAt, occurrence] at accepted
        | v5 body => simp [assembleAt, occurrence] at accepted
        | v6 view =>
            cases admitted : checkAdmission (fields (restrictOccurrence view)) with
            | error error => simp [assembleAt, occurrence, admitted] at accepted
            | ok lift =>
                refine ⟨Scope.ofView index (restrictOccurrence view), fields (restrictOccurrence view),
                  lift.down, ⟨rfl, rfl, rfl⟩, bodyAt_v6 block index view occurrence, ?_⟩
                simpa [assembleAt, occurrence, admitted] using accepted.symm
  · rintro ⟨scope, body, admission, bound, selected, assembled⟩
    cases occurrence : block.transactions[index]? with
    | none => simp [bodyAt, occurrence] at selected
    | some entry =>
        cases entry with
        | legacy legacy => simp [bodyAt, occurrence] at selected
        | v3 v3 => simp [bodyAt, occurrence] at selected
        | v4 v4 => simp [bodyAt, occurrence] at selected
        | v5 v5 => simp [bodyAt, occurrence] at selected
        | v6 view =>
            have identified :
                (Scope.ofView index (restrictOccurrence view), fields (restrictOccurrence view)) =
                  (scope, body) :=
              Option.some.inj ((bodyAt_v6 block index view occurrence).symm.trans selected)
            obtain ⟨scopeEqual, bodyEqual⟩ := Prod.mk.inj identified
            subst scope
            subst body
            obtain ⟨lift, admitted⟩ :=
              (checkAdmission_success_iff (fields (restrictOccurrence view))).mpr admission
            simpa [assembleAt, occurrence, admitted] using assembled.symm

/-- The selected source embedded by an actual-record relation remains the
V6 grammar at the indexed block occurrence. -/
theorem ActualRecord.v6_source {roles : Roles} {raw : ByteArray}
    {block : Zcash.Block.Supported.View} {index : Nat} {view : V6.View}
    {transaction : Zcash.Validation.Historical.Transaction}
    (actual : ActualRecord roles raw block index view transaction) :
    V6.ViewWireSpec view.cursor view view.next := by
  obtain ⟨source, _, _, _⟩ := actual.source.transaction_at actual.indexed
  change V6.ViewWireSpec view.cursor view view.next at source
  exact source

/-- Every opaque projection in an actual record is read from the exact backing
block buffer, not a byte-equal transaction chosen by content. -/
theorem ActualRecord.source_bytes {roles : Roles} {raw : ByteArray}
    {block : Zcash.Block.Supported.View} {index : Nat} {view : V6.View}
    {transaction : Zcash.Validation.Historical.Transaction}
    (actual : ActualRecord roles raw block index view transaction) :
    view.cursor.bytes = raw := by
  obtain ⟨_, bytes, _, _⟩ := actual.source.transaction_at actual.indexed
  change view.cursor.bytes = raw at bytes
  exact bytes

/-- Header scalars in the actual DTO have their own V6 word readbacks from
the selected original occurrence. -/
theorem ActualRecord.header_readback {roles : Roles} {raw : ByteArray}
    {block : Zcash.Block.Supported.View} {index : Nat} {view : V6.View}
    {transaction : Zcash.Validation.Historical.Transaction}
    (actual : ActualRecord roles raw block index view transaction) :
    transaction.version = Int.ofNat
      (littleEndianValue raw view.versionSpan.start 4 %
        Zcash.Transaction.VersionWord.overwinterFlag) ∧
      transaction.versionGroupId = littleEndianValue raw view.groupSpan.start 4 ∧
        transaction.consensusBranchId =
          some (littleEndianValue raw view.branchSpan.start 4) ∧
          transaction.lockTime = littleEndianValue raw view.lockSpan.start 4 ∧
            transaction.expiryHeight =
              littleEndianValue raw view.expirySpan.start 4 := by
  have words := fields_word_readback actual.v6_source
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      transaction.version = Int.ofNat view.version.raw := actual.version
      _ = Int.ofNat (view.version.original.toNat %
          Zcash.Transaction.VersionWord.overwinterFlag) := rfl
      _ = Int.ofNat (littleEndianValue view.cursor.bytes view.versionSpan.start 4 %
          Zcash.Transaction.VersionWord.overwinterFlag) := by
        rw [show view.version.original.toNat =
          littleEndianValue view.cursor.bytes view.versionSpan.start 4 by
          simpa [fields, Body.version] using words.1]
      _ = Int.ofNat (littleEndianValue raw view.versionSpan.start 4 %
          Zcash.Transaction.VersionWord.overwinterFlag) := by rw [actual.source_bytes]
  · calc
      transaction.versionGroupId = view.groupId.toNat := actual.groupId
      _ = littleEndianValue view.cursor.bytes view.groupSpan.start 4 := by
        simpa [fields, Body.groupId] using words.2.1
      _ = littleEndianValue raw view.groupSpan.start 4 := by rw [actual.source_bytes]
  · calc
      transaction.consensusBranchId = some view.branchId.toNat := actual.branchId
      _ = some (littleEndianValue view.cursor.bytes view.branchSpan.start 4) := by
        congr
        simpa [fields, Body.branchId] using words.2.2.1
      _ = some (littleEndianValue raw view.branchSpan.start 4) := by
        rw [actual.source_bytes]
  · calc
      transaction.lockTime = view.lockTime.toNat := actual.lockTime
      _ = littleEndianValue view.cursor.bytes view.lockSpan.start 4 := by
        simpa [fields, Body.lockTime] using words.2.2.2.1
      _ = littleEndianValue raw view.lockSpan.start 4 := by rw [actual.source_bytes]
  · calc
      transaction.expiryHeight = view.expiryHeight.toNat := actual.expiryHeight
      _ = littleEndianValue view.cursor.bytes view.expirySpan.start 4 := by
        simpa [fields, Body.expiryHeight] using words.2.2.2.2
      _ = littleEndianValue raw view.expirySpan.start 4 := by rw [actual.source_bytes]

/-- Under the checked `< 8` source guard, the three historical bundle bits
recover the complete raw flag byte. -/
theorem component_flags_reconstruct {flags : UInt8} (bounded : flags.toNat < 8) :
    reconstructedFlags (Body.enableSpends flags) (Body.enableOutputs flags)
      (Body.enableCrossAddress flags) = flags.toNat := by
  by_cases spends : flags.toNat % 2 = 1 <;>
    by_cases outputs : flags.toNat / 2 % 2 = 1 <;>
      by_cases crossAddress : flags.toNat / 4 % 2 = 1 <;>
        simp [reconstructedFlags, Body.enableSpends, Body.enableOutputs,
          Body.enableCrossAddress, spends, outputs, crossAddress] <;> omega

/-- Pool absence is retained as `none`, independently of whether a present
pool happens to carry a zero signed balance. -/
theorem ActualRecord.orchard_absent_iff {roles : Roles} {raw : ByteArray}
    {block : Zcash.Block.Supported.View} {index : Nat} {view : V6.View}
    {transaction : Zcash.Validation.Historical.Transaction}
    (actual : ActualRecord roles raw block index view transaction) :
    transaction.orchard = none ↔ view.orchard.tail = none := by
  rw [actual.orchard]
  simp [sourceComponentBundle]

theorem ActualRecord.ironwood_absent_iff {roles : Roles} {raw : ByteArray}
    {block : Zcash.Block.Supported.View} {index : Nat} {view : V6.View}
    {transaction : Zcash.Validation.Historical.Transaction}
    (actual : ActualRecord roles raw block index view transaction) :
    transaction.ironwood = none ↔ view.ironwood.tail = none := by
  rw [actual.ironwood]
  simp [sourceComponentBundle]

/-- The checked DTO-admission guard makes the retained Orchard bits sufficient
to recover its raw flag value. -/
theorem ActualRecord.orchard_flags_reconstruct {roles : Roles} {raw : ByteArray}
    {block : Zcash.Block.Supported.View} {index : Nat} {view : V6.View}
    {transaction : Zcash.Validation.Historical.Transaction}
    (actual : ActualRecord roles raw block index view transaction)
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (present : view.orchard.tail = some tail) :
    ∃ bundle, transaction.orchard = some bundle ∧
      reconstructedFlags bundle.enableSpends bundle.enableOutputs bundle.enableCrossAddress =
        tail.flags.toNat := by
  let bundle : Zcash.Pools.Orchard.Historical.Bundle :=
    { enableSpends := Body.enableSpends tail.flags
      enableOutputs := Body.enableOutputs tail.flags
      valueBalance := tail.balance
      anchor := tail.anchor
      actions := view.orchard.actions.map fun action =>
        { nullifier := action.nullifier, commitment := action.cmx }
      proofLength := tail.proof.length
      enableCrossAddress := Body.enableCrossAddress tail.flags }
  have bounded : tail.flags.toNat < 8 := by
    simpa [fields, Body.orchard, componentFlagsBelow, present] using actual.admission.2.2.1
  refine ⟨bundle, ?_, ?_⟩
  · simp [bundle, actual.orchard, sourceComponentBundle, present]
  · simpa [bundle] using component_flags_reconstruct bounded

/-- The corresponding reconstruction is independent for Ironwood's second
physical component. -/
theorem ActualRecord.ironwood_flags_reconstruct {roles : Roles} {raw : ByteArray}
    {block : Zcash.Block.Supported.View} {index : Nat} {view : V6.View}
    {transaction : Zcash.Validation.Historical.Transaction}
    (actual : ActualRecord roles raw block index view transaction)
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (present : view.ironwood.tail = some tail) :
    ∃ bundle, transaction.ironwood = some bundle ∧
      reconstructedFlags bundle.enableSpends bundle.enableOutputs bundle.enableCrossAddress =
        tail.flags.toNat := by
  let bundle : Zcash.Pools.Orchard.Historical.Bundle :=
    { enableSpends := Body.enableSpends tail.flags
      enableOutputs := Body.enableOutputs tail.flags
      valueBalance := tail.balance
      anchor := tail.anchor
      actions := view.ironwood.actions.map fun action =>
        { nullifier := action.nullifier, commitment := action.cmx }
      proofLength := tail.proof.length
      enableCrossAddress := Body.enableCrossAddress tail.flags }
  have bounded : tail.flags.toNat < 8 := by
    simpa [fields, Body.ironwood, componentFlagsBelow, present] using actual.admission.2.2.2
  refine ⟨bundle, ?_, ?_⟩
  · simp [bundle, actual.ironwood, sourceComponentBundle, present]
  · simpa [bundle] using component_flags_reconstruct bounded

/-- Successful `assembleAt` is constrained by the exact supported-block
source and every actual historical-record field, not by an equality to the
assembler that produced it. -/
theorem assembleAt_success_actualRecord {roles : Roles} {raw : ByteArray}
    {block : Zcash.Block.Supported.View} {index : Nat}
    {transaction : Zcash.Validation.Historical.Transaction}
    (source : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ block
      { bytes := raw, position := raw.size, limit := raw.size })
    (accepted : assembleAt roles block index = .ok transaction) :
    ∃ view, ActualRecord roles raw block index view transaction := by
  cases selected : block.transactions[index]? with
  | none => simp [assembleAt, selected] at accepted
  | some occurrence =>
      cases occurrence with
      | legacy legacy => simp [assembleAt, selected] at accepted
      | v3 v3 => simp [assembleAt, selected] at accepted
      | v4 v4 => simp [assembleAt, selected] at accepted
      | v5 v5 => simp [assembleAt, selected] at accepted
      | v6 view =>
          cases checked : checkAdmission (fields (restrictOccurrence view)) with
          | error error => simp [assembleAt, selected, checked] at accepted
          | ok lift =>
              have assembled : transaction =
                  assemble roles (Scope.ofView index (restrictOccurrence view))
                    (fields (restrictOccurrence view)) lift.down ⟨rfl, rfl, rfl⟩ := by
                simpa [assembleAt, selected, checked] using accepted.symm
              subst transaction
              obtain ⟨_, sourceBytes, _, _⟩ := source.transaction_at selected
              change view.cursor.bytes = raw at sourceBytes
              have originalSlice : (Scope.ofView index (restrictOccurrence view)).extract =
                  raw.extract view.span.start view.span.stop := by
                change view.cursor.bytes.extract view.span.start view.span.stop =
                  raw.extract view.span.start view.span.stop
                rw [sourceBytes]
              have restrictedBytes : (restrictOccurrence view).bytes = view.bytes := rfl
              have restrictedInputs : (restrictOccurrence view).inputs = view.inputs := rfl
              have restrictedOutputs : (restrictOccurrence view).outputs = view.outputs := rfl
              have restrictedSapling : (restrictOccurrence view).sapling = view.sapling := rfl
              have restrictedSourceBytes : (restrictOccurrence view).cursor.bytes = raw := by
                change view.cursor.bytes = raw
                exact sourceBytes
              have admission : DTOAdmission (fields view) := by
                simpa [DTOAdmission, fields, Body.outputs, Body.sapling, Body.orchard, Body.ironwood,
                  V6.View.outputs, V6.View.sapling, V6.View.orchard, V6.View.ironwood,
                  restrictOccurrence, V6.View.replaceSource, V5.View.replaceSource] using lift.down
              refine ⟨view, {
                source := source
                indexed := selected
                admission := admission
                transactionId := ?_
                authorizationDigest := ?_
                version := rfl
                overwintered := rfl
                groupId := rfl
                branchId := rfl
                lockTime := rfl
                expiryHeight := rfl
                rawSize := rfl
                inputs := ?_
                outputs := ?_
                joinSplits := rfl
                saplingBalance := rfl
                saplingSpends := ?_
                saplingCommitments := rfl
                orchard := rfl
                ironwood := rfl }⟩
              · change roles.transactionId index
                    (Scope.ofView index (restrictOccurrence view)).extract =
                    roles.transactionId index (raw.extract view.span.start view.span.stop)
                rw [originalSlice]
              · change some (roles.authorizationDigest index
                    (Scope.ofView index (restrictOccurrence view)).extract) =
                    some (roles.authorizationDigest index (raw.extract view.span.start view.span.stop))
                rw [originalSlice]
              · simp [assemble, assembleDigests, fields, Body.transparentInputs, Body.bytes, Body.inputs, V6.View.bytes,
                  sourceTransparentInputs, restrictedInputs, restrictedSourceBytes]
              · simp [assemble, assembleDigests, fields, Body.transparentOutputs, Body.bytes, Body.outputs, V6.View.bytes,
                  sourceTransparentOutputs, restrictedOutputs, restrictedSourceBytes]
              · cases anchor : view.sapling.anchor with
                | none =>
                    have spendsEmpty : view.sapling.spends = [] := admission.2.1 anchor
                    simp [assemble, assembleDigests, fields, Body.saplingSpends, Body.sapling, sourceSaplingSpends,
                      restrictedSapling, anchor, spendsEmpty]
                | some anchor =>
                    simp [assemble, assembleDigests, fields, Body.saplingSpends, Body.sapling, sourceSaplingSpends,
                      restrictedSapling, anchor]


/-- A caller that has already selected the V6 occurrence obtains its
field-level actual-record relation for that same view, rather than merely for
an existentially chosen byte-equal occurrence. -/
theorem assembleAt_success_actualRecord_at {roles : Roles} {raw : ByteArray}
    {block : Zcash.Block.Supported.View} {index : Nat} {view : V6.View}
    {transaction : Zcash.Validation.Historical.Transaction}
    (source : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ block
      { bytes := raw, position := raw.size, limit := raw.size })
    (selected : block.transactions[index]? = some (.v6 view))
    (accepted : assembleAt roles block index = .ok transaction) :
    ActualRecord roles raw block index view transaction := by
  obtain ⟨selectedView, actual⟩ := assembleAt_success_actualRecord source accepted
  have same : (.v6 selectedView : Zcash.Transaction.Supported.View) = .v6 view :=
    Option.some.inj (actual.indexed.symm.trans selected)
  cases same
  exact actual
/-- The actual Orchard bundle drives the exact existing historical flag
rejection stage when its cross-address bit is set. -/
theorem ActualRecord.orchard_bit2_rejected_by_historical_check
    {roles : Roles} {raw : ByteArray} {block : Zcash.Block.Supported.View} {index : Nat}
    {view : V6.View} {transaction : Zcash.Validation.Historical.Transaction}
    (actual : ActualRecord roles raw block index view transaction)
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (present : view.orchard.tail = some tail) (bit2 : tail.flags.toNat / 4 % 2 = 1) :
    transaction.orchard.map (·.enableCrossAddress) = some true ∧
      orchardCrossAddressCheck transaction = .error .transactionShape := by
  simp [actual.orchard, sourceComponentBundle, present, bit2, Body.enableCrossAddress,
    orchardCrossAddressCheck, require]

/-- Ironwood's same source bit is retained. The existing Orchard check
depends on Orchard's own admissible flags, even when both pools are present. -/
theorem ActualRecord.ironwood_bit2_passes_orchard_check
    {roles : Roles} {raw : ByteArray} {block : Zcash.Block.Supported.View} {index : Nat}
    {view : V6.View} {transaction : Zcash.Validation.Historical.Transaction}
    (actual : ActualRecord roles raw block index view transaction)
    {tail : Zcash.Pools.Orchard.WireV5.Tail.View}
    (orchardFlags : OrchardContextualFlags (fields view))
    (present : view.ironwood.tail = some tail) (bit2 : tail.flags.toNat / 4 % 2 = 1) :
    orchardCrossAddressCheck transaction = .ok () ∧
      transaction.ironwood.map (·.enableCrossAddress) = some true ∧
      IronwoodContextualFlags (fields view) := by
  refine ⟨?_, ?_, actual.admission.2.2.2⟩
  · cases selected : view.orchard.tail with
    | none => simp [orchardCrossAddressCheck, require, actual.orchard, sourceComponentBundle, selected]
    | some orchardTail =>
      have bounded : orchardTail.flags.toNat < 4 := by
        simpa [OrchardContextualFlags, fields, Body.orchard, componentFlagsBelow, selected] using orchardFlags
      have unset : orchardTail.flags.toNat / 4 % 2 ≠ 1 := by omega
      simp [orchardCrossAddressCheck, require, actual.orchard, sourceComponentBundle, selected,
        Body.enableCrossAddress, unset]
  · simp [actual.ironwood, sourceComponentBundle, present, bit2, Body.enableCrossAddress]
end Zcash.Validation.Historical.V6Projection
