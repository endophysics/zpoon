module

public import Lean.Elab.Tactic.Omega
public import Zcash.Transaction.SignatureDigest.V4.Proofs
public import Zcash.Validation.Historical.Proofs
public import Zcash.Validation.Historical.SupportedBlockProjectionProofs
public import Zcash.Validation.Historical.V3SignatureDigestProofs
public import Zcash.Validation.Historical.V4SignatureDigestExec

@[expose] public section

namespace Zcash.Validation.Historical.V4SignatureDigest

open Zcash.Encoding.Fields
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical.SupportedBlockProjection

attribute [local simp] bind pure Except.bind Except.pure

private theorem mapError_ok_iff {error value mapped : Type}
    (map : error → mapped) (result : Except error value) (output : value) :
    result.mapError map = .ok output ↔ result = .ok output := by
  cases result <;> simp [Except.mapError]

/-- The executable V4 admission guard is exactly the existing selected-policy
format predicate. -/
theorem v4EraAllowed_iff (prepared : Prepared) :
    v4EraAllowed prepared = true ↔ V4EraAllowed prepared := Iff.rfl

private theorem v4EraAllowed_false (prepared : Prepared)
    (allowed : v4EraAllowed prepared = false) : ¬ V4EraAllowed prepared := by
  intro admitted
  have enabled : v4EraAllowed prepared = true := (v4EraAllowed_iff prepared).mpr admitted
  simp [allowed] at enabled

/-- A transparent signature suffix is losslessly widened into the low byte of
its full raw 32-bit ZIP 243 hash-type word. -/
theorem transparentContext_rawHashType (prepared : Prepared) (rawHashType : UInt8)
    (inputIndex : Nat) (scriptCode : ByteArray) (resolved : Output) :
    (transparentContext prepared rawHashType inputIndex scriptCode resolved).rawHashType =
      UInt32.ofNat rawHashType.toNat := rfl

/-- The raw word readback is the original unsigned suffix byte, not a
canonicalized sighash mode. -/
theorem transparentContext_rawHashType_toNat (prepared : Prepared) (rawHashType : UInt8)
    (inputIndex : Nat) (scriptCode : ByteArray) (resolved : Output) :
    (transparentContext prepared rawHashType inputIndex scriptCode resolved).rawHashType.toNat =
      rawHashType.toNat := by
  change (UInt32.ofNat rawHashType.toNat).toNat = rawHashType.toNat
  apply UInt32.toNat_ofNat_of_lt
  change rawHashType.toNat < 2 ^ 32
  exact Nat.lt_trans (UInt8.toNat_lt rawHashType) (by decide)

/-- The transparent amount is copied only from the selected resolved output. -/
theorem transparentContext_target (prepared : Prepared) (rawHashType : UInt8)
    (inputIndex : Nat) (scriptCode : ByteArray) (resolved : Output) :
    (transparentContext prepared rawHashType inputIndex scriptCode resolved).target =
      .transparent inputIndex scriptCode resolved.value := rfl

/-- Transaction-wide authorization uses raw `SIGHASH_ALL` and contains no
transparent input index, script, or amount. -/
theorem authorizationContext_all_noTransparentInput (prepared : Prepared) :
    (authorizationContext prepared).rawHashType = UInt32.ofNat 1 ∧
      (authorizationContext prepared).target = .noTransparentInput := ⟨rfl, rfl⟩

/-- The explicit raw helper succeeds exactly as the core ZIP 243 relation,
after the selected policy admits a V4 envelope. -/
theorem rawDigest_iff (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V4.View) (prepared : Prepared)
    (context : Zcash.Transaction.SignatureDigest.Context)
    (source : Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next)
    (digest : Zcash.Primitives.Blake2b256.Digest) :
    rawDigest hash view prepared context = .ok digest ↔
      V4EraAllowed prepared ∧
        Zcash.Transaction.SignatureDigest.V4.DigestSpec hash view context digest := by
  cases allowed : v4EraAllowed prepared with
  | false =>
      have era : ¬ V4EraAllowed prepared := v4EraAllowed_false prepared allowed
      simp [rawDigest, requireV4Era, allowed, era]
  | true =>
      have era : V4EraAllowed prepared := (v4EraAllowed_iff prepared).mp allowed
      simpa [rawDigest, requireV4Era, allowed, mapError_ok_iff, era] using
        Zcash.Transaction.SignatureDigest.V4.digest_iff hash view context source digest

/-- The exact wrapper adds only source-interval decoding to the raw helper. -/
theorem exactDigest_iff (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (cursor : Cursor) (prepared : Prepared) (context : Zcash.Transaction.SignatureDigest.Context)
    (digest : Zcash.Primitives.Blake2b256.Digest) (view : Zcash.Transaction.V4.View) :
    exactDigest hash cursor prepared context = .ok (digest, view) ↔
      V4EraAllowed prepared ∧
        Zcash.Transaction.V4.ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
          Zcash.Transaction.SignatureDigest.V4.DigestSpec hash view context digest := by
  cases allowed : v4EraAllowed prepared with
  | false =>
      have era : ¬ V4EraAllowed prepared := v4EraAllowed_false prepared allowed
      simp [exactDigest, requireV4Era, allowed, era]
  | true =>
      have era : V4EraAllowed prepared := (v4EraAllowed_iff prepared).mp allowed
      simpa [exactDigest, requireV4Era, allowed, mapError_ok_iff, era] using
        Zcash.Transaction.SignatureDigest.V4.decodeExact_iff hash cursor context digest view

/-- Transparent execution binds the exact raw suffix byte, input ordinal,
script code, and source-resolved amount to core ZIP 243 semantics. -/
theorem transparentDigest_iff (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V4.View) (prepared : Prepared) (rawHashType : UInt8)
    (inputIndex : Nat) (scriptCode : ByteArray) (resolved : List Output)
    (source : Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next)
    (digest : Zcash.Primitives.Blake2b256.Digest) :
    transparentDigest hash view prepared rawHashType inputIndex scriptCode resolved = .ok digest ↔
      V4EraAllowed prepared ∧ ∃ output, resolved[inputIndex]? = some output ∧
        Zcash.Transaction.SignatureDigest.V4.DigestSpec hash view
          (transparentContext prepared rawHashType inputIndex scriptCode output) digest := by
  cases allowed : v4EraAllowed prepared with
  | false =>
      have era : ¬ V4EraAllowed prepared := v4EraAllowed_false prepared allowed
      simp [transparentDigest, requireV4Era, allowed, era]
  | true =>
      have era : V4EraAllowed prepared := (v4EraAllowed_iff prepared).mp allowed
      cases found : resolved[inputIndex]? with
      | none => simp [transparentDigest, requireV4Era, allowed, found, era]
      | some output =>
          simpa [transparentDigest, requireV4Era, allowed, found, mapError_ok_iff, era] using
            Zcash.Transaction.SignatureDigest.V4.digest_iff hash view
              (transparentContext prepared rawHashType inputIndex scriptCode output) source digest

/-- The authorization-facing spend wrapper preserves the exact resolved-output
list produced by ordered UTXO spending. -/
theorem transparentDigestAtSpend_success
    (hash : Zcash.Primitives.Blake2b256.Interpretation) (view : Zcash.Transaction.V4.View)
    (prepared : Prepared) (rawHashType : UInt8) (inputIndex : Nat) (scriptCode : ByteArray)
    (consensus : Zcash.Network.Historical.Consensus) (height : Nat) (transaction : Transaction)
    (table after : UtxoTable) (resolved : List Output) (total : Int) (spentCoinbase : Bool)
    (spent : spendInputs consensus height transaction table transaction.inputs =
      .ok (after, resolved, total, spentCoinbase))
    (calculated : transparentDigest hash view prepared rawHashType inputIndex scriptCode resolved =
      .ok digest) :
    transparentDigestAtSpend hash view prepared rawHashType inputIndex scriptCode consensus height
      transaction table = .ok digest := by
  simp [transparentDigestAtSpend, Except.mapError, spent, calculated]

/-- The ordinary wrapper starts from the actual fold immediately before its
transaction, rather than a caller-selected UTXO table. -/
theorem transparentDigestAtOrdinary_success
    (hash : Zcash.Primitives.Blake2b256.Interpretation) (view : Zcash.Transaction.V4.View)
    (prepared : Prepared) (rawHashType : UInt8) (inputIndex : Nat) (scriptCode : ByteArray)
    (state : State) (before : Fold) (transaction : Transaction) (after : UtxoTable)
    (resolved : List Output) (total : Int) (spentCoinbase : Bool)
    (spent : spendInputs state.profile.consensus (state.height + 1) transaction before.utxos
      transaction.inputs = .ok (after, resolved, total, spentCoinbase))
    (calculated : transparentDigest hash view prepared rawHashType inputIndex scriptCode resolved =
      .ok digest) :
    transparentDigestAtOrdinary hash view prepared rawHashType inputIndex scriptCode state before
      transaction = .ok digest := by
  simpa [transparentDigestAtOrdinary] using transparentDigestAtSpend_success hash view prepared
    rawHashType inputIndex scriptCode state.profile.consensus (state.height + 1) transaction before.utxos
    after resolved total spentCoinbase spent calculated

/-- The tagged V4 projection preserves each transparent input at its exact
ordinal, including its selected outpoint and sequence. -/
theorem TransactionField.v4_inputs_binding {digests : Digests}
    {view : Zcash.Transaction.V4.View} {transaction : Transaction}
    (field : TransactionField digests (.v4 view) transaction) :
    transaction.inputs = view.inputs.map (fun input =>
      { point := input.previousOutput
        sequence := input.sequence.toNat
        scriptSig := input.scriptSig.extract view.cursor.bytes }) := by
  obtain ⟨_, _, _, _, _, inputs, _, _, _, _, _, _, _, _, _⟩ :=
    TransactionField.v4_fields_binding field
  exact inputs

/-- The V4 wire input and projected DTO input coincide at the requested
ordinal; this is the bridge used before source UTXO resolution. -/
theorem TransactionField.v4_input_at {digests : Digests}
    {view : Zcash.Transaction.V4.View} {transaction : Transaction} {index : Nat}
    {wireInput : Zcash.Transaction.Transparent.Wire.InputView}
    (field : TransactionField digests (.v4 view) transaction)
    (selected : view.inputs[index]? = some wireInput) :
    ∃ dtoInput, ProjectedV4InputAt view transaction index wireInput dtoInput := by
  let dtoInput : TxInput :=
    { point := wireInput.previousOutput
      sequence := wireInput.sequence.toNat
      scriptSig := wireInput.scriptSig.extract view.cursor.bytes }
  refine ⟨dtoInput, selected, ?_, rfl, rfl, rfl⟩
  rw [TransactionField.v4_inputs_binding field]
  simp [dtoInput, selected]

/-- Recover the tagged V4 transaction and its same-ordinal projected DTO from
the original complete-block source relation. -/
theorem V4BlockOccurrence.of_block {digests : Digests} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {blockView : Zcash.Block.Supported.View}
    {transactionIndex : Nat} {view : Zcash.Transaction.V4.View}
    (source : SourceSupportedBlockFields digests ⟨raw, 0, raw.size⟩ block blockView)
    (indexed : blockView.transactions[transactionIndex]? = some (.v4 view)) :
    ∃ transaction, V4BlockOccurrence digests raw block blockView transactionIndex view transaction := by
  obtain ⟨wire, fields, blockEq⟩ := source
  obtain ⟨transaction, projected, field⟩ := fields.at indexed
  exact ⟨transaction, ⟨⟨wire, fields, blockEq⟩, indexed, projected, field⟩⟩

/-- Restrict a V4 view to its grammar-derived transaction interval before
asking a signing relation to claim exact original bytes. -/
def restrictedV4View (view : Zcash.Transaction.V4.View) : Zcash.Transaction.V4.View :=
  view.replaceSource { view.cursor with limit := view.span.stop }

/-- The source view in a tagged block occurrence is exact on its transaction
interval, not a reconstructed DTO serialization. -/
theorem V4BlockOccurrence.restricted_v4_wire {digests : Digests} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {blockView : Zcash.Block.Supported.View}
    {transactionIndex : Nat} {view : Zcash.Transaction.V4.View} {transaction : Transaction}
    (occurrence : V4BlockOccurrence digests raw block blockView transactionIndex view transaction) :
    Zcash.Transaction.V4.ViewWireSpec (restrictedCursor (.v4 view))
      (view.replaceSource (restrictedCursor (.v4 view)))
      { restrictedCursor (.v4 view) with position := (restrictedCursor (.v4 view)).limit } := by
  obtain ⟨blockWire, _, _⟩ := occurrence.source
  simpa [Zcash.Transaction.Supported.ViewWireSpec, restrictedView,
    Zcash.Transaction.Supported.View.withCursor] using
    restrictedView_wire_of_block blockWire occurrence.indexed

/-- Recast the occurrence's exact original interval in the source shape used
by the transaction-wide authorization wrappers. -/
theorem V4BlockOccurrence.restricted_v4_source {digests : Digests} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {blockView : Zcash.Block.Supported.View}
    {transactionIndex : Nat} {view : Zcash.Transaction.V4.View} {transaction : Transaction}
    (occurrence : V4BlockOccurrence digests raw block blockView transactionIndex view transaction) :
    Zcash.Transaction.V4.ViewWireSpec (restrictedV4View view).cursor (restrictedV4View view)
      (restrictedV4View view).next := by
  simpa [restrictedV4View, restrictedCursor, Zcash.Transaction.Supported.View.cursor,
    Zcash.Transaction.Supported.View.span, Zcash.Transaction.V4.View.replaceSource,
    Zcash.Transaction.V4.View.next] using V4BlockOccurrence.restricted_v4_wire occurrence


/-- The projected transaction hash and size are tied to precisely the V4
source interval used by the digest view. -/
theorem V4BlockOccurrence.original_binding {digests : Digests} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {blockView : Zcash.Block.Supported.View}
    {transactionIndex : Nat} {view : Zcash.Transaction.V4.View} {transaction : Transaction}
    (occurrence : V4BlockOccurrence digests raw block blockView transactionIndex view transaction) :
    view.span.extract view.cursor.bytes =
        Zcash.Validation.Historical.LegacyProjection.originalBytes (restrictedCursor (.v4 view)) ∧
      transaction.hash = digests.transactionId
        (Zcash.Validation.Historical.LegacyProjection.originalBytes (restrictedCursor (.v4 view))) ∧
      transaction.rawSize =
        (Zcash.Validation.Historical.LegacyProjection.originalBytes (restrictedCursor (.v4 view))).size :=
  transaction_binding occurrence.field

/-- The existing block-index bridge identifies the V4 digest view as an actual
transaction occurrence in the supplied original block. -/
theorem V4BlockOccurrence.atBlockIndex {digests : Digests} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {blockView : Zcash.Block.Supported.View}
    {transactionIndex : Nat} {view : Zcash.Transaction.V4.View} {transaction : Transaction}
    (occurrence : V4BlockOccurrence digests raw block blockView transactionIndex view transaction) :
    Zcash.Validation.Historical.SupportedProjection.AtBlockIndex Zcash.Block.Supported.Occurs
      digests.transactionId raw transactionIndex
      (Zcash.Transaction.Supported.View.v4 view).span transaction := by
  obtain ⟨projected, projectedAt, indexed⟩ :=
    atBlockIndex_binding occurrence.source occurrence.indexed
  have same : projected = transaction := by
    simpa [occurrence.projected] using projectedAt.symm
  simpa [same] using indexed

/-- A source-valid nonempty V4 JoinSplit vector carries its one real
transaction-level authorization tail. -/
theorem ViewWireSpec.real_joinSplit_authorization {cursor next : Cursor}
    {view : Zcash.Transaction.V4.View}
    (source : Zcash.Transaction.V4.ViewWireSpec cursor view next)
    (nonempty : view.joinSplits ≠ []) : RealJoinSplitAuthorization view := by
  cases joins : view.joinSplits with
  | nil => exact (nonempty joins).elim
  | cons head tail =>
      have present : view.authorization.isSome :=
        source.authorization_iff_nonempty.mpr (by simp [joins])
      cases authorization : view.authorization with
      | none => simp [authorization] at present
      | some value => exact ⟨head, tail, value, joins, authorization⟩

/-- A source-valid V4 binding signature exists exactly for nonempty Sapling
collections, including the output-only case. -/
theorem ViewWireSpec.real_binding_authorization {cursor next : Cursor}
    {view : Zcash.Transaction.V4.View}
    (source : Zcash.Transaction.V4.ViewWireSpec cursor view next)
    (active : view.spends ≠ [] ∨ view.saplingOutputs ≠ []) :
    RealBindingAuthorization view := by
  refine ⟨active, source.binding_iff_nonempty.mpr ?_⟩
  rcases active with spends | outputs
  · cases hs : view.spends with
    | nil => exact (spends hs).elim
    | cons spend rest =>
        simp only [List.length_cons]
        omega
  · cases ho : view.saplingOutputs with
    | nil => exact (outputs ho).elim
    | cons output rest =>
        simp only [List.length_cons]
        omega

/-- The exact V4 source projection preserves a nonempty JoinSplit vector in
the same historical DTO that the local authorization binding addresses. -/
theorem V4BlockOccurrence.dto_joinSplits_nonempty {digests : Digests} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {blockView : Zcash.Block.Supported.View}
    {transactionIndex : Nat} {view : Zcash.Transaction.V4.View} {transaction : Transaction}
    (occurrence : V4BlockOccurrence digests raw block blockView transactionIndex view transaction)
    (nonempty : view.joinSplits ≠ []) : transaction.joinSplits ≠ [] := by
  obtain ⟨_, _, _, _, _, _, _, joins, _, _, _, _, _, _, _⟩ :=
    TransactionField.v4_fields_binding occurrence.field
  rw [joins]
  cases present : view.joinSplits with
  | nil => exact (nonempty present).elim
  | cons head tail => simp

/-- In a tagged V4 block occurrence, the restricted exact source view has a
real JoinSplit authorization tail and the projected DTO keeps the same use. -/
theorem V4BlockOccurrence.real_joinSplit_authorization_and_dto
    {digests : Digests} {raw : ByteArray} {block : Zcash.Primitives.Historical.Block}
    {blockView : Zcash.Block.Supported.View} {transactionIndex : Nat}
    {view : Zcash.Transaction.V4.View} {transaction : Transaction}
    (occurrence : V4BlockOccurrence digests raw block blockView transactionIndex view transaction)
    (nonempty : view.joinSplits ≠ []) :
    RealJoinSplitAuthorization (restrictedV4View view) ∧ transaction.joinSplits ≠ [] := by
  constructor
  · simpa [restrictedV4View, restrictedCursor, Zcash.Transaction.Supported.View.cursor,
      Zcash.Transaction.Supported.View.span, Zcash.Transaction.V4.View.replaceSource] using
      ViewWireSpec.real_joinSplit_authorization
        (V4BlockOccurrence.restricted_v4_wire occurrence)
        (by simpa [restrictedV4View, Zcash.Transaction.V4.View.replaceSource] using nonempty)
  · exact V4BlockOccurrence.dto_joinSplits_nonempty occurrence nonempty

/-- A source-derived V4 transaction cannot retain an encoded nonzero Sapling
balance when both source action collections are absent. -/
theorem V4BlockOccurrence.zero_balance_of_no_sapling_actions
    {digests : Digests} {raw : ByteArray} {block : Zcash.Primitives.Historical.Block}
    {blockView : Zcash.Block.Supported.View} {transactionIndex : Nat}
    {view : Zcash.Transaction.V4.View} {transaction : Transaction}
    {consensus : Zcash.Network.Historical.Consensus}
    (occurrence : V4BlockOccurrence digests raw block blockView transactionIndex view transaction)
    (sourceBalance : SourceSaplingBalance consensus transaction)
    (noSpends : view.spends = []) (noOutputs : view.saplingOutputs = []) :
    view.saplingBalance = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, balance, spends, outputs, _, _, _, _⟩ :=
    TransactionField.v4_fields_binding occurrence.field
  have spentEmpty : transaction.saplingSpends = [] := by
    rw [spends, noSpends]
    rfl
  have outputsEmpty : transaction.saplingCommitments = [] := by
    rw [outputs, noOutputs]
    rfl
  obtain ⟨_, _, valid⟩ := sourceBalance
  simpa [spentEmpty, outputsEmpty, balance] using valid

/-- One transaction-wide no-input digest is returned only when its caller has
established a real JoinSplit authorization, and it is fixed to raw ALL. -/
theorem joinSplitDigest_iff (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V4.View) (prepared : Prepared)
    (source : Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next)
    (digest : Zcash.Primitives.Blake2b256.Digest) :
    joinSplitDigest hash view prepared = .ok digest ↔
      V4EraAllowed prepared ∧ RealJoinSplitAuthorization view ∧
        Zcash.Transaction.SignatureDigest.V4.DigestSpec hash view
          (authorizationContext prepared) digest := by
  cases allowed : v4EraAllowed prepared with
  | false =>
      have era : ¬ V4EraAllowed prepared := v4EraAllowed_false prepared allowed
      simp [joinSplitDigest, requireV4Era, allowed, era]
  | true =>
      have era : V4EraAllowed prepared := (v4EraAllowed_iff prepared).mp allowed
      cases joins : view.joinSplits with
      | nil =>
          cases authorization : view.authorization <;>
            simp [joinSplitDigest, requireV4Era, allowed, joins, RealJoinSplitAuthorization, era]
      | cons head tail =>
          cases authorization : view.authorization with
          | none => simp [joinSplitDigest, requireV4Era, allowed, joins, authorization,
              RealJoinSplitAuthorization, era]
          | some value =>
              have real : RealJoinSplitAuthorization view := ⟨head, tail, value, joins, authorization⟩
              simpa [joinSplitDigest, requireV4Era, authorizationDigest, rawDigest, allowed, joins,
                authorization, mapError_ok_iff, real, era] using
                Zcash.Transaction.SignatureDigest.V4.digest_iff hash view
                  (authorizationContext prepared) source digest

/-- A selected Sapling Spend establishes only a use-site obligation: the
transaction-wide no-input context itself contains no Spend index. -/
theorem spendAuthDigest_iff (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V4.View) (prepared : Prepared) (spendIndex : Nat)
    (source : Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next)
    (digest : Zcash.Primitives.Blake2b256.Digest) :
    spendAuthDigest hash view prepared spendIndex = .ok digest ↔
      V4EraAllowed prepared ∧ RealSpendAuthorization view spendIndex ∧
        Zcash.Transaction.SignatureDigest.V4.DigestSpec hash view
          (authorizationContext prepared) digest := by
  cases allowed : v4EraAllowed prepared with
  | false =>
      have era : ¬ V4EraAllowed prepared := v4EraAllowed_false prepared allowed
      simp [spendAuthDigest, requireV4Era, allowed, era]
  | true =>
      have era : V4EraAllowed prepared := (v4EraAllowed_iff prepared).mp allowed
      cases selected : view.spends[spendIndex]? with
      | none => simp [spendAuthDigest, requireV4Era, allowed, selected, RealSpendAuthorization, era]
      | some spend =>
          have real : RealSpendAuthorization view spendIndex := ⟨spend, selected⟩
          simpa [spendAuthDigest, requireV4Era, authorizationDigest, rawDigest, allowed, selected,
            mapError_ok_iff, real, era] using
            Zcash.Transaction.SignatureDigest.V4.digest_iff hash view
              (authorizationContext prepared) source digest

/-- A binding use accepts an output-only Sapling collection, but never invents
an obligation when both collections or the binding signature are absent. -/
theorem bindingDigest_iff (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V4.View) (prepared : Prepared)
    (source : Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next)
    (digest : Zcash.Primitives.Blake2b256.Digest) :
    bindingDigest hash view prepared = .ok digest ↔
      V4EraAllowed prepared ∧ RealBindingAuthorization view ∧
        Zcash.Transaction.SignatureDigest.V4.DigestSpec hash view
          (authorizationContext prepared) digest := by
  cases allowed : v4EraAllowed prepared with
  | false =>
      have era : ¬ V4EraAllowed prepared := v4EraAllowed_false prepared allowed
      simp [bindingDigest, requireV4Era, allowed, era]
  | true =>
      have era : V4EraAllowed prepared := (v4EraAllowed_iff prepared).mp allowed
      cases spends : view.spends <;> cases outputs : view.saplingOutputs <;>
        cases binding : view.bindingSig <;>
        simp [bindingDigest, requireV4Era, authorizationDigest, rawDigest, allowed, spends, outputs,
          binding, RealBindingAuthorization, mapError_ok_iff, era]
      · simpa [era] using Zcash.Transaction.SignatureDigest.V4.digest_iff hash view
          (authorizationContext prepared) source digest
      · simpa [era] using Zcash.Transaction.SignatureDigest.V4.digest_iff hash view
          (authorizationContext prepared) source digest
      · simpa [era] using Zcash.Transaction.SignatureDigest.V4.digest_iff hash view
          (authorizationContext prepared) source digest

/-- The common conclusion for a transaction-wide authorization digest: its
source is one exact original V4 block occurrence and its branch is the one
selected for that containing block. -/
def BlockBoundAuthorizationDigest
    {digests : Digests} {raw : ByteArray} {block : Zcash.Primitives.Historical.Block}
    {blockView : Zcash.Block.Supported.View} {transactionIndex : Nat}
    {view : Zcash.Transaction.V4.View} {transaction : Transaction} {state : State}
    {prepared : Prepared}
    (_occurrence : V4BlockOccurrence digests raw block blockView transactionIndex view transaction)
    (_preparation : V4Preparation state block prepared)
    (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (digest : Zcash.Primitives.Blake2b256.Digest) : Prop :=
  V4EraAllowed prepared ∧
    prepared.era =
      (Zcash.Upgrades.Historical.eraAt state.profile.consensus (state.height + 1)).getD .sprout ∧
      Zcash.Validation.Historical.SupportedProjection.AtBlockIndex Zcash.Block.Supported.Occurs
        digests.transactionId raw transactionIndex
        (Zcash.Transaction.Supported.View.v4 view).span transaction ∧
        Zcash.Transaction.V4.ViewWireSpec (restrictedCursor (.v4 view))
          (view.replaceSource (restrictedCursor (.v4 view)))
          { restrictedCursor (.v4 view) with position := (restrictedCursor (.v4 view)).limit } ∧
          Zcash.Transaction.SignatureDigest.V4.DigestSpec hash (restrictedV4View view)
            (authorizationContext prepared) digest

/-- Package the common exact-occurrence, selected-branch, and ZIP 243 facts
once the authorization wrapper has established its `DigestSpec`. -/
theorem blockBoundAuthorizationDigest
    {digests : Digests} {raw : ByteArray} {block : Zcash.Primitives.Historical.Block}
    {blockView : Zcash.Block.Supported.View} {transactionIndex : Nat}
    {view : Zcash.Transaction.V4.View} {transaction : Transaction} {state : State}
    {prepared : Prepared} {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {digest : Zcash.Primitives.Blake2b256.Digest}
    (occurrence : V4BlockOccurrence digests raw block blockView transactionIndex view transaction)
    (preparation : V4Preparation state block prepared)
    (specified : Zcash.Transaction.SignatureDigest.V4.DigestSpec hash (restrictedV4View view)
      (authorizationContext prepared) digest) :
    BlockBoundAuthorizationDigest occurrence preparation hash digest := by
  exact ⟨preparation.2, preparation.1.2.2.1, V4BlockOccurrence.atBlockIndex occurrence,
    V4BlockOccurrence.restricted_v4_wire occurrence, specified⟩

/-- A real JoinSplit authorization use and a successful wrapper return the
transaction-wide digest for the exact original V4 block occurrence. -/
theorem joinSplitDigest_block_binding
    {digests : Digests} {raw : ByteArray} {block : Zcash.Primitives.Historical.Block}
    {blockView : Zcash.Block.Supported.View} {transactionIndex : Nat}
    {view : Zcash.Transaction.V4.View} {transaction : Transaction} {state : State}
    {prepared : Prepared} {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {digest : Zcash.Primitives.Blake2b256.Digest}
    (occurrence : V4BlockOccurrence digests raw block blockView transactionIndex view transaction)
    (preparation : V4Preparation state block prepared)
    (authorization : RealJoinSplitAuthorization (restrictedV4View view))
    (executed : joinSplitDigest hash (restrictedV4View view) prepared = .ok digest) :
    RealJoinSplitAuthorization (restrictedV4View view) ∧
      BlockBoundAuthorizationDigest occurrence preparation hash digest := by
  refine ⟨authorization, blockBoundAuthorizationDigest occurrence preparation ?_⟩
  exact ((joinSplitDigest_iff hash (restrictedV4View view) prepared
    (V4BlockOccurrence.restricted_v4_source occurrence) digest).mp executed).2.2

/-- A real indexed Spend authorization use and a successful wrapper return the
transaction-wide digest for the exact original V4 block occurrence. -/
theorem spendAuthDigest_block_binding
    {digests : Digests} {raw : ByteArray} {block : Zcash.Primitives.Historical.Block}
    {blockView : Zcash.Block.Supported.View} {transactionIndex : Nat}
    {view : Zcash.Transaction.V4.View} {transaction : Transaction} {state : State}
    {prepared : Prepared} {spendIndex : Nat}
    {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {digest : Zcash.Primitives.Blake2b256.Digest}
    (occurrence : V4BlockOccurrence digests raw block blockView transactionIndex view transaction)
    (preparation : V4Preparation state block prepared)
    (authorization : RealSpendAuthorization (restrictedV4View view) spendIndex)
    (executed : spendAuthDigest hash (restrictedV4View view) prepared spendIndex = .ok digest) :
    RealSpendAuthorization (restrictedV4View view) spendIndex ∧
      BlockBoundAuthorizationDigest occurrence preparation hash digest := by
  refine ⟨authorization, blockBoundAuthorizationDigest occurrence preparation ?_⟩
  exact ((spendAuthDigest_iff hash (restrictedV4View view) prepared spendIndex
    (V4BlockOccurrence.restricted_v4_source occurrence) digest).mp executed).2.2

/-- A real Sapling binding authorization use and a successful wrapper return
the transaction-wide digest for the exact original V4 block occurrence. -/
theorem bindingDigest_block_binding
    {digests : Digests} {raw : ByteArray} {block : Zcash.Primitives.Historical.Block}
    {blockView : Zcash.Block.Supported.View} {transactionIndex : Nat}
    {view : Zcash.Transaction.V4.View} {transaction : Transaction} {state : State}
    {prepared : Prepared} {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {digest : Zcash.Primitives.Blake2b256.Digest}
    (occurrence : V4BlockOccurrence digests raw block blockView transactionIndex view transaction)
    (preparation : V4Preparation state block prepared)
    (authorization : RealBindingAuthorization (restrictedV4View view))
    (executed : bindingDigest hash (restrictedV4View view) prepared = .ok digest) :
    RealBindingAuthorization (restrictedV4View view) ∧
      BlockBoundAuthorizationDigest occurrence preparation hash digest := by
  refine ⟨authorization, blockBoundAuthorizationDigest occurrence preparation ?_⟩
  exact ((bindingDigest_iff hash (restrictedV4View view) prepared
    (V4BlockOccurrence.restricted_v4_source occurrence) digest).mp executed).2.2


/-- The end-to-end transparent binding composes a tagged original V4 block
occurrence, the selected policy branch, the preceding ordinary fold, ordered
source UTXO resolution, and explicit script-context fidelity. -/
theorem transparentDigest_block_ordinary_binding
    {digests : Digests} {raw : ByteArray} {block : Zcash.Primitives.Historical.Block}
    {blockView : Zcash.Block.Supported.View} {transactionIndex : Nat}
    {view : Zcash.Transaction.V4.View} {transaction : Transaction}
    {state : State} {prepared : Prepared} {before : Fold} {inputIndex : Nat}
    {wireInput : Zcash.Transaction.Transparent.Wire.InputView}
    {hash : Zcash.Primitives.Blake2b256.Interpretation} {rawHashType : UInt8}
    {scriptCode : ByteArray} {scriptFidelity : ScriptContextFidelity}
    {after : UtxoTable} {previous : List Output} {total : Int} {spentCoinbase : Bool}
    {digest : Zcash.Primitives.Blake2b256.Digest}
    (occurrence : V4BlockOccurrence digests raw block blockView transactionIndex view transaction)
    (preparation : V4Preparation state block prepared)
    (prefixSource : Zcash.Validation.Historical.V3SignatureDigest.OrdinaryPrefix
      state block prepared transactionIndex before)
    (tableIndexed : SourceUtxoIndex before.utxos)
    (wireSelected : view.inputs[inputIndex]? = some wireInput)
    (faithful : scriptFidelity transaction inputIndex scriptCode)
    (spent : spendInputs state.profile.consensus (state.height + 1) transaction before.utxos
      transaction.inputs = .ok (after, previous, total, spentCoinbase))
    (executed : transparentDigestAtOrdinary hash (restrictedV4View view) prepared rawHashType inputIndex
      scriptCode state before transaction = .ok digest) :
    ∃ coinbase ordinary suffix start dtoInput resolved,
      block.transactions = coinbase :: ordinary ++ transaction :: suffix ∧
        transactionIndex = ordinary.length + 1 ∧
          Zcash.Validation.Historical.V3SignatureDigest.initialOrdinaryFold state coinbase = .ok start ∧
            applyOrdinaries state (Zcash.Upgrades.Historical.policy
              state.profile.consensus (state.height + 1) prepared.era)
              (state.height + 1) block.time start ordinary = .ok before ∧
              ProjectedV4InputAt view transaction inputIndex wireInput dtoInput ∧
                SourceSpentInputAt state.profile.consensus (state.height + 1) before.utxos
                  transaction.inputs after previous total inputIndex dtoInput resolved ∧
                  scriptFidelity transaction inputIndex scriptCode ∧
                    prepared.era =
                      (Zcash.Upgrades.Historical.eraAt state.profile.consensus
                        (state.height + 1)).getD .sprout ∧
                    V4EraAllowed prepared ∧
                    Zcash.Transaction.SignatureDigest.V4.DigestSpec hash (restrictedV4View view)
                      (transparentContext prepared rawHashType inputIndex scriptCode resolved) digest ∧
                    Zcash.Validation.Historical.SupportedProjection.AtBlockIndex
                      Zcash.Block.Supported.Occurs digests.transactionId raw transactionIndex
                      (Zcash.Transaction.Supported.View.v4 view).span transaction ∧
                    Zcash.Transaction.V4.ViewWireSpec (restrictedCursor (.v4 view))
                      (view.replaceSource (restrictedCursor (.v4 view)))
                      { restrictedCursor (.v4 view) with
                        position := (restrictedCursor (.v4 view)).limit } ∧
                    view.span.extract view.cursor.bytes =
                      Zcash.Validation.Historical.LegacyProjection.originalBytes
                        (restrictedCursor (.v4 view)) ∧
                    transaction.hash = digests.transactionId
                      (Zcash.Validation.Historical.LegacyProjection.originalBytes
                        (restrictedCursor (.v4 view))) ∧
                    transaction.rawSize =
                      (Zcash.Validation.Historical.LegacyProjection.originalBytes
                        (restrictedCursor (.v4 view))).size := by
  rcases prefixSource with ⟨coinbase, ordinary, selectedTransaction, suffix, start, blockEq,
    selectedAt, indexEq, startEq, folded⟩
  have selectedEq : selectedTransaction = transaction := by
    simpa [occurrence.projected] using selectedAt.symm
  subst selectedTransaction
  obtain ⟨dtoInput, dtoSource⟩ := TransactionField.v4_input_at occurrence.field wireSelected
  obtain ⟨resolved, resolvedSource⟩ :=
    Zcash.Validation.Historical.V3SignatureDigest.spendInputs_success_resolvedAt
      state.profile.consensus (state.height + 1) transaction before.utxos after previous total spentCoinbase
      inputIndex dtoInput tableIndexed spent dtoSource.2.1
  have restrictedSource : Zcash.Transaction.V4.ViewWireSpec (restrictedV4View view).cursor
      (restrictedV4View view) (restrictedV4View view).next :=
    V4BlockOccurrence.restricted_v4_source occurrence
  have direct : transparentDigest hash (restrictedV4View view) prepared rawHashType inputIndex scriptCode
      previous = .ok digest := by
    simpa [transparentDigestAtOrdinary, transparentDigestAtSpend, Except.mapError, spent] using executed
  obtain ⟨_, output, outputAt, digestSpec⟩ :=
    (transparentDigest_iff hash (restrictedV4View view) prepared rawHashType inputIndex scriptCode previous
      restrictedSource digest).mp direct
  have outputEq : output = resolved := by
    simpa [resolvedSource.2.2.1] using outputAt.symm
  subst output
  obtain ⟨originalBytes, hashBinding, sizeBinding⟩ := V4BlockOccurrence.original_binding occurrence
  have selectedEra :
      prepared.era =
        (Zcash.Upgrades.Historical.eraAt state.profile.consensus (state.height + 1)).getD .sprout :=
    preparation.1.2.2.1
  refine ⟨coinbase, ordinary, suffix, start, dtoInput, resolved, blockEq, indexEq, startEq, folded,
    dtoSource, resolvedSource, faithful, selectedEra, preparation.2, digestSpec,
    V4BlockOccurrence.atBlockIndex occurrence, V4BlockOccurrence.restricted_v4_wire occurrence,
    originalBytes, hashBinding, sizeBinding⟩

end Zcash.Validation.Historical.V4SignatureDigest
