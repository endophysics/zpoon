module

public import Zcash.Transaction.SignatureDigest.V3.Proofs
public import Zcash.Transaction.V3.SourceBytesProofs
public import Zcash.Validation.Historical.Proofs
public import Zcash.Validation.Historical.SupportedBlockProjectionProofs
public import Zcash.Validation.Historical.V3SignatureDigestExec

@[expose] public section

namespace Zcash.Validation.Historical.V3SignatureDigest

open Zcash.Encoding.Fields
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical.SupportedBlockProjection


attribute [local simp] bind pure Except.bind Except.pure

private theorem mapError_ok_iff {error value mapped : Type}
    (map : error → mapped) (result : Except error value) (output : value) :
    result.mapError map = .ok output ↔ result = .ok output := by
  cases result <;> simp [Except.mapError]

private theorem era_not_overwinter_bool (era : Era) (different : era ≠ .overwinter) :
    (era != .overwinter) = true := by
  cases era <;> first | rfl | exact (different rfl).elim


/-- A transparent signature byte is represented losslessly as the low byte of
the raw 32-bit hash-type word. -/
theorem transparentContext_rawHashType (prepared : Prepared) (rawHashType : UInt8)
    (inputIndex : Nat) (scriptCode : ByteArray) (resolved : Output) :
    (transparentContext prepared rawHashType inputIndex scriptCode resolved).rawHashType =
      UInt32.ofNat rawHashType.toNat := rfl

/-- The widening in `transparentContext` is a zero extension, not a
normalization: reading the raw word returns the original unsigned byte. -/
theorem transparentContext_rawHashType_toNat (prepared : Prepared) (rawHashType : UInt8)
    (inputIndex : Nat) (scriptCode : ByteArray) (resolved : Output) :
    (transparentContext prepared rawHashType inputIndex scriptCode resolved).rawHashType.toNat =
      rawHashType.toNat := by
  change (UInt32.ofNat rawHashType.toNat).toNat = rawHashType.toNat
  apply UInt32.toNat_ofNat_of_lt
  change rawHashType.toNat < 2 ^ 32
  exact Nat.lt_trans (UInt8.toNat_lt rawHashType) (by decide)

/-- The transparent target takes its amount only from the resolved output. -/
theorem transparentContext_target (prepared : Prepared) (rawHashType : UInt8)
    (inputIndex : Nat) (scriptCode : ByteArray) (resolved : Output) :
    (transparentContext prepared rawHashType inputIndex scriptCode resolved).target =
      .transparent inputIndex scriptCode resolved.value := rfl

/-- Successful transparent execution is exactly core digest semantics for the
resolved output at the requested input ordinal. -/
theorem transparentDigest_iff (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V3.View) (prepared : Prepared) (rawHashType : UInt8)
    (inputIndex : Nat) (scriptCode : ByteArray) (resolved : List Output)
    (source : Zcash.Transaction.V3.ViewWireSpec view.cursor view view.next)
    (digest : Zcash.Primitives.Blake2b256.Digest) :
    transparentDigest hash view prepared rawHashType inputIndex scriptCode resolved = .ok digest ↔
      prepared.era = .overwinter ∧ ∃ output, resolved[inputIndex]? = some output ∧
        Zcash.Transaction.SignatureDigest.V3.DigestSpec hash view
          (transparentContext prepared rawHashType inputIndex scriptCode output) digest := by
  by_cases overwinter : prepared.era = .overwinter
  · unfold transparentDigest
    rw [overwinter]
    have notEra : ¬ (Era.overwinter != Era.overwinter) = true := by
      intro actual
      contradiction
    cases found : resolved[inputIndex]? with
    | none => simp [transparentDigest, notEra, found]
    | some output =>
        have core :=
          Zcash.Transaction.SignatureDigest.V3.digest_iff hash view
            (transparentContext prepared rawHashType inputIndex scriptCode output) source digest
        simpa [transparentDigest, notEra, found, mapError_ok_iff] using core
  · have era : (prepared.era != .overwinter) = true :=
      era_not_overwinter_bool prepared.era overwinter
    simp [transparentDigest, era, overwinter]

/-- The authorization-facing spend wrapper retains exactly the successful
resolved-output list that its following transparent digest consumes. -/
theorem transparentDigestAtSpend_success
    (hash : Zcash.Primitives.Blake2b256.Interpretation) (view : Zcash.Transaction.V3.View)
    (prepared : Prepared) (rawHashType : UInt8) (inputIndex : Nat) (scriptCode : ByteArray)
    (consensus : Zcash.Network.Historical.Consensus) (height : Nat) (transaction : Transaction)
    (table after : UtxoTable)
    (resolved : List Output) (total : Int) (spentCoinbase : Bool)
    (spent : spendInputs consensus height transaction table transaction.inputs =
      .ok (after, resolved, total, spentCoinbase))
    (calculated : transparentDigest hash view prepared rawHashType inputIndex scriptCode resolved = .ok digest) :
    transparentDigestAtSpend hash view prepared rawHashType inputIndex scriptCode consensus height
      transaction table = .ok digest := by
  simp [transparentDigestAtSpend, Except.mapError, spent, calculated]

/-- The ordinary specialization uses precisely the fold table immediately
before the current transaction. -/
theorem transparentDigestAtOrdinary_success
    (hash : Zcash.Primitives.Blake2b256.Interpretation) (view : Zcash.Transaction.V3.View)
    (prepared : Prepared) (rawHashType : UInt8) (inputIndex : Nat) (scriptCode : ByteArray)
    (state : State) (before : Fold) (transaction : Transaction) (after : UtxoTable)
    (resolved : List Output) (total : Int) (spentCoinbase : Bool)
    (spent : spendInputs state.profile.consensus (state.height + 1) transaction before.utxos transaction.inputs =
      .ok (after, resolved, total, spentCoinbase))
    (calculated : transparentDigest hash view prepared rawHashType inputIndex scriptCode resolved = .ok digest) :
    transparentDigestAtOrdinary hash view prepared rawHashType inputIndex scriptCode state before transaction =
      .ok digest := by
  simpa [transparentDigestAtOrdinary] using transparentDigestAtSpend_success hash view prepared
    rawHashType inputIndex scriptCode state.profile.consensus (state.height + 1) transaction before.utxos
    after resolved total spentCoinbase spent calculated

/-- The source spent-input relation retains the resolved output at every valid
input ordinal, together with the UTXO table reached after deleting predecessors. -/
theorem SourceSpentInputs.resolvedAt (consensus : Zcash.Network.Historical.Consensus) (height : Nat)
    (table after : UtxoTable) (inputs : List TxInput) (previous : List Output)
    (total : Int) (index : Nat)
    (input : TxInput) (source : SourceSpentInputs consensus height table inputs after previous total)
    (selected : inputs[index]? = some input) :
    ∃ output, SourceSpentInputAt consensus height table inputs after previous total index input output := by
  induction inputs generalizing table after previous total index input with
  | nil => simp at selected
  | cons head tail induction =>
      rcases source with ⟨utxo, later, previousTail, priorTotal, origin, mature, tailSource, added,
        afterEq, previousEq⟩
      cases index with
      | zero =>
          have selectedHead : input = head := by simpa using selected.symm
          subst input
          refine ⟨utxo.output, ?_⟩
          refine ⟨?_, by simp, by simp [previousEq], utxo, ?_, rfl⟩
          · exact ⟨utxo, later, previousTail, priorTotal, origin, mature, tailSource, added,
              afterEq, previousEq⟩
          · exact ⟨rfl, origin⟩
      | succ index =>
          have selectedTail : tail[index]? = some input := by simpa using selected
          obtain ⟨output, resolved⟩ := induction (table := table.erase head.point) (after := later)
            (previous := previousTail) (total := priorTotal) (index := index) (input := input)
            tailSource selectedTail
          refine ⟨output, ?_⟩
          rcases resolved with ⟨whole, inputAt, outputAt, lookup⟩
          rcases lookup with ⟨utxo', lookupAt, outputEq⟩
          refine ⟨?_, by simpa using selected, ?_, utxo', ?_, outputEq⟩
          · exact ⟨utxo, later, previousTail, priorTotal, origin, mature, tailSource, added,
              afterEq, previousEq⟩
          · simpa [previousEq] using outputAt
          · simpa [InputLookupAt] using lookupAt

/-- Successful executable input spending refines the indexed source lookup and
keeps the selected output in input order. -/
theorem spendInputs_success_resolvedAt (consensus : Zcash.Network.Historical.Consensus) (height : Nat)
    (transaction : Transaction) (table after : UtxoTable) (previous : List Output)
    (total : Int) (spentCoinbase : Bool) (index : Nat) (input : TxInput)
    (indexed : SourceUtxoIndex table)
    (accepted : spendInputs consensus height transaction table transaction.inputs =
      .ok (after, previous, total, spentCoinbase))
    (selected : transaction.inputs[index]? = some input) :
    ∃ output, SourceSpentInputAt consensus height table transaction.inputs after previous total index input output :=
  Zcash.Validation.Historical.V3SignatureDigest.SourceSpentInputs.resolvedAt
    consensus height table after transaction.inputs previous total index input
    (spendInputs_success_source consensus height transaction table after transaction.inputs previous total spentCoinbase
      indexed accepted) selected

/-- A block-projected V3 DTO retains every transparent input's exact source
outpoint, sequence, and scriptSig range at the same ordinal. -/
theorem TransactionField.v3_inputs_binding {digests : Digests}
    {view : Zcash.Transaction.V3.View} {transaction : Transaction}
    (field : TransactionField digests (.v3 view) transaction) :
    transaction.inputs = view.inputs.map (fun input =>
      { point := input.previousOutput
        sequence := input.sequence.toNat
        scriptSig := input.scriptSig.extract view.cursor.bytes }) := by
  rcases field with ⟨_, _, bounded, equal⟩
  simpa [restrictedCursor, Zcash.Transaction.Supported.View.cursor,
    Zcash.Validation.Historical.SupportedProjection.fields,
    Zcash.Validation.Historical.SupportedProjection.fieldsWithJoinSplits,
    Zcash.Validation.Historical.LegacyProjection.fieldsWithComponents] using
      congrArg Transaction.inputs equal

/-- The V3 DTO retains the same ordered JoinSplit descriptions selected by the
source view, under the established native-compatible projection. -/
theorem TransactionField.v3_joinSplits_binding {digests : Digests}
    {view : Zcash.Transaction.V3.View} {transaction : Transaction}
    (field : TransactionField digests (.v3 view) transaction) :
    transaction.joinSplits =
      view.joinSplits.map Zcash.Validation.Historical.LegacyProjection.nativeJoinSplit := by
  rcases field with ⟨_, _, bounded, equal⟩
  simpa [Zcash.Validation.Historical.SupportedProjection.fields,
    Zcash.Validation.Historical.SupportedProjection.fieldsWithJoinSplits,
    Zcash.Validation.Historical.SupportedProjection.nativeJoinSplits,
    Zcash.Validation.Historical.LegacyProjection.fieldsWithComponents] using
      congrArg Transaction.joinSplits equal

/-- A nonempty V3 source JoinSplit vector remains nonempty in the exact
projected DTO that the historical primitive plan addresses. -/
theorem V3BlockOccurrence.dto_joinSplits_nonempty {digests : Digests} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {blockView : Zcash.Block.Supported.View}
    {transactionIndex : Nat} {view : Zcash.Transaction.V3.View} {transaction : Transaction}
    (occurrence : V3BlockOccurrence digests raw block blockView transactionIndex view transaction)
    (nonempty : view.joinSplits ≠ []) : transaction.joinSplits ≠ [] := by
  rw [TransactionField.v3_joinSplits_binding occurrence.field]
  cases joins : view.joinSplits with
  | nil => exact (nonempty joins).elim
  | cons head tail => simp [joins]

/-- The selected V3 wire input and projected DTO input share one exact outpoint
at their common input index. -/
theorem TransactionField.v3_input_at {digests : Digests}
    {view : Zcash.Transaction.V3.View} {transaction : Transaction} {index : Nat}
    {wireInput : Zcash.Transaction.Transparent.Wire.InputView}
    (field : TransactionField digests (.v3 view) transaction)
    (selected : view.inputs[index]? = some wireInput) :
    ∃ dtoInput, ProjectedV3InputAt view transaction index wireInput dtoInput := by
  let dtoInput : TxInput :=
    { point := wireInput.previousOutput
      sequence := wireInput.sequence.toNat
      scriptSig := wireInput.scriptSig.extract view.cursor.bytes }
  refine ⟨dtoInput, selected, ?_, rfl, rfl, rfl⟩
  rw [TransactionField.v3_inputs_binding field]
  simp [restrictedCursor, dtoInput, selected]

/-- Complete block decoding exposes the selected V3 transaction together with
its original projected DTO field, rather than a caller-supplied slice. -/
theorem V3BlockOccurrence.of_block {digests : Digests} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {blockView : Zcash.Block.Supported.View}
    {transactionIndex : Nat} {view : Zcash.Transaction.V3.View}
    (source : SourceSupportedBlockFields digests ⟨raw, 0, raw.size⟩ block blockView)
    (indexed : blockView.transactions[transactionIndex]? = some (.v3 view)) :
    ∃ transaction, V3BlockOccurrence digests raw block blockView transactionIndex view transaction := by
  obtain ⟨wire, fields, blockEq⟩ := source
  obtain ⟨transaction, projected, field⟩ := fields.at indexed
  exact ⟨transaction, ⟨⟨wire, fields, blockEq⟩, indexed, projected, field⟩⟩

/-- The selected V3 view is exact on its grammar-restricted transaction span in
the original block, not merely a value reconstructed from the DTO. -/
theorem V3BlockOccurrence.restricted_v3_wire {digests : Digests} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {blockView : Zcash.Block.Supported.View}
    {transactionIndex : Nat} {view : Zcash.Transaction.V3.View} {transaction : Transaction}
    (occurrence : V3BlockOccurrence digests raw block blockView transactionIndex view transaction) :
    Zcash.Transaction.V3.ViewWireSpec (restrictedCursor (.v3 view))
      (view.replaceSource (restrictedCursor (.v3 view)))
      { restrictedCursor (.v3 view) with position := (restrictedCursor (.v3 view)).limit } := by
  obtain ⟨blockWire, _, _⟩ := occurrence.source
  simpa [Zcash.Transaction.Supported.ViewWireSpec, restrictedView,
    Zcash.Transaction.Supported.View.withCursor] using
    restrictedView_wire_of_block blockWire occurrence.indexed

/-- The projected DTO's identity and size are bound to the same restricted V3
source interval used by the digest view. -/
theorem V3BlockOccurrence.original_binding {digests : Digests} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {blockView : Zcash.Block.Supported.View}
    {transactionIndex : Nat} {view : Zcash.Transaction.V3.View} {transaction : Transaction}
    (occurrence : V3BlockOccurrence digests raw block blockView transactionIndex view transaction) :
    view.span.extract view.cursor.bytes =
        Zcash.Validation.Historical.LegacyProjection.originalBytes (restrictedCursor (.v3 view)) ∧
      transaction.hash = digests.transactionId
        (Zcash.Validation.Historical.LegacyProjection.originalBytes (restrictedCursor (.v3 view))) ∧
      transaction.rawSize =
        (Zcash.Validation.Historical.LegacyProjection.originalBytes (restrictedCursor (.v3 view))).size :=
  transaction_binding occurrence.field

/-- The block occurrence relation reuses the established block-index bridge,
so the source position is an actual transaction occurrence in the supplied raw
block bytes. -/
theorem V3BlockOccurrence.atBlockIndex {digests : Digests} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {blockView : Zcash.Block.Supported.View}
    {transactionIndex : Nat} {view : Zcash.Transaction.V3.View} {transaction : Transaction}
    (occurrence : V3BlockOccurrence digests raw block blockView transactionIndex view transaction) :
    Zcash.Validation.Historical.SupportedProjection.AtBlockIndex Zcash.Block.Supported.Occurs
      digests.transactionId raw transactionIndex
      (Zcash.Transaction.Supported.View.v3 view).span transaction := by
  obtain ⟨projected, projectedAt, indexed⟩ :=
    atBlockIndex_binding occurrence.source occurrence.indexed
  have same : projected = transaction := by
    simpa [occurrence.projected] using projectedAt.symm
  simpa [same] using indexed

/-- An exact V3 source view with a nonempty JoinSplit vector necessarily carries
its real transaction-level authorization tail. -/
theorem ViewWireSpec.real_joinSplit_authorization {cursor next : Cursor}
    {view : Zcash.Transaction.V3.View}
    (source : Zcash.Transaction.V3.ViewWireSpec cursor view next)
    (nonempty : view.joinSplits ≠ []) : RealJoinSplitAuthorization view := by
  rcases source with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, authorization⟩
  cases joins : view.joinSplits with
  | nil => exact (nonempty joins).elim
  | cons head tail =>
      cases auth : view.authorization with

      | none => simp [Zcash.Transaction.JoinSplitAuthorization.AuthorizationOptionWireSpec,
          joins, auth] at authorization
      | some present => exact ⟨head, tail, present, joins, auth⟩

/-- In a block occurrence, the grammar-restricted source view and its projected
DTO agree that a selected nonempty JoinSplit list has a real authorization
tail. -/
theorem V3BlockOccurrence.real_joinSplit_authorization_and_dto
    {digests : Digests} {raw : ByteArray} {block : Zcash.Primitives.Historical.Block}
    {blockView : Zcash.Block.Supported.View} {transactionIndex : Nat}
    {view : Zcash.Transaction.V3.View} {transaction : Transaction}
    (occurrence : V3BlockOccurrence digests raw block blockView transactionIndex view transaction)
    (nonempty : view.joinSplits ≠ []) :
    RealJoinSplitAuthorization (restrictedV3View view) ∧ transaction.joinSplits ≠ [] := by
  constructor
  · simpa [restrictedV3View, restrictedCursor, Zcash.Transaction.Supported.View.cursor,
      Zcash.Transaction.Supported.View.span, Zcash.Transaction.V3.View.replaceSource] using
      ViewWireSpec.real_joinSplit_authorization
        (V3BlockOccurrence.restricted_v3_wire occurrence)
        (by simpa [restrictedV3View, Zcash.Transaction.V3.View.replaceSource] using nonempty)
  · exact V3BlockOccurrence.dto_joinSplits_nonempty occurrence nonempty
/-- JoinSplit execution succeeds exactly with an actual authorization tail and
raw `SIGHASH_ALL = 1`, never by treating a no-input raw helper call as one. -/
theorem joinSplitDigest_iff (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (view : Zcash.Transaction.V3.View) (prepared : Prepared)
    (source : Zcash.Transaction.V3.ViewWireSpec view.cursor view view.next)
    (digest : Zcash.Primitives.Blake2b256.Digest) :
    joinSplitDigest hash view prepared = .ok digest ↔
      prepared.era = .overwinter ∧ RealJoinSplitAuthorization view ∧
        Zcash.Transaction.SignatureDigest.V3.DigestSpec hash view
          { branchId := UInt32.ofNat (Zcash.Upgrades.Historical.branchId prepared.era)
            rawHashType := UInt32.ofNat 1
            target := .noTransparentInput } digest := by
  by_cases overwinter : prepared.era = .overwinter
  · unfold joinSplitDigest
    rw [overwinter]
    have notEra : ¬ (Era.overwinter != Era.overwinter) = true := by
      intro actual
      contradiction
    cases joins : view.joinSplits with
    | nil =>
        cases auth : view.authorization <;>
          simp [joins, auth, notEra, RealJoinSplitAuthorization]
    | cons head tail =>
        cases auth : view.authorization with
        | none => simp [joins, auth, notEra, RealJoinSplitAuthorization]
        | some authorization =>
            have real : RealJoinSplitAuthorization view :=
              ⟨head, tail, authorization, joins, auth⟩
            have core :=
              Zcash.Transaction.SignatureDigest.V3.digest_iff hash view
                { branchId := UInt32.ofNat (Zcash.Upgrades.Historical.branchId Era.overwinter)
                  rawHashType := UInt32.ofNat 1
                  target := .noTransparentInput } source digest
            simpa [joins, auth, notEra, mapError_ok_iff, real] using core
  · have era : (prepared.era != .overwinter) = true :=
      era_not_overwinter_bool prepared.era overwinter
    simp [joinSplitDigest, era, overwinter]

/-- The end-to-end transparent binding composes: the exact V3 block occurrence,
the selected Overwinter branch, the successful ordinary-prefix table, the
indexed source lookup, the projected DTO outpoint, the explicit script-context
premise, and the returned ZIP 143 digest. -/
theorem transparentDigest_block_ordinary_binding
    {digests : Digests} {raw : ByteArray} {block : Zcash.Primitives.Historical.Block}
    {blockView : Zcash.Block.Supported.View} {transactionIndex : Nat}
    {view : Zcash.Transaction.V3.View} {transaction : Transaction}
    {state : State} {prepared : Prepared} {before : Fold} {inputIndex : Nat}
    {wireInput : Zcash.Transaction.Transparent.Wire.InputView}
    {hash : Zcash.Primitives.Blake2b256.Interpretation} {rawHashType : UInt8}
    {scriptCode : ByteArray} {scriptFidelity : ScriptContextFidelity}
    {after : UtxoTable} {previous : List Output} {total : Int} {spentCoinbase : Bool}
    {digest : Zcash.Primitives.Blake2b256.Digest}
    (occurrence : V3BlockOccurrence digests raw block blockView transactionIndex view transaction)
    (preparation : OverwinterPreparation state block prepared)
    (prefixSource : OrdinaryPrefix state block prepared transactionIndex before)
    (tableIndexed : SourceUtxoIndex before.utxos)
    (wireSelected : view.inputs[inputIndex]? = some wireInput)
    (faithful : scriptFidelity transaction inputIndex scriptCode)
    (spent : spendInputs state.profile.consensus (state.height + 1) transaction before.utxos
      transaction.inputs = .ok (after, previous, total, spentCoinbase))
    (executed : transparentDigestAtOrdinary hash (restrictedV3View view) prepared rawHashType inputIndex scriptCode
      state before transaction = .ok digest) :
    ∃ coinbase ordinary suffix start dtoInput resolved,
      block.transactions = coinbase :: ordinary ++ transaction :: suffix ∧
        transactionIndex = ordinary.length + 1 ∧
          initialOrdinaryFold state coinbase = .ok start ∧
            applyOrdinaries state (Zcash.Upgrades.Historical.policy
              state.profile.consensus (state.height + 1) prepared.era)
              (state.height + 1) block.time start ordinary = .ok before ∧
              ProjectedV3InputAt view transaction inputIndex wireInput dtoInput ∧
                SourceSpentInputAt state.profile.consensus (state.height + 1) before.utxos
                  transaction.inputs after previous total inputIndex dtoInput resolved ∧
                  scriptFidelity transaction inputIndex scriptCode ∧
                    prepared.era =
                      (Zcash.Upgrades.Historical.eraAt state.profile.consensus
                        (state.height + 1)).getD .sprout ∧
                    (transparentContext prepared rawHashType inputIndex scriptCode resolved).branchId =
                      UInt32.ofNat (Zcash.Upgrades.Historical.branchId .overwinter) ∧
                    Zcash.Transaction.SignatureDigest.V3.DigestSpec hash (restrictedV3View view)
                      (transparentContext prepared rawHashType inputIndex scriptCode resolved) digest ∧
                    Zcash.Validation.Historical.SupportedProjection.AtBlockIndex
                      Zcash.Block.Supported.Occurs digests.transactionId raw transactionIndex
                      (Zcash.Transaction.Supported.View.v3 view).span transaction ∧
                    Zcash.Transaction.V3.ViewWireSpec (restrictedCursor (.v3 view))
                      (view.replaceSource (restrictedCursor (.v3 view)))
                      { restrictedCursor (.v3 view) with
                        position := (restrictedCursor (.v3 view)).limit } ∧
                    view.span.extract view.cursor.bytes =
                      Zcash.Validation.Historical.LegacyProjection.originalBytes
                        (restrictedCursor (.v3 view)) ∧
                    transaction.hash = digests.transactionId
                      (Zcash.Validation.Historical.LegacyProjection.originalBytes
                        (restrictedCursor (.v3 view))) ∧
                    transaction.rawSize =
                      (Zcash.Validation.Historical.LegacyProjection.originalBytes
                        (restrictedCursor (.v3 view))).size := by
  rcases prefixSource with ⟨coinbase, ordinary, selectedTransaction, suffix, start, blockEq,
    selectedAt, indexEq, startEq, folded⟩
  have selectedEq : selectedTransaction = transaction := by
    simpa [occurrence.projected] using selectedAt.symm
  subst selectedTransaction
  have sourceAt : ∃ dtoInput, ProjectedV3InputAt view transaction inputIndex wireInput dtoInput :=
    TransactionField.v3_input_at occurrence.field wireSelected
  obtain ⟨dtoInput, dtoSource⟩ := sourceAt
  obtain ⟨resolved, resolvedSource⟩ := spendInputs_success_resolvedAt state.profile.consensus
    (state.height + 1) transaction before.utxos after previous total spentCoinbase inputIndex dtoInput
    tableIndexed spent dtoSource.2.1
  have restrictedSource : Zcash.Transaction.V3.ViewWireSpec (restrictedV3View view).cursor
      (restrictedV3View view) (restrictedV3View view).next := by
    simpa [restrictedV3View, restrictedCursor, Zcash.Transaction.Supported.View.cursor,
      Zcash.Transaction.Supported.View.span, Zcash.Transaction.V3.View.replaceSource,
      Zcash.Transaction.V3.View.next] using
      V3BlockOccurrence.restricted_v3_wire occurrence
  have direct : transparentDigest hash (restrictedV3View view) prepared rawHashType inputIndex scriptCode previous =
      .ok digest := by
    simpa [transparentDigestAtOrdinary, transparentDigestAtSpend, Except.mapError, spent] using executed
  obtain ⟨_, output, outputAt, digestSpec⟩ :=
    (transparentDigest_iff hash (restrictedV3View view) prepared rawHashType inputIndex scriptCode previous
      restrictedSource digest).mp direct
  have outputEq : output = resolved := by
    simpa [resolvedSource.2.2.1] using outputAt.symm
  subst output
  have digestBinding : Zcash.Transaction.SignatureDigest.V3.DigestSpec hash (restrictedV3View view)
      (transparentContext prepared rawHashType inputIndex scriptCode resolved) digest := by
    simpa [transparentContext] using digestSpec
  obtain ⟨originalBytes, hashBinding, sizeBinding⟩ :=
    V3BlockOccurrence.original_binding occurrence
  have selectedEra :
      prepared.era =
        (Zcash.Upgrades.Historical.eraAt state.profile.consensus (state.height + 1)).getD .sprout :=
    preparation.1.2.2.1
  have selectedBranch :
      (transparentContext prepared rawHashType inputIndex scriptCode resolved).branchId =
        UInt32.ofNat (Zcash.Upgrades.Historical.branchId .overwinter) := by
    simp [transparentContext, preparation.2]
  refine ⟨coinbase, ordinary, suffix, start, dtoInput, resolved, blockEq, indexEq, startEq, folded,
    dtoSource, resolvedSource, faithful, selectedEra, selectedBranch, digestBinding,
    V3BlockOccurrence.atBlockIndex occurrence, V3BlockOccurrence.restricted_v3_wire occurrence,
    originalBytes, hashBinding, sizeBinding⟩

end Zcash.Validation.Historical.V3SignatureDigest
