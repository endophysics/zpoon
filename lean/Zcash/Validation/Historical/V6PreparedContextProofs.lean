module

public import Zcash.Block.Supported.Proofs
public import Zcash.Validation.Historical.StateInvariant
public import Zcash.Validation.Historical.V5PreparedContextProofs
public import Zcash.Validation.Historical.V5PreparedOriginProofs
public import Zcash.Validation.Historical.V6PrefixProofs
public import Zcash.Validation.Historical.V6PreparedContextExec

@[expose] public section

namespace Zcash.Validation.Historical.V6SignatureDigest

open Zcash.Encoding.Fields
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical
open Zcash.Validation.Historical.V6Projection

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

/-- The executable policy guard is exactly the format predicate selected by
actual preparation. -/
theorem v6EraAllowed_iff (prepared : Prepared) :
    v6EraAllowed prepared = true ↔ V6EraAllowed prepared := Iff.rfl

/-- The executable branch guard compares only the original encoded branch with
the preparation-selected effective era. -/
theorem v6BranchAgrees_iff (view : Zcash.Transaction.V6.View) (prepared : Prepared) :
    v6BranchAgrees view prepared = true ↔ V6BranchAgreement view prepared := by
  simp [v6BranchAgrees, V6BranchAgreement]

/-- The restricted selected view keeps its original block backing array. -/
theorem V6BlockOccurrence.source_bytes {hash : V6Hash} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {blockView : Zcash.Block.Supported.View}
    {transactionIndex : Nat} {original view : Zcash.Transaction.V6.View} {transaction : Transaction}
    (occurrence : V6BlockOccurrence hash raw block blockView transactionIndex original view transaction) :
    view.bytes = raw := by
  obtain ⟨_, bytes, _, _⟩ := occurrence.source.transaction_at occurrence.indexed
  change original.cursor.bytes = raw at bytes
  rw [occurrence.computed.restricted]
  change (restrictOccurrence original).cursor.bytes = raw
  change original.cursor.bytes = raw
  exact bytes

/-- The selected V6 occurrence exposes the exact restricted grammar consumed by
its computed TxID and authorization commitment. -/
theorem V6BlockOccurrence.v6_source {hash : V6Hash} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {blockView : Zcash.Block.Supported.View}
    {transactionIndex : Nat} {original view : Zcash.Transaction.V6.View} {transaction : Transaction}
    (occurrence : V6BlockOccurrence hash raw block blockView transactionIndex original view transaction) :
    Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next := occurrence.computed.exact


/-- The computed digest view is the exact restricted interval of the original
selected block occurrence, not a byte-equal occurrence found elsewhere. -/
theorem V6BlockOccurrence.original_slice {hash : V6Hash} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {blockView : Zcash.Block.Supported.View}
    {transactionIndex : Nat} {original view : Zcash.Transaction.V6.View} {transaction : Transaction}
    (occurrence : V6BlockOccurrence hash raw block blockView transactionIndex original view transaction) :
    view.span.extract view.bytes = raw.extract original.span.start original.span.stop :=
  occurrence.computed.slice
/-- Every selected transparent input is preserved at the same source ordinal,
including its `scriptSig` and sequence, in the checked computed DTO. -/
theorem V6BlockOccurrence.input_at {hash : V6Hash} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {blockView : Zcash.Block.Supported.View}
    {transactionIndex index : Nat} {original view : Zcash.Transaction.V6.View} {transaction : Transaction}
    {wireInput : Zcash.Transaction.Transparent.Wire.InputView}
    (occurrence : V6BlockOccurrence hash raw block blockView transactionIndex original view transaction)
    (selected : view.inputs[index]? = some wireInput) :
    ∃ dtoInput, ProjectedV6InputAt view transaction index wireInput dtoInput := by
  let dtoInput : TxInput :=
    { point := wireInput.previousOutput
      sequence := wireInput.sequence.toNat
      scriptSig := wireInput.scriptSig.extract view.bytes }
  refine ⟨dtoInput, selected, ?_, rfl, rfl, rfl⟩
  rw [occurrence.computed.record.inputs]
  simp [sourceTransparentInputs, dtoInput, occurrence.source_bytes, selected]

/-- The source resolution inductive relation preserves input/vector cardinality
in addition to its ordered lookup and removal trace. -/
theorem SourceResolvedInputs.cardinality {consensus : Zcash.Network.Historical.Consensus} {height : Nat}
    {table after : UtxoTable} {inputs : List TxInput} {previous : List Output} {total : Int}
    {spentCoinbase : Bool}
    (resolution : SourceResolvedInputs consensus height table inputs after previous total spentCoinbase) :
    previous.length = inputs.length := by
  induction resolution with
  | empty => rfl
  | spend _ _ _ _ inductionHypothesis => simpa using inductionHypothesis

/-- The prepared complete vector has one entry for every DTO input, in that
same order. -/
theorem WholeResolvedInputs.cardinality {view : Zcash.Transaction.V6.View} {transaction : Transaction}
    {consensus : Zcash.Network.Historical.Consensus} {height : Nat} {table after : UtxoTable}
    {resolved : List Output} {total : Int} {spentCoinbase : Bool}
    (whole : WholeResolvedInputs view transaction consensus height table after resolved total spentCoinbase) :
    resolved.length = transaction.inputs.length :=
  Zcash.Validation.Historical.V6SignatureDigest.SourceResolvedInputs.cardinality whole.resolution

/-- A mapped spent-output entry retains exactly the same resolved output at the
same ordinal used by the aggregate V6 signing context. -/
theorem spentOutputs_at {outputs : List Output} {index : Nat} {output : Output}
    (selected : outputs[index]? = some output) :
    (spentOutputs outputs)[index]? = some (spentOutput output) := by
  rw [spentOutputs, List.getElem?_map]
  simpa using congrArg (Option.map spentOutput) selected

/-- Every target consumes the exact one vector derived by preparation. -/
theorem signingContext_previousOutputs (target : Zcash.Transaction.SignatureDigest.V6.Target)
    (resolved : List Output) :
    (signingContext target resolved).previousOutputs = spentOutputs resolved := rfl

/-- A selected input/output pair remains at one common ordinal of both the
source resolution and the signing context's aggregate vector. -/
theorem selected_context_same_vector {whole : WholeResolvedInputs view transaction consensus height table after
    resolved total spentCoinbase} {index : Nat} {wireInput : Zcash.Transaction.Transparent.Wire.InputView}
    {input : TxInput} {output : Output}
    (selected : ResolvedInputAt whole index wireInput input output) :
    (signingContext target resolved).previousOutputs = spentOutputs resolved ∧
      resolved[index]? = some output :=
  ⟨rfl, selected.2.2.1⟩

/-- The source input at the selected ordinal retains its original outpoint,
sequence, and `scriptSig`; no selected-input data is inferred from a different
occurrence. -/
theorem ResolvedInputAt.wire_binding {whole : WholeResolvedInputs view transaction consensus height table after
    resolved total spentCoinbase} {index : Nat} {wireInput : Zcash.Transaction.Transparent.Wire.InputView}
    {input : TxInput} {output : Output}
    (selected : ResolvedInputAt whole index wireInput input output) :
    input.point = wireInput.previousOutput ∧ input.sequence = wireInput.sequence.toNat ∧
      input.scriptSig = wireInput.scriptSig.extract view.bytes :=
  selected.2.2.2.1

/-- Exact block decoding, computed selected DTO equality, checked V1-V6 prefix,
policy/branch guards, and the actual matching preparation vector all hold on a
successful prepared endpoint. -/
theorem preparedContextAtRaw_source {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray}
    {state : State} {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat}
    {view : Zcash.Transaction.V6.View} {prepared : Prepared} {previous : List Output}
    (accepted : preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous)) :
    ∃ blockView transaction original,
      V6BlockOccurrence hash raw block blockView index original view transaction ∧
        OriginalPrefix sha hash raw blockView block index ∧
          prepareBlock state block receivedAt = .ok prepared ∧ V6EraAllowed prepared ∧
            V6BranchAgreement view prepared ∧ prepared.scriptContexts[index]? = some previous := by
  cases parsed : Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩ with
  | error error => simp [preparedContextAtRaw, parsed] at accepted
  | ok blockView =>
      cases wireAt : blockView.transactions[index]? with
      | none => simp [preparedContextAtRaw, parsed, wireAt] at accepted
      | some enclosing =>
          cases enclosing <;> try (simp [preparedContextAtRaw, parsed, wireAt] at accepted; done)
          case v6 original =>
            cases computed : V6ComputedProjection.computedAt hash blockView index with
            | error error => simp [preparedContextAtRaw, parsed, wireAt, computed] at accepted
            | ok result =>
                obtain ⟨projected, selected⟩ := result
                cases dtoAt : block.transactions[index]? with
                | none => simp [preparedContextAtRaw, parsed, wireAt, computed, dtoAt] at accepted
                | some transaction =>
                    by_cases exactDTO : projected = transaction
                    · cases checked : checkPredecessors sha hash 0 index blockView.transactions block.transactions with
                      | error error =>
                          simp [preparedContextAtRaw, parsed, wireAt, computed, dtoAt, exactDTO, checked] at accepted
                      | ok value =>
                          cases value
                          cases preparing : prepareBlock state block receivedAt with
                          | error error =>
                              simp [preparedContextAtRaw, parsed, wireAt, computed, dtoAt, exactDTO, checked,
                                preparing] at accepted
                          | ok actual =>
                              cases era : v6EraAllowed actual with
                              | false =>
                                  simp [preparedContextAtRaw, requireV6Era, parsed, wireAt, computed, dtoAt,
                                    exactDTO, checked, preparing, era] at accepted
                              | true =>
                                  cases branch : v6BranchAgrees selected actual with
                                  | false =>
                                      simp [preparedContextAtRaw, requireV6Era, requireV6Branch, parsed, wireAt,
                                        computed, dtoAt, exactDTO, checked, preparing, era, branch] at accepted
                                  | true =>
                                      have eraAllowed : V6EraAllowed actual :=
                                        (v6EraAllowed_iff actual).mp era
                                      have branchAgreement : V6BranchAgreement selected actual :=
                                        (v6BranchAgrees_iff selected actual).mp branch
                                      have source :=
                                        (Zcash.Block.Supported.decodeExact_view_iff _ _).mp parsed
                                      have selectedComputed : V6ComputedProjection.computedAt hash blockView index =
                                          .ok (transaction, selected) := by
                                        simpa [exactDTO] using computed
                                      have bound := V6ComputedProjection.computedAt_success_at source wireAt
                                        selectedComputed
                                      cases contextAt : actual.scriptContexts[index]? with
                                      | none =>
                                          simp [preparedContextAtRaw, requireV6Era, requireV6Branch, parsed, wireAt,
                                            computed, dtoAt, exactDTO, checked, preparing, era, branch, contextAt]
                                            at accepted
                                      | some resolved =>
                                          have acceptedTriple : (selected, actual, resolved) =
                                              (view, prepared, previous) := by
                                            simpa [preparedContextAtRaw, requireV6Era, requireV6Branch, parsed,
                                              wireAt, computed, dtoAt, exactDTO, checked, preparing, era, branch,
                                              contextAt] using accepted
                                          cases acceptedTriple
                                          exact ⟨blockView, transaction, original,
                                            ⟨source, wireAt, dtoAt, bound⟩,
                                            checkPredecessors_success source checked, rfl,
                                            eraAllowed, branchAgreement, contextAt⟩
                    · simp [preparedContextAtRaw, parsed, wireAt, computed, dtoAt, exactDTO] at accepted

private theorem ordinaryResolution {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray}
    {state : State} {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat}
    {blockView : Zcash.Block.Supported.View} {transaction : Transaction}
    {original view : Zcash.Transaction.V6.View} {prepared : Prepared} {previous : List Output}
    (invariant : StateInvariant state) (ordinary : 0 < index)
    (occurrence : V6BlockOccurrence hash raw block blockView index original view transaction)
    (checkedPrefix : OriginalPrefix sha hash raw blockView block index)
    (preparation : prepareBlock state block receivedAt = .ok prepared)
    (indexed : prepared.scriptContexts[index]? = some previous) :
    ∃ before after spent total spentCoinbase,
      PreparedContextAt state block prepared index transaction before after previous ∧
        WholeResolvedInputs view transaction state.profile.consensus (state.height + 1) before.utxos spent previous
          total spentCoinbase ∧
        OrderedOriginalOutputs sha hash raw blockView state block index transaction.inputs previous := by
  obtain ⟨before, after, spent, resolved, total, spentCoinbase, context, resolution⟩ :=
    V5SignatureDigest.preparedContextAt_of_fold
      (prepareBlock_success_foldInvariant state block receivedAt prepared invariant preparation).1 ordinary
      occurrence.projected
  have atIndex : prepared.scriptContexts[index]? = some resolved := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, found⟩ := context
    exact found.2
  have same : previous = resolved := Option.some.inj (indexed.symm.trans atIndex)
  subst resolved
  refine ⟨before, after, spent, total, spentCoinbase, context, ⟨resolution, ?_⟩,
    checkedPrefix.bindResolved (context.resolvedPredecessors resolution)⟩
  intro i wireInput dtoInput wireAt dtoAt
  obtain ⟨projected, _, projectedAt, fields⟩ := occurrence.input_at wireAt
  have equal : projected = dtoInput := Option.some.inj (projectedAt.symm.trans dtoAt)
  simpa only [equal] using fields

/-- Every ordinary result obtains its complete ordered vector from the actual
matching fold entry, with same-block entries attributed to checked original
predecessor occurrences and parent entries left explicitly parent-relative. -/
theorem preparedContextAtRaw_ordinary {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray}
    {state : State} {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat}
    {view : Zcash.Transaction.V6.View} {prepared : Prepared} {previous : List Output}
    (invariant : StateInvariant state) (ordinary : 0 < index)
    (accepted : preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous)) :
    ∃ blockView transaction original before after spent total spentCoinbase,
      V6BlockOccurrence hash raw block blockView index original view transaction ∧
        OriginalPrefix sha hash raw blockView block index ∧
          PreparedContextAt state block prepared index transaction before after previous ∧
            WholeResolvedInputs view transaction state.profile.consensus (state.height + 1)
              before.utxos spent previous total spentCoinbase ∧
            OrderedOriginalOutputs sha hash raw blockView state block index transaction.inputs previous := by
  obtain ⟨blockView, transaction, original, occurrence, checkedPrefix, preparation, _, _, indexed⟩ :=
    preparedContextAtRaw_source accepted
  obtain ⟨before, after, spent, total, spentCoinbase, context, whole, origins⟩ :=
    ordinaryResolution invariant ordinary occurrence checkedPrefix preparation indexed
  exact ⟨blockView, transaction, original, before, after, spent, total, spentCoinbase,
    occurrence, checkedPrefix, context, whole, origins⟩

/-- Successful prepared construction has source occurrence, checked prefix,
parent-derived V6 policy/branch, the literal coinbase placeholder, or the
actual ordered ordinary fold context.  It intentionally does not authenticate
the supplied header DTO, unselected suffix, or the parent table's history. -/
theorem preparedContextAtRaw_spec {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray}
    {state : State} {block : Zcash.Primitives.Historical.Block} {receivedAt index : Nat}
    {view : Zcash.Transaction.V6.View} {prepared : Prepared} {previous : List Output}
    (invariant : StateInvariant state)
    (accepted : preparedContextAtRaw sha hash raw state block receivedAt index = .ok (view, prepared, previous)) :
    PreparedOriginalContext sha hash raw state block index view prepared previous := by
  obtain ⟨blockView, transaction, original, occurrence, checkedPrefix, preparation, era, branch, indexed⟩ :=
    preparedContextAtRaw_source accepted
  refine ⟨blockView, transaction, original, occurrence, checkedPrefix,
    ⟨prepareBlock_success_binding state block receivedAt prepared preparation, era⟩, branch, ?_,
    fun ordinary => ordinaryResolution invariant ordinary occurrence checkedPrefix preparation indexed⟩
  intro coinbase
  subst index
  have fold := (prepareBlock_success_foldInvariant state block receivedAt prepared invariant preparation).1
  exact Option.some.inj (indexed.symm.trans
    (V5SignatureDigest.sourcePreparedFold_coinbase_context fold))

end Zcash.Validation.Historical.V6SignatureDigest
