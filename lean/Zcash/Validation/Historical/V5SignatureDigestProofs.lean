module

public import Zcash.Validation.Historical.Proofs
public import Zcash.Validation.Historical.StateInvariant
public import Zcash.Validation.Historical.V5ComputedProjectionProofs
public import Zcash.Validation.Historical.V5PreparedContextProofs
public import Zcash.Validation.Historical.V5SignatureDigestExec

@[expose] public section

namespace Zcash.Validation.Historical.V5SignatureDigest

open Zcash.Encoding.Fields
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical
open Zcash.Validation.Historical.V5ComputedProjection
open Zcash.Validation.Historical.V5Projection

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

/-- The executable V5 format guard is exactly the policy-selected format
predicate, with no branch-ID table hidden in the adapter. -/
theorem v5EraAllowed_iff (prepared : Prepared) :
    v5EraAllowed prepared = true ↔ V5EraAllowed prepared := Iff.rfl

/-- The executable branch guard compares only the encoded branch and the era
already selected by preparation. -/
theorem v5BranchAgrees_iff (view : Zcash.Transaction.V5.View) (prepared : Prepared) :
    v5BranchAgrees view prepared = true ↔ V5BranchAgreement view prepared := by
  simp [v5BranchAgrees, V5BranchAgreement]

/-- A contextual success has both policy admission and explicit encoded/effective
branch agreement.  Raw core construction remains available outside this wrapper. -/
theorem rawDigest_success_guards {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {view : Zcash.Transaction.V5.View} {prepared : Prepared}
    {context : Zcash.Transaction.SignatureDigest.V5.Context}
    {signature : Zcash.Transaction.SignatureDigest.V5.Signature}
    (accepted : rawDigest hash view prepared context = .ok signature) :
    V5EraAllowed prepared ∧ V5BranchAgreement view prepared ∧
      Zcash.Transaction.SignatureDigest.V5.digest hash view context = .ok signature := by
  unfold rawDigest requireV5Era requireV5Branch at accepted
  cases era : v5EraAllowed prepared with
  | false => simp [era] at accepted
  | true =>
      cases branch : v5BranchAgrees view prepared with
      | false => simp [era, branch] at accepted
      | true =>
        refine ⟨(v5EraAllowed_iff prepared).mp era, (v5BranchAgrees_iff view prepared).mp branch, ?_⟩
        cases computed : Zcash.Transaction.SignatureDigest.V5.digest hash view context with
        | error error => simp [era, branch, computed] at accepted
        | ok value => simpa [era, branch, computed] using accepted

/-- The selected era is the normal preparation result, not a conclusion from
an embedded branch word. -/
theorem V5Preparation.selected_era {state : State} {block : Zcash.Primitives.Historical.Block}
    {prepared : Prepared} (preparation : V5Preparation state block prepared) :
    prepared.era = (eraAt state.profile.consensus (state.height + 1)).getD .sprout :=
  preparation.1.2.2.1

/-- A computed V5 block occurrence retains the grammar-derived selected V5
source interval. -/
theorem V5BlockOccurrence.v5_source {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {raw : ByteArray} {block : Zcash.Primitives.Historical.Block}
    {blockView : Zcash.Block.Supported.View} {transactionIndex : Nat}
    {view : Zcash.Transaction.V5.View} {transaction : Transaction}
    (occurrence : V5BlockOccurrence hash raw block blockView transactionIndex view transaction) :
    Zcash.Transaction.V5.ViewWireSpec view.cursor view view.next :=
  occurrence.computed.v5_source

/-- The digest view consumes the exact original selected transaction bytes in
the enclosing block; no DTO serialization is used as a digest preimage. -/
theorem V5BlockOccurrence.original_slice {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {raw : ByteArray} {block : Zcash.Primitives.Historical.Block}
    {blockView : Zcash.Block.Supported.View} {transactionIndex : Nat}
    {view : Zcash.Transaction.V5.View} {transaction : Transaction}
    (occurrence : V5BlockOccurrence hash raw block blockView transactionIndex view transaction) :
    (Scope.ofView transactionIndex view).extract = raw.extract view.span.start view.span.stop :=
  occurrence.computed.original_slice

/-- The computed projection retains every transparent input at its exact source
ordinal, including outpoint, sequence, and raw `scriptSig`. -/
theorem V5BlockOccurrence.input_at {hash : Zcash.Primitives.Blake2b256.Interpretation}
    {raw : ByteArray} {block : Zcash.Primitives.Historical.Block}
    {blockView : Zcash.Block.Supported.View} {transactionIndex index : Nat}
    {view : Zcash.Transaction.V5.View} {transaction : Transaction}
    {wireInput : Zcash.Transaction.Transparent.Wire.InputView}
    (occurrence : V5BlockOccurrence hash raw block blockView transactionIndex view transaction)
    (selected : view.inputs[index]? = some wireInput) :
    ∃ dtoInput, ProjectedV5InputAt view transaction index wireInput dtoInput := by
  let dtoInput : TxInput :=
    { point := wireInput.previousOutput
      sequence := wireInput.sequence.toNat
      scriptSig := wireInput.scriptSig.extract view.bytes }
  refine ⟨dtoInput, selected, ?_, rfl, rfl, rfl⟩
  obtain ⟨transactionId, authorization, _, _, assembly⟩ := occurrence.computed.roles
  rw [assembly]
  simp [V5ComputedProjection.assemble, Body.transparentInputs, dtoInput, selected]
  exact ⟨wireInput, by simpa [fields] using selected, rfl, rfl, rfl⟩

/-- The common context's complete vector is exactly the source-resolved list in
order, including every unselected ordinary input. -/
theorem signingContext_previousOutputs (target : Zcash.Transaction.SignatureDigest.V5.Target)
    (resolved : List Output) :
    (signingContext target resolved).previousOutputs = spentOutputs resolved := rfl

/-- The selected transparent target is the same ordinal and untruncated tag
supplied by the opaque external request. -/
theorem transparentContext_target (request : TransparentRequest) (resolved : List Output) :
    (transparentContext request resolved).target =
      .transparent request.inputIndex request.hashType := rfl

/-- Faithful Script requests preserve the exact suffix attached by Script
execution without claiming that it is the final byte of the whole `scriptSig`. -/
theorem faithful_request_suffix {check : TransparentScriptCheck}
    {view : Zcash.Transaction.V5.View} {request : TransparentRequest}
    (faithful : FaithfulTransparentRequest check view request) :
    request.signatureWithHashType = request.signature.push request.hashTypeByte := faithful.2.1

/-- Successful preparation exposes a selected ordinary context solely through
the real source fold.  Its spent table is deliberately distinct from the
post-output-insertion table recorded by `PreparedContextAt`. -/
theorem prepared_context_source_of_success {state : State} {block : Zcash.Primitives.Historical.Block}
    {receivedAt : Nat} {prepared : Prepared} {index : Nat} {transaction : Transaction}
    (invariant : StateInvariant state)
    (success : prepareBlock state block receivedAt = .ok prepared)
    (ordinary : 0 < index) (selected : block.transactions[index]? = some transaction) :
    ∃ before after spent previous total spentCoinbase,
      PreparedContextAt state block prepared index transaction before after previous ∧
        SourceResolvedInputs state.profile.consensus (state.height + 1) before.utxos transaction.inputs
          spent previous total spentCoinbase := by
  exact preparedContextAt_of_fold (prepareBlock_success_foldInvariant state block receivedAt prepared
    invariant success).1 ordinary selected

theorem faithful_request_hashType {check : TransparentScriptCheck}
    {view : Zcash.Transaction.V5.View} {request : TransparentRequest}
    (faithful : FaithfulTransparentRequest check view request) :
    request.hashType = Int.ofNat request.hashTypeByte.toNat := faithful.1

/-- A selected resolved entry and the aggregate commitments use one and the
same vector; no separate selected amount or script can be introduced. -/
theorem selected_context_same_vector {whole : WholeResolvedInputs view transaction consensus height table after
    resolved total spentCoinbase} {index : Nat} {wireInput : Zcash.Transaction.Transparent.Wire.InputView}
    {input : TxInput} {output : Output}
    (selected : ResolvedInputAt whole index wireInput input output) :
    (transparentContext request resolved).previousOutputs = spentOutputs resolved ∧
      resolved[index]? = some output :=
  ⟨rfl, selected.2.2.1⟩

/-- The same selected ordinal also carries the exact projected outpoint,
sequence, and `scriptSig` relation from the common input map. -/
theorem ResolvedInputAt.wire_binding {whole : WholeResolvedInputs view transaction consensus height table after
    resolved total spentCoinbase} {index : Nat} {wireInput : Zcash.Transaction.Transparent.Wire.InputView}
    {input : TxInput} {output : Output}
    (selected : ResolvedInputAt whole index wireInput input output) :
    input.point = wireInput.previousOutput ∧ input.sequence = wireInput.sequence.toNat ∧
      input.scriptSig = wireInput.scriptSig.extract view.bytes :=
  selected.2.2.2.1

/-- Executable input spending refines the ordered source lookup/removal
relation, retaining the exact returned previous-output vector. -/
theorem wholeResolvedInputs_of_spend {view : Zcash.Transaction.V5.View}
    {transaction : Transaction} {consensus : Zcash.Network.Historical.Consensus}
    {height : Nat} {table after : UtxoTable} {resolved : List Output} {total : Int}
    {spentCoinbase : Bool} (indexed : SourceUtxoIndex table)
    (spent : spendInputs consensus height transaction table transaction.inputs =
      .ok (after, resolved, total, spentCoinbase))
    (inputMap : ∀ (index : Nat) (wireInput : Zcash.Transaction.Transparent.Wire.InputView)
      (dtoInput : TxInput),
      view.inputs[index]? = some wireInput → transaction.inputs[index]? = some dtoInput →
        dtoInput.point = wireInput.previousOutput ∧ dtoInput.sequence = wireInput.sequence.toNat ∧
          dtoInput.scriptSig = wireInput.scriptSig.extract view.bytes) :
    WholeResolvedInputs view transaction consensus height table after resolved total spentCoinbase :=
  ⟨spendInputs_success_resolved consensus height transaction table after transaction.inputs resolved total
    spentCoinbase indexed spent, inputMap⟩

/-- Successful preparation exposes the actual source fold and its ordered
same-block output insertions.  Parent-state historical fidelity remains a
separate premise from this lookup correspondence. -/
theorem prepareBlock_success_sourceFold (state : State) (block : Zcash.Primitives.Historical.Block)
    (receivedAt : Nat) (prepared : Prepared) (invariant : StateInvariant state)
    (accepted : prepareBlock state block receivedAt = .ok prepared) :
    SourcePreparedFold state block prepared :=
  (prepareBlock_success_foldInvariant state block receivedAt prepared invariant accepted).1

/-- Indexed Sapling spend authorization uses recover the exact equal-index
signature span from the original V5 source. -/
theorem V5BlockOccurrence.sapling_spend_signature_source
    {hash : Zcash.Primitives.Blake2b256.Interpretation} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {blockView : Zcash.Block.Supported.View}
    {transactionIndex spendIndex : Nat} {view : Zcash.Transaction.V5.View}
    {transaction : Transaction} {spend : Zcash.Pools.Sapling.WireV5.Spend.View}
    (occurrence : V5BlockOccurrence hash raw block blockView transactionIndex view transaction)
    (selected : view.sapling.spends[spendIndex]? = some spend) :
    ∃ proof signature spendStart spendNext proofStart proofNext signatureStart signatureNext,
      view.sapling.spendProofs[spendIndex]? = some proof ∧
        view.sapling.spendAuthSigs[spendIndex]? = some signature ∧
          Zcash.Pools.Sapling.WireV5.Spend.ViewWireSpec spendStart spend spendNext ∧
            BytesSpec Zcash.Pools.Sapling.WireV5.proofBytes proofStart proof proofNext ∧
              BytesSpec Zcash.Pools.Sapling.WireV5.spendAuthSigBytes
                signatureStart signature signatureNext := by
  obtain ⟨proof, signature, spendStart, spendNext, proofStart, proofNext, signatureStart,
    signatureNext, proofAt, signatureAt, spendWire, proofWire, signatureWire, _, _, _, _, _, _⟩ :=
    fields_sapling_spend_proof_signature occurrence.v5_source (by simpa [fields] using selected)
  exact ⟨proof, signature, spendStart, spendNext, proofStart, proofNext, signatureStart,
    signatureNext, proofAt, signatureAt, spendWire, proofWire, signatureWire⟩

/-- Indexed Orchard action uses are tied to their equal-index action signature
and present source tail; the index remains a use-site fact only. -/
theorem V5BlockOccurrence.orchard_action_signature_source
    {hash : Zcash.Primitives.Blake2b256.Interpretation} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {blockView : Zcash.Block.Supported.View}
    {transactionIndex actionIndex : Nat} {view : Zcash.Transaction.V5.View}
    {transaction : Transaction} {action : Zcash.Pools.Orchard.WireV5.Action.View}
    (occurrence : V5BlockOccurrence hash raw block blockView transactionIndex view transaction)
    (selected : view.orchard.actions[actionIndex]? = some action) :
    ∃ tail signature actionFirst actionLast afterActions signatureFirst signatureLast,
      view.orchard.tail = some tail ∧ tail.actionSigs[actionIndex]? = some signature ∧
        Zcash.Pools.Orchard.WireV5.Action.ViewWireSpec actionFirst action actionLast ∧
          Zcash.Pools.Orchard.WireV5.Tail.ViewWireSpec view.orchard.actions.length afterActions tail view.next ∧
            BytesSpec Zcash.Pools.Orchard.WireV5.Tail.actionSigBytes signatureFirst signature signatureLast := by
  obtain ⟨tail, signature, actionFirst, actionLast, afterActions, signatureFirst, signatureLast,
    tailAt, signatureAt, actionWire, tailWire, signatureWire, remaining⟩ :=
    fields_orchard_action_signature_association occurrence.v5_source (by simpa [fields] using selected)
  exact ⟨tail, signature, actionFirst, actionLast, afterActions, signatureFirst, signatureLast,
    tailAt, signatureAt, actionWire, tailWire, signatureWire⟩

/-- A Sapling binding authorization use has no spend requirement: an output-only
bundle and a shielded coinbase remain real use sites. -/
theorem sapling_binding_output_only (view : Zcash.Transaction.V5.View)
    (outputs : view.sapling.outputs ≠ []) (binding : view.sapling.bindingSig.isSome) :
    RealShieldedUse view .saplingBinding :=
  ⟨Or.inr outputs, binding⟩

end Zcash.Validation.Historical.V5SignatureDigest
