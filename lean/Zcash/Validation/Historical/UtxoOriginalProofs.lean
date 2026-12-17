module

public import Zcash.Validation.Historical.UtxoOriginalSpec
public import Zcash.Validation.Historical.MixedBlockProjectionProofs
public import Zcash.Validation.Historical.V5PrefixSpec
public import Zcash.Validation.Historical.BlockProjectionProofs
public import Zcash.Block.Supported.Proofs
public import Zcash.Transaction.Digest.V6.Properties

@[expose] public section

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Transaction
open Zcash.Block.Supported (ViewWireSpec)

private theorem coinbase_eq {tx : Transaction} {view : Supported.View} {raw : ByteArray}
    (inputs : tx.inputs = view.inputs.map (originalInput raw)) :
    isCoinbase tx = originalCoinbase view := by
  unfold isCoinbase originalCoinbase
  rw [inputs]
  cases view.inputs with
  | nil => rfl
  | cons input rest => cases rest <;> rfl

private theorem originalTransaction_of_fields
    {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {raw : ByteArray}
    {blockView : Zcash.Block.Supported.View} {ordinal : Nat} {view : Supported.View}
    {tx : Transaction}
    (wire : ViewWireSpec ⟨raw, 0, raw.size⟩ blockView ⟨raw, raw.size, raw.size⟩)
    (atView : blockView.transactions[ordinal]? = some view)
    (identity : OriginalIdentity sha blake raw view tx)
    (version : tx.version = Int.ofNat view.version.raw)
    (inputs : tx.inputs = view.inputs.map (originalInput raw))
    (outputs : tx.outputs = view.outputs.map (originalOutput raw)) :
    OriginalTransaction sha blake raw blockView ordinal view tx := by
  obtain ⟨exactView, bytes, limit, within⟩ := wire.transaction_at atView
  exact ⟨atView, exactView, bytes, limit, within, identity, version, inputs, outputs,
    coinbase_eq inputs⟩

private theorem originalTransaction_of_legacyFields
    {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {raw : ByteArray}
    {blockView : Zcash.Block.Supported.View} {ordinal : Nat}
    {view : Supported.View} {tx : Transaction} {derive : ByteArray → Zcash.Types.Hash32}
    {domain : Identity.PreV5.IdentityDomain view} {bounded : view.outputs.length ≤ UInt32.size}
    (wire : ViewWireSpec ⟨raw, 0, raw.size⟩ blockView ⟨raw, raw.size, raw.size⟩)
    (atView : blockView.transactions[ordinal]? = some view)
    (identity : Identity.PreV5.Identity sha
      (Identity.PreV5.originalBytes (SupportedBlockProjection.restrictedCursor view)) tx.hash)
    (fields : tx = SupportedProjection.fields derive (SupportedBlockProjection.restrictedCursor view) view domain bounded) :
    OriginalTransaction sha blake raw blockView ordinal view tx := by
  have cursor := SupportedBlockProjection.restrictedCursor_eq_of_block wire atView
  have bytes : (SupportedBlockProjection.restrictedCursor view).bytes = raw :=
    congrArg Zcash.Encoding.Fields.Cursor.bytes cursor
  rw [cursor] at identity
  apply originalTransaction_of_fields wire atView
  · cases view <;> first | exact identity | exact False.elim domain
  · rw [fields]
    cases view <;> first | rfl | exact False.elim domain
  · rw [fields]
    cases view <;> first
      | exact False.elim domain
      | simp only [SupportedProjection.fields, SupportedProjection.fieldsWithJoinSplits,
          LegacyProjection.fieldsWithComponents, Supported.View.inputs, bytes] <;> rfl
  · rw [fields]
    cases view <;> first
      | exact False.elim domain
      | simp only [SupportedProjection.fields, SupportedProjection.fieldsWithJoinSplits,
          LegacyProjection.fieldsWithComponents, Supported.View.outputs, bytes] <;> rfl

private theorem originalTransaction_of_roles
    {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {raw : ByteArray}
    {blockView : Zcash.Block.Supported.View} {ordinal : Nat}
    {planned : MixedBlockProjection.PlannedTransaction} {tx : Transaction}
    (wire : ViewWireSpec ⟨raw, 0, raw.size⟩ blockView ⟨raw, raw.size, raw.size⟩)
    (atView : blockView.transactions[ordinal]? = some planned.view)
    (roles : MixedBlockProjection.TransactionSource sha blake ordinal [planned] [tx]) :
    OriginalTransaction sha blake raw blockView ordinal planned.view tx := by
  cases roles with
  | preV5 identity fields _ =>
      exact originalTransaction_of_legacyFields wire atView identity fields
  | v5 identity _ fields _ =>
      obtain ⟨_, bytes, _, _⟩ := wire.transaction_at atView
      apply originalTransaction_of_fields wire atView
      · exact ⟨_, identity, by rw [fields]; rfl⟩
      · rw [fields]; rfl
      · rw [fields]
        exact congrArg (fun raw => (V5Projection.fields _).inputs.map (originalInput raw)) bytes
      · rw [fields]
        exact congrArg (fun raw => (V5Projection.fields _).outputs.map (originalOutput raw)) bytes
  | @v6 _ view _ _ _ _ record _ =>
      have selected : blockView.transactions[ordinal]? = some (.v6 view) := atView
      obtain ⟨exactView, bytes, _, _⟩ := wire.v6_transaction_at selected
      change view.bytes = raw at bytes
      obtain ⟨id, identity, hashEq⟩ := record.identity
      have frame : view.cursor.Replacement view.next { view.cursor with limit := view.stop } :=
        ⟨⟨exactView.advances.position_le,
          Nat.le_trans exactView.advances.2.2.2.2 exactView.advances.1.2⟩,
          rfl, Nat.le_refl _, fun _ _ _ => rfl⟩
      have localId := Digest.V6.Fields.txid_locality (hash := blake) exactView frame
      have restricted : V6.ViewWireSpec (V6Projection.restrictOccurrence view).cursor
          (V6Projection.restrictOccurrence view) (V6Projection.restrictOccurrence view).next :=
        exactView.restrict_exact
      have restrictedId : id = Identity.V6.digest blake (V6Projection.restrictOccurrence view) :=
        identity.canonical.trans localId.symm
      apply originalTransaction_of_fields wire selected
      · exact ⟨id, restrictedId.symm ▸ Identity.V6.digest_spec restricted, hashEq⟩
      · exact record.version
      · change tx.inputs = V6Projection.sourceTransparentInputs raw view
        rw [← bytes]
        exact record.inputs
      · change tx.outputs = V6Projection.sourceTransparentOutputs raw view
        rw [← bytes]
        exact record.outputs

/-- The landed mixed computed block source supplies the certificate for its
whole V1–V6 representation domain. The full block bytes are required. -/
theorem originalBlock_of_mixedSource
    {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {raw : ByteArray}
    {projection : MixedBlockProjection.Projection}
    (source : MixedBlockProjection.Source sha blake ⟨raw, 0, raw.size⟩ projection) :
    OriginalBlock sha blake raw projection.block := by
  have retained := source
  obtain ⟨plan, txs, wire, _, _, assembled⟩ := source
  have viewEq : projection.view = plan.view := congrArg MixedBlockProjection.Projection.view assembled
  have framed : ViewWireSpec ⟨raw, 0, raw.size⟩ projection.view ⟨raw, raw.size, raw.size⟩ :=
    viewEq ▸ wire
  have rawEq : BlockProjection.originalBlockBytes plan.view = raw := by
    simpa [ByteArray.extract_zero_size] using BlockProjection.originalBlockBytes_eq wire
  refine ⟨projection.view, framed, ?_, retained.occurrence_lengths, ?_⟩
  · rw [assembled]
    simp [MixedBlockProjection.Plan.assemble, BlockProjection.fields, rawEq]
  · intro ordinal tx atTx
    have inside : ordinal < projection.view.transactions.length := by
      rw [retained.occurrence_lengths]
      exact List.getElem?_eq_some_iff.mp atTx |>.1
    let view := projection.view.transactions[ordinal]
    have atView : projection.view.transactions[ordinal]? = some view := List.getElem?_eq_getElem inside
    obtain ⟨planned, projected, eqView, found, roles⟩ := retained.transaction_at_role atView
    have eqTx : projected = tx := Option.some.inj (found.symm.trans atTx)
    subst projected
    exact ⟨view, eqView ▸ originalTransaction_of_roles framed (eqView.symm ▸ atView) roles⟩

/-- The landed V6 relation supplies only the selected occurrence; it says
nothing about the surrounding DTO or its block commitments. -/
theorem originalTransaction_of_v6BlockComputed
    {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {raw : ByteArray}
    {blockView : Zcash.Block.Supported.View} {ordinal : Nat}
    {original view : Zcash.Transaction.V6.View} {tx : Transaction}
    (source : V6ComputedProjection.BlockComputed blake raw blockView ordinal original view tx) :
    OriginalTransaction sha blake raw blockView ordinal (.v6 original) tx := by
  obtain ⟨wire, indexed, rfl, _, _, record⟩ := source
  exact originalTransaction_of_fields wire indexed record.identity record.version record.inputs record.outputs

/-- The landed selected V5 producer has the same original-field relation
as a transaction of a completely certified block. -/
theorem originalTransaction_of_v5BlockComputed
    {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {raw : ByteArray}
    {blockView : Zcash.Block.Supported.View} {ordinal : Nat}
    {view : V5.View} {tx : Transaction}
    (source : V5ComputedProjection.BlockComputed blake raw blockView ordinal view tx) :
    OriginalTransaction sha blake raw blockView ordinal (.v5 view) tx := by
  obtain ⟨id, _, identity, _, fields⟩ := source.roles
  obtain ⟨_, bytes, _, _⟩ := source.source.transaction_at source.indexed
  apply originalTransaction_of_fields source.source source.indexed
  · exact ⟨id, identity, by rw [fields]; rfl⟩
  · rw [fields]; rfl
  · rw [fields]
    exact congrArg (fun raw => view.inputs.map (originalInput raw)) bytes
  · rw [fields]
    exact congrArg (fun raw => (V5Projection.fields view).outputs.map (originalOutput raw)) bytes

theorem originalTransaction_of_legacyPredecessor
    {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {raw : ByteArray}
    {blockView : Zcash.Block.Supported.View} {ordinal : Nat}
    {view : Supported.View} {tx : Transaction}
    (wire : ViewWireSpec ⟨raw, 0, raw.size⟩ blockView ⟨raw, raw.size, raw.size⟩)
    (indexed : blockView.transactions[ordinal]? = some view)
    (source : V5SignatureDigest.LegacyPredecessor sha view tx) :
    OriginalTransaction sha blake raw blockView ordinal view tx := by
  obtain ⟨domain, bounded, id, identity, fields⟩ := source
  have hashEq : tx.hash = id := by
    rw [fields]
    cases view <;> first | rfl | exact False.elim domain
  exact originalTransaction_of_legacyFields wire indexed (hashEq.symm ▸ identity) fields

theorem OriginalTransaction.originalOutputAt
    {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {raw : ByteArray}
    {blockView : Zcash.Block.Supported.View} {ordinal outputOrdinal : Nat}
    {view : Supported.View} {tx : Transaction} {output : Output}
    (source : OriginalTransaction sha blake raw blockView ordinal view tx)
    (atOutput : tx.outputs[outputOrdinal]? = some output) :
    ∃ wireOutput, view.outputs[outputOrdinal]? = some wireOutput ∧ output = originalOutput raw wireOutput := by
  rw [source.outputs, List.getElem?_map] at atOutput
  obtain ⟨wireOutput, found, eq⟩ := Option.map_eq_some_iff.mp atOutput
  exact ⟨wireOutput, found, eq.symm⟩

/-- Recover the common original block frame and the selected original
transaction view at an actual historical DTO ordinal. -/
theorem OriginalBlock.originalTransactionAt
    {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {ordinal : Nat} {tx : Transaction}
    (source : OriginalBlock sha blake raw block)
    (atTx : block.transactions[ordinal]? = some tx) :
    ∃ blockView original,
      ViewWireSpec ⟨raw, 0, raw.size⟩ blockView ⟨raw, raw.size, raw.size⟩ ∧
      OriginalTransaction sha blake raw blockView ordinal original tx := by
  obtain ⟨blockView, wire, _, _, atOrdinal⟩ := source
  obtain ⟨original, transaction⟩ := atOrdinal ordinal tx atTx
  exact ⟨blockView, original, wire, transaction⟩

/-- The record at the exact output ordinal comes from the original amount
and script payload, even when another occurrence has identical contents. -/
theorem OriginalBlock.originalOutputAt
    {sha : Zcash.Primitives.Sha256.Interpretation}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {raw : ByteArray}
    {block : Zcash.Primitives.Historical.Block} {ordinal outputOrdinal : Nat}
    {tx : Transaction} {output : Output}
    (source : OriginalBlock sha blake raw block)
    (atTx : block.transactions[ordinal]? = some tx)
    (atOutput : tx.outputs[outputOrdinal]? = some output) :
    ∃ blockView original wireOutput,
      ViewWireSpec ⟨raw, 0, raw.size⟩ blockView ⟨raw, raw.size, raw.size⟩ ∧
      OriginalTransaction sha blake raw blockView ordinal original tx ∧
      original.outputs[outputOrdinal]? = some wireOutput ∧ output = originalOutput raw wireOutput := by
  obtain ⟨blockView, original, wire, transaction⟩ := source.originalTransactionAt atTx
  obtain ⟨wireOutput, found, eq⟩ := transaction.originalOutputAt atOutput
  exact ⟨blockView, original, wireOutput, wire, transaction, found, eq⟩

end Zcash.Validation.Historical.UtxoProvenance
