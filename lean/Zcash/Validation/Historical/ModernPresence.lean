module

public import Zcash.Validation.Historical.MixedBlockProjectionProofs
public import Zcash.Validation.Historical.MixedBlockValidationSpec
public import Zcash.Validation.Historical.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.ModernPresence

open Zcash.Network.Historical Zcash.Upgrades.Historical Zcash.Primitives.Historical
open Zcash.Pools.Orchard
open Zcash.Pools.Orchard.Historical (hasInputs hasOutputs)
open MixedBlockProjection (PlannedTransaction)

/-- An action contributes an input only when there is a serialized action
and the spend-enable bit is set. Its balance and cross-address bit do not
supply presence. -/
def ActionInputs (component : WireV5.View) : Prop :=
  ∃ tail, component.tail = some tail ∧ tail.flags.toNat % 2 = 1 ∧ component.actions ≠ []

def ActionOutputs (component : WireV5.View) : Prop :=
  ∃ tail, component.tail = some tail ∧ tail.flags.toNat / 2 % 2 = 1 ∧ component.actions ≠ []

/-- The selected consolidated-protocol V5 rule has no NU6.3 sunset. It
is a property of the original layout, not a condition on an Ironwood field
or on the candidate era. -/
def V5Inputs (view : Zcash.Transaction.V5.View) : Prop :=
  view.inputs ≠ [] ∨ view.sapling.spends ≠ [] ∨ ActionInputs view.orchard

def V5Outputs (view : Zcash.Transaction.V5.View) : Prop :=
  view.outputs ≠ [] ∨ view.sapling.outputs ≠ [] ∨ ActionOutputs view.orchard

/-- V6 uses the same three categories and separately counts enabled
Ironwood actions. Bundle/era admission is checked independently. -/
def V6Inputs (view : Zcash.Transaction.V6.View) : Prop :=
  view.inputs ≠ [] ∨ view.sapling.spends ≠ [] ∨ ActionInputs view.orchard ∨ ActionInputs view.ironwood

def V6Outputs (view : Zcash.Transaction.V6.View) : Prop :=
  view.outputs ≠ [] ∨ view.sapling.outputs ≠ [] ∨ ActionOutputs view.orchard ∨ ActionOutputs view.ironwood

private theorem v5OrchardPresence (view : Zcash.Transaction.V5.View) :
    let orchard := (V5Projection.fields view).orchardBundle
    (hasInputs orchard = true ↔ ActionInputs view.orchard) ∧
      (hasOutputs orchard = true ↔ ActionOutputs view.orchard) := by
  cases h : view.orchard.tail <;>
    simp [V5Projection.Body.orchardBundle, V5Projection.fields, h, hasInputs, hasOutputs,
      ActionInputs, ActionOutputs, V5Projection.OrchardFlags.enableSpends,
      V5Projection.OrchardFlags.enableOutputs]

private theorem v6ActionPresence (component : WireV5.View) :
    let bundle := V6Projection.sourceComponentBundle component
    (hasInputs bundle = true ↔ ActionInputs component) ∧
      (hasOutputs bundle = true ↔ ActionOutputs component) := by
  cases h : component.tail <;>
    simp [V6Projection.sourceComponentBundle, h, hasInputs, hasOutputs, ActionInputs, ActionOutputs,
      V6Projection.Body.enableSpends, V6Projection.Body.enableOutputs]

theorem v5ProjectedPresence {index view admission transactionId authorization transaction}
    (fields : transaction = V5ComputedProjection.assemble (V5Projection.Scope.ofView index view)
      (V5Projection.fields view) admission transactionId authorization ⟨rfl, rfl, rfl⟩) :
    (SourceTransactionInputs transaction ↔ V5Inputs view) ∧
      (SourceTransactionOutputs transaction ↔ V5Outputs view) := by
  subst transaction
  obtain ⟨orchardIn, orchardOut⟩ := v5OrchardPresence view
  have sapling : (V5Projection.fields view).saplingSpends.getD [] ≠ [] ↔ view.sapling.spends ≠ [] := by
    cases h : view.sapling.anchor with
    | none =>
      have empty : view.sapling.spends = [] := admission.saplingNoAnchorEmpty h
      simp [V5Projection.Body.saplingSpends, V5Projection.fields, h, empty]
    | some anchor => simp [V5Projection.Body.saplingSpends, V5Projection.fields, h]
  constructor
  · change ((V5Projection.fields view).transparentInputs ≠ [] ∨ ([] : List _) ≠ [] ∨
      (V5Projection.fields view).saplingSpends.getD [] ≠ [] ∨
      hasInputs (V5Projection.fields view).orchardBundle = true ∨ hasInputs none = true) ↔ _
    rw [sapling, orchardIn]
    simp [V5Projection.Body.transparentInputs, V5Projection.fields, hasInputs, V5Inputs]
  · change ((V5Projection.fields view).transparentOutputs ≠ [] ∨ ([] : List _) ≠ [] ∨
      (V5Projection.fields view).saplingCommitments ≠ [] ∨
      hasOutputs (V5Projection.fields view).orchardBundle = true ∨ hasOutputs none = true) ↔ _
    rw [orchardOut]
    simp [V5Projection.Body.transparentOutputs, V5Projection.Body.saplingCommitments,
      V5Projection.fields, hasOutputs, V5Outputs]

theorem v6ProjectedPresence {blake raw view transaction}
    (record : V6ComputedProjection.Record blake raw view transaction) :
    (SourceTransactionInputs transaction ↔ V6Inputs view) ∧
      (SourceTransactionOutputs transaction ↔ V6Outputs view) := by
  obtain ⟨orchardIn, orchardOut⟩ := v6ActionPresence view.orchard
  obtain ⟨ironwoodIn, ironwoodOut⟩ := v6ActionPresence view.ironwood
  have sapling : V6Projection.sourceSaplingSpends view ≠ [] ↔ view.sapling.spends ≠ [] := by
    cases h : view.sapling.anchor with
    | none =>
      have empty : view.sapling.spends = [] := record.admission.2.1 h
      simp [V6Projection.sourceSaplingSpends, h, empty]
    | some anchor => simp [V6Projection.sourceSaplingSpends, h]
  constructor
  · simp [SourceTransactionInputs, record.inputs, record.joinSplits, record.saplingSpends,
      record.orchard, record.ironwood, V6Projection.sourceTransparentInputs, sapling,
      orchardIn, ironwoodIn, V6Inputs]
  · simp [SourceTransactionOutputs, record.outputs, record.joinSplits, record.saplingCommitments,
      record.orchard, record.ironwood, V6Projection.sourceTransparentOutputs,
      V6Projection.sourceSaplingCommitments, orchardOut, ironwoodOut, V6Outputs]

/-- This equivalence concerns the two actual front-of-admission guards, not
later version, branch, amount, restriction, or authorization checks. -/
theorem guards_iff (transaction : Transaction) :
    ((!transaction.inputs.isEmpty || shieldedInputs transaction) = true ↔
      SourceTransactionInputs transaction) ∧
    ((!transaction.outputs.isEmpty || shieldedOutputs transaction) = true ↔
      SourceTransactionOutputs transaction) := by
  simp [SourceTransactionInputs, SourceTransactionOutputs, shieldedInputs, shieldedOutputs, or_assoc]

/-- Missing either side is refused by the actual contextual checker. This is
not a claim that satisfying presence alone is sufficient for acceptance. -/
theorem transactionChecks_missingSide (consensus : Consensus) (selected : Policy) (height time : Nat)
    (transaction : Transaction)
    (missing : ¬ SourceTransactionInputs transaction ∨ ¬ SourceTransactionOutputs transaction) :
    transactionChecks consensus selected height time transaction = .error .transactionShape := by
  rcases guards_iff transaction with ⟨inputs, outputs⟩
  rcases missing with missing | missing
  · have noInputs : (!transaction.inputs.isEmpty || shieldedInputs transaction) = false := by
      cases h : (!transaction.inputs.isEmpty || shieldedInputs transaction)
      · rfl
      · exact (missing (inputs.mp h)).elim
    cases size : transactionShape transaction <;>
      simp [transactionChecks, size, noInputs, require, bind, Except.bind]
  · have noOutputs : (!transaction.outputs.isEmpty || shieldedOutputs transaction) = false := by
      cases h : (!transaction.outputs.isEmpty || shieldedOutputs transaction)
      · rfl
      · exact (missing (outputs.mp h)).elim
    cases size : transactionShape transaction <;>
      cases inputs : (!transaction.inputs.isEmpty || shieldedInputs transaction) <;>
        simp [transactionChecks, size, inputs, noOutputs, require, bind, Except.bind]

theorem v5Projection_at {sha blake cursor} {projection : MixedBlockProjection.Projection}
    {index : Nat} {view : Zcash.Transaction.V5.View}
    (source : MixedBlockProjection.Source sha blake cursor projection)
    (atView : projection.view.transactions[index]? = some (.v5 view)) :
    ∃ tx, projection.block.transactions[index]? = some tx ∧
      (SourceTransactionInputs tx ↔ V5Inputs view) ∧ (SourceTransactionOutputs tx ↔ V5Outputs view) := by
  obtain ⟨planned, tx, planView, atTx, role⟩ := source.transaction_at_role atView
  cases role with
  | @preV5 index original domain bounded transaction plans transactions identity fields tail =>
    cases original <;> first | exact False.elim domain | simp [PlannedTransaction.view] at planView
  | @v5 index original admission transactionId authorization transaction plans transactions identity auth fields tail =>
    injection planView with same
    subst original
    exact ⟨tx, atTx, v5ProjectedPresence fields⟩
  | @v6 index original admission transaction plans transactions record tail =>
    simp [PlannedTransaction.view] at planView

/-- The original V5 occurrence passed the V5 presence clauses. Its containing
height and era come from the actual parent and its validated deployment,
including at/after NU6.3. Neither presence nor grammar replaces the other
transaction conditions. -/
theorem prepared_v5 {sha blake before cursor receivedAt} {scope : MixedBlockValidation.Prepared}
    {index : Nat} {view : Zcash.Transaction.V5.View}
    (source : MixedBlockValidation.PreparedSource sha blake before cursor receivedAt scope)
    (ready : prepareBlock before scope.commitments.projection.block receivedAt = .ok scope.prepared)
    (atView : scope.commitments.projection.view.transactions[index]? = some (.v5 view)) :
    Zcash.Transaction.V5.ViewWireSpec view.cursor view view.next ∧ view.cursor.bytes = cursor.bytes ∧
    sourceEraAt before.profile.consensus (before.height + 1) = some scope.prepared.era ∧
    ∃ tx, scope.prepared.block.transactions[index]? = some tx ∧
      SourceTransaction before.profile.consensus scope.prepared.era (before.height + 1)
        scope.commitments.projection.block.time tx ∧ V5Inputs view ∧ V5Outputs view := by
  have projection := source.commitments.projection
  obtain ⟨tx, atTx, inputs, outputs⟩ := v5Projection_at projection atView
  have atPrepared := source.binding.2.1.symm ▸ atTx
  have transaction := prepareBlock_success_transactions _ _ _ _ ready tx (List.mem_of_getElem? atPrepared)
  obtain ⟨plan, _, wire, _, _, assembled⟩ := projection
  have framed : Zcash.Block.Supported.ViewWireSpec cursor scope.commitments.projection.view
      { cursor with position := cursor.limit } := (congrArg MixedBlockProjection.Projection.view assembled).symm ▸ wire
  obtain ⟨grammar, bytes, _, _⟩ := framed.v5_transaction_at atView
  exact ⟨grammar, bytes, source.admission.eraSelected, tx, atPrepared, transaction,
    inputs.mp transaction.2.2.2.2.2.2.2.1, outputs.mp transaction.2.2.2.2.2.2.2.2.1⟩

/-- The distinct V6 rule applies to the actual original occurrence in the
same selected context, including a mixed block containing V5 transactions. -/
theorem prepared_v6 {sha blake before cursor receivedAt} {scope : MixedBlockValidation.Prepared}
    {index : Nat} {view : Zcash.Transaction.V6.View}
    (source : MixedBlockValidation.PreparedSource sha blake before cursor receivedAt scope)
    (ready : prepareBlock before scope.commitments.projection.block receivedAt = .ok scope.prepared)
    (atView : scope.commitments.projection.view.transactions[index]? = some (.v6 view)) :
    Zcash.Transaction.V6.ViewWireSpec view.cursor view view.next ∧ view.cursor.bytes = cursor.bytes ∧
    sourceEraAt before.profile.consensus (before.height + 1) = some scope.prepared.era ∧
    ∃ tx, scope.prepared.block.transactions[index]? = some tx ∧
      SourceTransaction before.profile.consensus scope.prepared.era (before.height + 1)
        scope.commitments.projection.block.time tx ∧ V6Inputs view ∧ V6Outputs view := by
  have projection := source.commitments.projection
  obtain ⟨_, tx, _, _, atTx, _, _, record, _⟩ := projection.v6_leaves_at atView
  obtain ⟨inputs, outputs⟩ := v6ProjectedPresence record
  have atPrepared := source.binding.2.1.symm ▸ atTx
  have transaction := prepareBlock_success_transactions _ _ _ _ ready tx (List.mem_of_getElem? atPrepared)
  obtain ⟨plan, _, wire, _, _, assembled⟩ := projection
  have framed : Zcash.Block.Supported.ViewWireSpec cursor scope.commitments.projection.view
      { cursor with position := cursor.limit } := (congrArg MixedBlockProjection.Projection.view assembled).symm ▸ wire
  obtain ⟨grammar, bytes, _, _⟩ := framed.v6_transaction_at atView
  exact ⟨grammar, bytes, source.admission.eraSelected, tx, atPrepared, transaction,
    inputs.mp transaction.2.2.2.2.2.2.2.1, outputs.mp transaction.2.2.2.2.2.2.2.2.1⟩

end Zcash.Validation.Historical.ModernPresence
