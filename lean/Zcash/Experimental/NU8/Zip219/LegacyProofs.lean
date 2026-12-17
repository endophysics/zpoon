module

public import Zcash.Experimental.NU8.Zip219.LegacyExec
public import Zcash.Transaction.V5.Proofs
public import Zcash.Transaction.V6.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Zip219

open Zcash.Encoding.Fields
open Zcash.Transaction

theorem legacyCoinbase_iff (inputs : List Transparent.Wire.InputView) :
    legacyCoinbase inputs = true ↔ LegacyCoinbase inputs := by
  cases inputs with
  | nil => simp [legacyCoinbase, LegacyCoinbase]
  | cons input rest =>
    cases rest with
    | nil => simp [legacyCoinbase, LegacyCoinbase]
    | cons next rest => simp [legacyCoinbase, LegacyCoinbase]

theorem legacyFields_iff (version branch : Nat) (inputs : List Transparent.Wire.InputView)
    (sapling : Zcash.Pools.Sapling.WireV5.View) (f : Facts) :
    LegacyFields version branch inputs sapling f ↔ f = legacyFacts version branch inputs sapling := by
  have coin := legacyCoinbase_iff inputs
  constructor
  · intro h
    rcases h with ⟨a,b,c,d,e,g,k,l⟩
    cases f with
    | mk fv fb fp fph fs fo fc fi =>
      simp only at *
      have eqcoin : fc = legacyCoinbase inputs := by
        cases fc <;> cases hc : legacyCoinbase inputs <;> simp_all
      simp_all [legacyFacts]
  · intro h
    subst f
    simp [LegacyFields, legacyFacts, coin]

theorem decode5_iff (c : Cursor) (f : Facts) : decode5 c = .ok f ↔ Source5 c f := by
  simp only [Source5, legacyFields_iff, ← V5.decodeExact_view_iff]
  cases h : V5.decodeExact c with
  | error err => simp [decode5, h]
  | ok view => simp [decode5, h, eq_comm]

theorem decode6_iff (c : Cursor) (f : Facts) : decode6 c = .ok f ↔ Source6 c f := by
  simp only [Source6, legacyFields_iff, ← V6.decodeExact_view_iff]
  cases h : V6.decodeExact c with
  | error err => simp [decode6, h]
  | ok view => simp [decode6, h, eq_comm]

/-- The exact field relation agrees with the existing historical Sapling flow,
for any projection whose retained signed balance is the source balance. -/
theorem legacyFields_sourceContributions
    {version branch : Nat} {inputs : List Transparent.Wire.InputView}
    {sapling : Zcash.Pools.Sapling.WireV5.View} {f : Facts}
    {transaction : Zcash.Validation.Historical.Transaction}
    (fields : LegacyFields version branch inputs sapling f)
    (balance : transaction.saplingBalance = (sapling.balance.map Prod.fst).getD 0)
    (previous : List Zcash.Validation.Historical.Output) :
    (Zcash.Validation.Historical.PoolEffects.sourceContributions transaction previous).sapling = f.flow := by
  simp [Zcash.Validation.Historical.PoolEffects.sourceContributions, Facts.flow, Facts.balance,
    balance, fields.2.2.2.1]

/-- The physical signed value exists exactly for a nonempty Sapling bundle. -/
theorem sapling_physical_presence {c next : Cursor} {view : Zcash.Pools.Sapling.WireV5.View}
    (wire : Zcash.Pools.Sapling.WireV5.ViewWireSpec c view next) :
    view.balance.isSome = !(view.spends.isEmpty && view.outputs.isEmpty) := by
  obtain ⟨_, _, _, _, _, _, tail⟩ := wire
  cases hs : view.spends <;> cases ho : view.outputs <;>
    simp_all [Zcash.Pools.Sapling.WireV5.ActiveTailWireSpec]
  all_goals
    obtain ⟨_, _, balance, _⟩ := tail
    simp [balance]

theorem source5_physical_presence {c : Cursor} {f : Facts} (source : Source5 c f) :
    f.physical.isSome = f.present := by
  obtain ⟨view, wire, fields⟩ := source
  obtain ⟨_, _, _, _, _, _, body⟩ := wire
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sapling, _⟩ := body
  rw [fields.2.2.2.1, fields.2.2.1]
  simpa using sapling_physical_presence sapling

theorem source6_physical_presence {c : Cursor} {f : Facts} (source : Source6 c f) :
    f.physical.isSome = f.present := by
  obtain ⟨view, wire, fields⟩ := source
  obtain ⟨_, _, _, front, _⟩ := wire
  obtain ⟨_, _, _, _, _, body⟩ := front
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sapling, _⟩ := body
  rw [fields.2.2.2.1, fields.2.2.1]
  simpa [V6.View.sapling] using sapling_physical_presence sapling

theorem legacyCoinbase_inputs (inputs : List Transparent.Wire.InputView)
    (raw : ByteArray) (transaction : Zcash.Validation.Historical.Transaction)
    (projected : transaction.inputs = inputs.map (fun input =>
      { point := input.previousOutput, sequence := input.sequence.toNat,
        scriptSig := input.scriptSig.extract raw })) :
    Zcash.Validation.Historical.isCoinbase transaction = legacyCoinbase inputs := by
  simp only [Zcash.Validation.Historical.isCoinbase, projected]
  cases inputs with
  | nil => rfl
  | cons input rest => cases rest <;> rfl

theorem source5_assembled_fields {f : Facts} {view : V5.View}
    (fields : LegacyFields 5 view.branchId.toNat view.inputs view.sapling f)
    (roles : Zcash.Validation.Historical.V5Projection.Roles)
    (scope : Zcash.Validation.Historical.V5Projection.Scope)
    (admission : Zcash.Validation.Historical.V5Projection.DTOAdmission
      (Zcash.Validation.Historical.V5Projection.fields view))
    (bound : Zcash.Validation.Historical.V5Projection.Scope.FromBody scope
      (Zcash.Validation.Historical.V5Projection.fields view)) :
    let tx := Zcash.Validation.Historical.V5Projection.assemble roles scope
      (Zcash.Validation.Historical.V5Projection.fields view) admission bound
    Zcash.Validation.Historical.isCoinbase tx = f.coinbase ∧ tx.saplingCommitments.length = f.outputs := by
  have eq := (legacyFields_iff _ _ _ _ _).mp fields
  subst f
  constructor
  · exact legacyCoinbase_inputs view.inputs view.bytes _ rfl
  · simp [Zcash.Validation.Historical.V5Projection.assemble,
      Zcash.Validation.Historical.V5Projection.fields,
      Zcash.Validation.Historical.V5Projection.Body.saplingCommitments, legacyFacts]

theorem source6_assembled_fields {f : Facts} {view : V6.View}
    (fields : LegacyFields 6 view.branchId.toNat view.inputs view.sapling f)
    (roles : Zcash.Validation.Historical.V6Projection.Roles)
    (scope : Zcash.Validation.Historical.V6Projection.Scope)
    (admission : Zcash.Validation.Historical.V6Projection.DTOAdmission
      (Zcash.Validation.Historical.V6Projection.fields view))
    (bound : Zcash.Validation.Historical.V6Projection.Scope.FromBody scope
      (Zcash.Validation.Historical.V6Projection.fields view)) :
    let tx := Zcash.Validation.Historical.V6Projection.assemble roles scope
      (Zcash.Validation.Historical.V6Projection.fields view) admission bound
    Zcash.Validation.Historical.isCoinbase tx = f.coinbase ∧ tx.saplingCommitments.length = f.outputs := by
  have eq := (legacyFields_iff _ _ _ _ _).mp fields
  subst f
  constructor
  · exact legacyCoinbase_inputs view.inputs view.bytes _ rfl
  · simp [Zcash.Validation.Historical.V6Projection.assemble,
      Zcash.Validation.Historical.V6Projection.assembleDigests,
      Zcash.Validation.Historical.V6Projection.fields,
      Zcash.Validation.Historical.V6Projection.Body.saplingCommitments,
      Zcash.Validation.Historical.V6Projection.Body.sapling, legacyFacts]

/-- V5's existing projection retains precisely the source balance. -/
theorem source5_assembled_flow {f : Facts} {view : V5.View}
    (fields : LegacyFields 5 view.branchId.toNat view.inputs view.sapling f)
    (roles : Zcash.Validation.Historical.V5Projection.Roles)
    (scope : Zcash.Validation.Historical.V5Projection.Scope)
    (admission : Zcash.Validation.Historical.V5Projection.DTOAdmission
      (Zcash.Validation.Historical.V5Projection.fields view))
    (bound : Zcash.Validation.Historical.V5Projection.Scope.FromBody scope
      (Zcash.Validation.Historical.V5Projection.fields view))
    (previous : List Zcash.Validation.Historical.Output) :
    (Zcash.Validation.Historical.PoolEffects.sourceContributions
      (Zcash.Validation.Historical.V5Projection.assemble roles scope
        (Zcash.Validation.Historical.V5Projection.fields view) admission bound) previous).sapling = f.flow := by
  apply legacyFields_sourceContributions fields
  cases h : view.sapling.balance <;>
    simp [Zcash.Validation.Historical.V5Projection.assemble,
      Zcash.Validation.Historical.V5Projection.fields,
      Zcash.Validation.Historical.V5Projection.Body.saplingBalance, h]

theorem source6_assembled_flow {f : Facts} {view : V6.View}
    (fields : LegacyFields 6 view.branchId.toNat view.inputs view.sapling f)
    (roles : Zcash.Validation.Historical.V6Projection.Roles)
    (scope : Zcash.Validation.Historical.V6Projection.Scope)
    (admission : Zcash.Validation.Historical.V6Projection.DTOAdmission
      (Zcash.Validation.Historical.V6Projection.fields view))
    (bound : Zcash.Validation.Historical.V6Projection.Scope.FromBody scope
      (Zcash.Validation.Historical.V6Projection.fields view))
    (previous : List Zcash.Validation.Historical.Output) :
    (Zcash.Validation.Historical.PoolEffects.sourceContributions
      (Zcash.Validation.Historical.V6Projection.assemble roles scope
        (Zcash.Validation.Historical.V6Projection.fields view) admission bound) previous).sapling = f.flow := by
  apply legacyFields_sourceContributions fields
  cases h : view.sapling.balance <;>
    simp [Zcash.Validation.Historical.V6Projection.assemble,
      Zcash.Validation.Historical.V6Projection.assembleDigests,
      Zcash.Validation.Historical.V6Projection.fields,
      Zcash.Validation.Historical.V6Projection.Body.saplingBalance,
      Zcash.Validation.Historical.V6Projection.Body.sapling, h]

theorem source_absent_balance {c : Cursor} {f : Facts} (source : Source5 c f ∨ Source6 c f)
    (absent : f.present = false) : f.physical = none ∧ f.balance = 0 := by
  have h := source.elim source5_physical_presence source6_physical_presence
  rw [absent] at h
  cases e : f.physical <;> simp_all [Facts.balance]

end Zcash.Experimental.NU8.Zip219
