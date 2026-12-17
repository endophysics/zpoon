module

public import Zcash.Validation.Historical.V5PrefixProofs
public import Zcash.Validation.Historical.V6ComputedProjectionProofs
public import Zcash.Validation.Historical.V6PrefixExec

@[expose] public section

namespace Zcash.Validation.Historical.V6SignatureDigest

open Zcash.Transaction
open Zcash.Validation.Historical.V6Projection

attribute [local simp] bind pure Except.bind Except.pure Except.mapError


private theorem mapError_ok {α ε δ : Type} (f : ε → δ) {source : Except ε α} {value : α}
    (accepted : source.mapError f = .ok value) : source = .ok value := by
  cases source <;> simp_all
/-- A successful predecessor projection is an actual source-bound V1-V6 DTO.
The V6 branch carries both computed digest roles from its restricted original
occurrence; legacy and V5 evidence is the existing scoped proof. -/
theorem projectPredecessor_success {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray}
    {blockView : Zcash.Block.Supported.View} {block : Zcash.Primitives.Historical.Block}
    {index : Nat} {view : Supported.View} {tx : Transaction}
    (source : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ blockView ⟨raw, raw.size, raw.size⟩)
    (wireAt : blockView.transactions[index]? = some view) (dtoAt : block.transactions[index]? = some tx)
    (computed : projectPredecessor sha hash index view = .ok tx) :
    OriginalPredecessor sha hash raw blockView block index view tx := by
  cases view with
  | legacy legacy =>
      change (V5SignatureDigest.projectPredecessor sha hash index (.legacy legacy)).mapError
        PrefixError.legacyV5 = .ok tx at computed
      have checked := mapError_ok PrefixError.legacyV5 computed
      obtain ⟨wire, dto, backing, related, outputs⟩ :=
        V5SignatureDigest.projectPredecessor_success source wireAt dtoAt checked
      rcases related with legacy | v5
      · exact ⟨wire, dto, backing, .inl legacy, outputs⟩
      · exact ⟨wire, dto, backing, .inr (.inl v5), outputs⟩
  | v3 v3 =>
      change (V5SignatureDigest.projectPredecessor sha hash index (.v3 v3)).mapError
        PrefixError.legacyV5 = .ok tx at computed
      have checked := mapError_ok PrefixError.legacyV5 computed
      obtain ⟨wire, dto, backing, related, outputs⟩ :=
        V5SignatureDigest.projectPredecessor_success source wireAt dtoAt checked
      rcases related with legacy | v5
      · exact ⟨wire, dto, backing, .inl legacy, outputs⟩
      · exact ⟨wire, dto, backing, .inr (.inl v5), outputs⟩
  | v4 v4 =>
      change (V5SignatureDigest.projectPredecessor sha hash index (.v4 v4)).mapError
        PrefixError.legacyV5 = .ok tx at computed
      have checked := mapError_ok PrefixError.legacyV5 computed
      obtain ⟨wire, dto, backing, related, outputs⟩ :=
        V5SignatureDigest.projectPredecessor_success source wireAt dtoAt checked
      rcases related with legacy | v5
      · exact ⟨wire, dto, backing, .inl legacy, outputs⟩
      · exact ⟨wire, dto, backing, .inr (.inl v5), outputs⟩
  | v5 v5 =>
      change (V5SignatureDigest.projectPredecessor sha hash index (.v5 v5)).mapError
        PrefixError.legacyV5 = .ok tx at computed
      have checked := mapError_ok PrefixError.legacyV5 computed
      obtain ⟨wire, dto, backing, related, outputs⟩ :=
        V5SignatureDigest.projectPredecessor_success source wireAt dtoAt checked
      rcases related with legacy | v5
      · exact ⟨wire, dto, backing, .inl legacy, outputs⟩
      · exact ⟨wire, dto, backing, .inr (.inl v5), outputs⟩
  | v6 original =>
      change (V6ComputedProjection.fromView hash (restrictOccurrence original)).mapError
        (PrefixError.v6Projection index) = .ok tx at computed
      have checked := mapError_ok (PrefixError.v6Projection index) computed
      have selected : V6ComputedProjection.computedAt hash blockView index =
          .ok (tx, restrictOccurrence original) := by
        simp [V6ComputedProjection.computedAt, bodyAt_v6 blockView index original wireAt,
          Zcash.Validation.Historical.V6Projection.fields, checked]
      have bound := V6ComputedProjection.computedAt_success_at source wireAt selected
      obtain ⟨_, backing, _, _⟩ := source.transaction_at wireAt
      change original.cursor.bytes = raw at backing
      refine ⟨wireAt, dtoAt, backing, .inr (.inr ⟨original, restrictOccurrence original, rfl, bound⟩), ?_⟩
      simpa [sourceTransparentOutputs, restrictOccurrence, Zcash.Transaction.Supported.View.outputs,
        Zcash.Transaction.V6.View.outputs, Zcash.Transaction.V5.View.replaceSource,
        Zcash.Transaction.V6.View.replaceSource] using bound.record.outputs

private theorem checkPredecessors_at {sha : LegacyHash} {hash : V6Hash} {count ordinal : Nat}
    {views : List Supported.View} {dtos : List Transaction}
    (checked : checkPredecessors sha hash ordinal count views dtos = .ok ())
    {index : Nat} (inside : index < count) :
    ∃ view tx, views[index]? = some view ∧ dtos[index]? = some tx ∧
      projectPredecessor sha hash (ordinal + index) view = .ok tx := by
  induction count generalizing ordinal views dtos index with
  | zero => exact (Nat.not_lt_zero _ inside).elim
  | succ count ih =>
      cases views with
      | nil => simp [checkPredecessors] at checked
      | cons view views =>
          cases dtos with
          | nil => simp [checkPredecessors] at checked
          | cons dto dtos =>
              cases computed : projectPredecessor sha hash ordinal view with
              | error error => simp [checkPredecessors, computed] at checked
              | ok tx =>
                  by_cases equal : tx = dto
                  · have tail : checkPredecessors sha hash (ordinal + 1) count views dtos = .ok () := by
                      simpa [checkPredecessors, computed, equal] using checked
                    cases index with
                    | zero => exact ⟨view, dto, rfl, rfl, by simpa [equal] using computed⟩
                    | succ index =>
                        obtain ⟨wire, dto, wireAt, dtoAt, projected⟩ :=
                          ih tail (Nat.lt_of_succ_lt_succ inside)
                        exact ⟨wire, dto, by simpa using wireAt, by simpa using dtoAt,
                          by simpa [Nat.add_assoc, Nat.add_comm 1 index] using projected⟩
                  · simp [checkPredecessors, computed, equal] at checked

/-- A successful prefix guard derives original ordinal, full retained DTO, and
version-appropriate computed identity for every preceding transaction. -/
theorem checkPredecessors_success {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray}
    {blockView : Zcash.Block.Supported.View} {block : Zcash.Primitives.Historical.Block} {index : Nat}
    (source : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ blockView ⟨raw, raw.size, raw.size⟩)
    (checked : checkPredecessors sha hash 0 index blockView.transactions block.transactions = .ok ()) :
    OriginalPrefix sha hash raw blockView block index := by
  refine ⟨source, ?_⟩
  intro j before
  obtain ⟨view, dto, wireAt, dtoAt, computed⟩ := checkPredecessors_at checked before
  exact ⟨view, dto, projectPredecessor_success source wireAt dtoAt (by simpa using computed)⟩

/-- Replace a predecessor DTO lookup in the actual ordered resolution by its
checked original output witness.  Parent lookups remain relative to `state`. -/
theorem OriginalPrefix.bindResolved {sha : LegacyHash} {hash : V6Hash} {raw : ByteArray}
    {blockView : Zcash.Block.Supported.View} {state : State} {block : Zcash.Primitives.Historical.Block}
    {index : Nat} {inputs : List TxInput} {previous : List Output}
    (checkedPrefix : OriginalPrefix sha hash raw blockView block index)
    (resolved : ResolvedPredecessors state block index inputs previous) :
    OrderedOriginalOutputs sha hash raw blockView state block index inputs previous := by
  intro i output outputAt
  obtain ⟨input, inputAt, parent | earlier⟩ := resolved i output outputAt
  · exact ⟨input, inputAt, .inl parent⟩
  · obtain ⟨j, tx, before, dtoAt, id, dtoOutput⟩ := earlier
    obtain ⟨view, checked, predecessor⟩ := checkedPrefix.atIndex j before
    have equal : checked = tx := Option.some.inj (predecessor.dtoAt.symm.trans dtoAt)
    subst checked
    rw [predecessor.outputs, List.getElem?_map] at dtoOutput
    cases wireAt : view.outputs[input.point.index.toNat]? with
    | none => simp [wireAt] at dtoOutput
    | some wireOutput =>
        exact ⟨input, inputAt, .inr ⟨j, before, view, tx, wireOutput, predecessor, id, wireAt,
          by simpa [wireAt, eq_comm] using dtoOutput⟩⟩

end Zcash.Validation.Historical.V6SignatureDigest
