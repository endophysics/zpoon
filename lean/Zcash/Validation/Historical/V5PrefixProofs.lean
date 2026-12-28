module

public import Zcash.Block.Supported.Proofs
public import Zcash.Transaction.Identity.PreV5.Proofs
public import Zcash.Validation.Historical.V5ComputedProjectionProofs
public import Zcash.Validation.Historical.V5PrefixExec

@[expose] public section

namespace Zcash.Validation.Historical.V5SignatureDigest

open Zcash.Transaction
open Zcash.Encoding.Fields (Cursor)

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

private theorem projectLegacyPredecessor_success (sha : LegacyHash) (ordinal : Nat) (view : Supported.View)
    (domain : Identity.PreV5.IdentityDomain view) {tx : Transaction}
    (checked : projectLegacyPredecessor sha ordinal view domain = .ok tx) :
    LegacyPredecessor sha view tx ∧
      tx.outputs = view.outputs.map (fun out => ⟨out.value, out.scriptPubKey.extract view.cursor.bytes⟩) := by
  by_cases bounded : view.outputs.length ≤ UInt32.size
  ·
    let cursor := SupportedBlockProjection.restrictedCursor view
    let id := Identity.PreV5.identify sha (Identity.PreV5.originalBytes cursor)
    have identity : Identity.PreV5.Identity sha (Identity.PreV5.originalBytes cursor) id :=
      (Identity.PreV5.identify_iff sha _ _).mp rfl
    have equal : SupportedProjection.fields (fun _ => id) cursor view domain bounded = tx := by
      simpa [projectLegacyPredecessor, bounded] using checked
    refine ⟨⟨domain, bounded, id, identity, equal.symm⟩, ?_⟩
    rw [← equal]
    cases view with
    | legacy _ => rfl
    | v3 _ => rfl
    | v4 _ => rfl
    | v5 _ => exact False.elim domain
    | v6 _ => exact False.elim domain
  · simp [projectLegacyPredecessor, bounded] at checked

theorem projectPredecessor_success {sha : LegacyHash} {hash : V5Hash} {raw : ByteArray}
    {blockView : Zcash.Block.Supported.View} {block : Zcash.Primitives.Historical.Block}
    {index : Nat} {view : Supported.View} {tx : Transaction}
    (source : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ blockView ⟨raw, raw.size, raw.size⟩)
    (wireAt : blockView.transactions[index]? = some view) (dtoAt : block.transactions[index]? = some tx)
    (computed : projectPredecessor sha hash index view = .ok tx) :
    OriginalPredecessor sha hash raw blockView block index view tx := by
  obtain ⟨_, backing, _, _⟩ := source.transaction_at wireAt
  suffices related : (LegacyPredecessor sha view tx ∨
      ∃ v5, view = .v5 v5 ∧ V5ComputedProjection.BlockComputed hash raw blockView index v5 tx) ∧
      tx.outputs = view.outputs.map (fun out => ⟨out.value, out.scriptPubKey.extract view.cursor.bytes⟩) from
    ⟨wireAt, dtoAt, backing, related.1, by simpa only [backing] using related.2⟩
  cases view with
  | legacy v =>
    have checked := projectLegacyPredecessor_success sha index (.legacy v) True.intro computed
    exact ⟨.inl checked.1, checked.2⟩
  | v3 v =>
    have checked := projectLegacyPredecessor_success sha index (.v3 v) True.intro computed
    exact ⟨.inl checked.1, checked.2⟩
  | v4 v =>
    have checked := projectLegacyPredecessor_success sha index (.v4 v) True.intro computed
    exact ⟨.inl checked.1, checked.2⟩
  | v5 v =>
    have checked : V5ComputedProjection.fromView hash index v = .ok tx := by
      cases projected : V5ComputedProjection.fromView hash index v with
      | error error => simp [projectPredecessor, projected] at computed
      | ok actual => simpa [projectPredecessor, projected] using computed
    have atIndex : V5ComputedProjection.computedAt hash blockView index = .ok tx := by
      simpa [V5ComputedProjection.computedAt, wireAt] using checked
    obtain ⟨_, bound⟩ := V5ComputedProjection.computedAt_success_blockComputed source wireAt atIndex
    obtain ⟨_, _, _, _, assembled⟩ := bound.roles
    exact ⟨.inr ⟨v, rfl, bound⟩, by rw [assembled]; rfl⟩
  | v6 v =>
    simp [projectPredecessor] at computed

private theorem checkPredecessors_at {sha : LegacyHash} {hash : V5Hash} {count ordinal : Nat}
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
              obtain ⟨wire, dto, wireAt, dtoAt, projected⟩ := ih tail (Nat.lt_of_succ_lt_succ inside)
              exact ⟨wire, dto, by simpa using wireAt, by simpa using dtoAt,
                by simpa [Nat.add_assoc, Nat.add_comm 1 index] using projected⟩
          · simp [checkPredecessors, computed, equal] at checked

/-- A successful prefix guard derives original ordinal, identity and fields for
all preceding transactions, not equality to caller-supplied digest witnesses. -/
theorem checkPredecessors_success {sha : LegacyHash} {hash : V5Hash} {raw : ByteArray}
    {blockView : Zcash.Block.Supported.View} {block : Zcash.Primitives.Historical.Block} {index : Nat}
    (source : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ blockView ⟨raw, raw.size, raw.size⟩)
    (checked : checkPredecessors sha hash 0 index blockView.transactions block.transactions = .ok ()) :
    OriginalPrefix sha hash raw blockView block index := by
  refine ⟨source, ?_⟩
  intro j before
  obtain ⟨view, dto, wireAt, dtoAt, computed⟩ := checkPredecessors_at checked before
  exact ⟨view, dto, projectPredecessor_success source wireAt dtoAt (by simpa using computed)⟩

/-- Replace a predecessor DTO lookup in the actual ordered resolution by its
checked original output witness. Parent lookups remain relative to `state`. -/
theorem OriginalPrefix.bindResolved {sha : LegacyHash} {hash : V5Hash} {raw : ByteArray}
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

end Zcash.Validation.Historical.V5SignatureDigest
