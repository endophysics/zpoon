module

public import Zcash.Chain.Historical.SaplingHistorySpec
public import Zcash.Validation.Historical.SaplingTreeOccurrenceProofs
public import Zcash.Validation.Historical.SaplingOwnership
public import Zcash.Validation.Historical.MixedBlockProjectionProofs
public import Zcash.Chain.Historical.ShieldedHistoryProofs

@[expose] public section

namespace Zcash.Chain.Historical.SaplingHistory

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types Zcash.Primitives.Historical
open Zcash.Validation.Historical
open SaplingTreeOccurrences
open Zcash.Pools.Sapling

/-- The ordered Spend values decoded from each physical transaction. Modern
spends have the one physical shared anchor, never a manufactured default. -/
def sourceSpends : Zcash.Transaction.Supported.View → List Spend
  | .v4 view => view.spends.map fun spend => ⟨spend.anchor, spend.nullifier⟩
  | .v5 view => SaplingAuthorization.Occurrence.projectedSpends view.sapling
  | .v6 view => SaplingAuthorization.Occurrence.projectedSpends view.sapling
  | _ => []

def sourceCommitments (view : Zcash.Transaction.Supported.View) : List Hash32 :=
  (outputs view).map (fun output => output.2.2)

private theorem role_fields {sha hash ordinal planned tx}
    (role : MixedBlockProjection.TransactionSource sha hash ordinal [planned] [tx]) :
    tx.saplingSpends = sourceSpends planned.view ∧
      tx.saplingCommitments = sourceCommitments planned.view := by
  cases role with
  | @preV5 index view domain bounded transaction plans transactions identity fields rest =>
      rw [fields]
      cases view <;> first | contradiction | simp [sourceSpends, sourceCommitments, outputs,
        MixedBlockProjection.PlannedTransaction.view, SupportedProjection.fields,
        SupportedProjection.fieldsWithJoinSplits, LegacyProjection.fieldsWithComponents,
        List.map_map, Function.comp_def]
  | @v5 index view admission id auth transaction plans transactions digest authorization fields rest =>
      rw [fields]
      cases anchor : view.sapling.anchor <;>
        simp [sourceSpends, sourceCommitments, outputs, MixedBlockProjection.PlannedTransaction.view,
          SaplingAuthorization.Occurrence.projectedSpends, V5ComputedProjection.assemble,
          V5Projection.Body.saplingSpends, V5Projection.Body.saplingCommitments,
          V5Projection.fields, anchor, List.map_map, Function.comp_def]
  | @v6 index view admission transaction plans transactions record rest =>
      constructor
      · cases anchor : view.sapling.anchor <;>
          simpa [sourceSpends, MixedBlockProjection.PlannedTransaction.view,
            SaplingAuthorization.Occurrence.projectedSpends, V6Projection.sourceSaplingSpends, anchor]
            using record.saplingSpends
      · simpa [sourceCommitments, outputs, MixedBlockProjection.PlannedTransaction.view,
          V6Projection.sourceSaplingCommitments, List.map_map, Function.comp_def] using record.saplingCommitments

private theorem role_streams {sha hash ordinal plans transactions}
    (roles : MixedBlockProjection.TransactionSource sha hash ordinal plans transactions) :
    (plans.map MixedBlockProjection.PlannedTransaction.view).flatMap sourceSpends =
        transactions.flatMap Transaction.saplingSpends ∧
    (plans.map MixedBlockProjection.PlannedTransaction.view).flatMap sourceCommitments =
        transactions.flatMap Transaction.saplingCommitments := by
  induction roles with
  | nil => exact ⟨rfl, rfl⟩
  | preV5 identity fields rest ih =>
      have one := role_fields (MixedBlockProjection.TransactionSource.preV5 (blake := hash) (index := 0) identity fields
        MixedBlockProjection.TransactionSource.nil)
      simp only [List.map_cons, List.flatMap_cons, one.1, one.2, ih.1, ih.2, and_self]
  | v5 digest authorization fields rest ih =>
      have one := role_fields (MixedBlockProjection.TransactionSource.v5 (sha := sha) digest authorization fields
        MixedBlockProjection.TransactionSource.nil)
      simp only [List.map_cons, List.flatMap_cons, one.1, one.2, ih.1, ih.2, and_self]
  | @v6 index view admission transaction plans transactions record rest ih =>
      have one := role_fields (MixedBlockProjection.TransactionSource.v6 (sha := sha) (index := 0) (admission := admission) record
        MixedBlockProjection.TransactionSource.nil)
      simp only [List.map_cons, List.flatMap_cons, one.1, one.2, ih.1, ih.2, and_self]

/-- Complete original transaction-order streams. Equality preserves
multiplicity, empty transactions and the independence of the two streams. -/
theorem sourceStreams {sha hash cursor projection}
    (source : MixedBlockProjection.Source sha hash cursor projection) :
    projection.view.transactions.flatMap sourceSpends =
        projection.block.transactions.flatMap Transaction.saplingSpends ∧
    projection.view.transactions.flatMap sourceCommitments =
        projection.block.transactions.flatMap Transaction.saplingCommitments := by
  obtain ⟨plan, transactions, _, framed, roles, assembled⟩ := source
  subst projection
  change plan.view.transactions.flatMap sourceSpends = transactions.flatMap Transaction.saplingSpends ∧
    plan.view.transactions.flatMap sourceCommitments = transactions.flatMap Transaction.saplingCommitments
  rw [← framed]
  exact role_streams roles

/-- Complete same-ordinal readback, in both directions and including absence. -/
theorem transactionReadback {sha hash cursor projection} {ordinal : Nat} {tx : Transaction}
    {view : Zcash.Transaction.Supported.View}
    (source : MixedBlockProjection.Source sha hash cursor projection)
    (atTx : projection.block.transactions[ordinal]? = some tx)
    (atView : projection.view.transactions[ordinal]? = some view) :
    tx.saplingSpends = sourceSpends view ∧ tx.saplingCommitments = sourceCommitments view := by
  obtain ⟨planned, projected, same, found, role⟩ := source.transaction_at_role atView
  have eq : projected = tx := Option.some.inj (found.symm.trans atTx)
  subst projected
  simpa only [same] using role_fields role

private theorem hash_span {first last : Cursor} {value : Hash32} {span : Span}
    (wire : Hash32WireSpec first value last)
    (start : span.start = first.position) (stop : span.stop = last.position) :
    span.ValidFor first.bytes ∧ span.extract first.bytes = value.toWireBytes := by
  have extraction := wire.source_extract_eq_toWireBytes
  obtain ⟨_, le, _⟩ := wire
  have valid := le.1.nextValid
  constructor
  · simp only [Span.ValidFor, start, stop]
    have fits := valid.2
    rw [le.1.bytes_eq] at fits
    have advancing := le.1.position_eq
    have bounded := valid.1
    omega
  · simpa only [Span.extract, start, stop] using extraction

private theorem v4_spend_bytes {first last : Cursor} {row : WireV4.Spend.View}
    (wire : WireV4.Spend.ViewWireSpec first row last) :
    (spendAnchorSpanV4 row.span).ValidFor first.bytes ∧
    (spendAnchorSpanV4 row.span).extract first.bytes = row.anchor.toWireBytes ∧
    (spendNullifierSpanV4 row.span).ValidFor first.bytes ∧
    (spendNullifierSpanV4 row.span).extract first.bytes = row.nullifier.toWireBytes := by
  obtain ⟨start, _, afterCv, afterAnchor, afterNullifier, afterRk, afterProof,
    cv, anchor, nullifier, _, _, _⟩ := wire
  have ⟨_, cvLE, _⟩ := cv
  have ⟨_, anchorLE, _⟩ := anchor
  have ⟨_, nullifierLE, _⟩ := nullifier
  have a := hash_span anchor (span := spendAnchorSpanV4 row.span) (by
    simp [spendAnchorSpanV4, start, cvLE.1.position_eq]) (by
    simp [spendAnchorSpanV4, start, cvLE.1.position_eq, anchorLE.1.position_eq, Nat.add_assoc])
  have n := hash_span nullifier (span := spendNullifierSpanV4 row.span) (by
    simp [spendNullifierSpanV4, start, cvLE.1.position_eq, anchorLE.1.position_eq, Nat.add_assoc]) (by
    simp [spendNullifierSpanV4, start, cvLE.1.position_eq, anchorLE.1.position_eq,
      nullifierLE.1.position_eq, Nat.add_assoc])
  simp only [cvLE.1.bytes_eq, anchorLE.1.bytes_eq] at a n
  exact ⟨a.1, a.2, n.1, n.2⟩

private theorem modern_spend_bytes {first last : Cursor} {row : WireV5.Spend.View}
    (wire : WireV5.Spend.ViewWireSpec first row last) :
    (spendNullifierSpanModern row.span).ValidFor first.bytes ∧
    (spendNullifierSpanModern row.span).extract first.bytes = row.nullifier.toWireBytes := by
  obtain ⟨start, _, afterCv, afterNullifier, cv, nullifier, _⟩ := wire
  have ⟨_, cvLE, _⟩ := cv
  have ⟨_, nullifierLE, _⟩ := nullifier
  have n := hash_span nullifier (span := spendNullifierSpanModern row.span) (by
    simp [spendNullifierSpanModern, start, cvLE.1.position_eq]) (by
    simp [spendNullifierSpanModern, start, cvLE.1.position_eq,
      nullifierLE.1.position_eq, Nat.add_assoc])
  simpa only [cvLE.1.bytes_eq] using n

private theorem physicalSpendReadback {sha hash raw projection ordinal index tx spend}
    (source : MixedBlockProjection.Source sha hash ⟨raw, 0, raw.size⟩ projection)
    (atTx : projection.block.transactions[ordinal]? = some tx)
    (selected : tx.saplingSpends[index]? = some spend) :
    PhysicalSpendSite raw projection.view ordinal index spend := by
  have bound : ordinal < projection.view.transactions.length := by
    rw [source.occurrence_lengths]
    exact (List.getElem?_eq_some_iff.mp atTx).1
  let view := projection.view.transactions[ordinal]
  have atView : projection.view.transactions[ordinal]? = some view := List.getElem?_eq_getElem bound
  have eq := (transactionReadback source atTx atView).1
  rw [eq] at selected
  obtain ⟨plan, transactions, wire, framed, roles, assembled⟩ := source
  have viewEq : projection.view = plan.view := by
    simpa [MixedBlockProjection.Plan.assemble, BlockProjection.fields] using
      congrArg MixedBlockProjection.Projection.view assembled
  have blockWire := viewEq ▸ wire
  obtain ⟨_, bytes, _, _⟩ := blockWire.transaction_at atView
  cases h : view with
  | legacy body => simp [h, sourceSpends] at selected
  | v3 body => simp [h, sourceSpends] at selected
  | v4 body =>
      simp only [h] at selected atView bytes
      simp only [sourceSpends, List.getElem?_map] at selected
      cases rowAt : body.spends[index]? with
      | none => simp [rowAt] at selected
      | some row =>
          have same : (⟨row.anchor, row.nullifier⟩ : Spend) = spend := by simpa [rowAt] using selected
          exact Or.inl ⟨body, row, atView, rowAt, same.symm, bytes⟩
  | v5 body =>
      simp only [h] at selected atView bytes
      simp only [sourceSpends, SaplingAuthorization.Occurrence.projectedSpends] at selected
      cases anchorAt : body.sapling.anchor with
      | none => simp [anchorAt] at selected
      | some pair =>
          cases pair with
          | mk anchor span =>
              simp only [anchorAt, List.getElem?_map] at selected
              cases rowAt : body.sapling.spends[index]? with
              | none => simp [rowAt] at selected
              | some row =>
                  have same : (⟨anchor, row.nullifier⟩ : Spend) = spend := by simpa [rowAt] using selected
                  cases same
                  exact Or.inr (Or.inl ⟨body, row, span, atView, rowAt, anchorAt, rfl, bytes⟩)
  | v6 body =>
      simp only [h] at selected atView bytes
      simp only [sourceSpends, SaplingAuthorization.Occurrence.projectedSpends] at selected
      cases anchorAt : body.sapling.anchor with
      | none => simp [anchorAt] at selected
      | some pair =>
          cases pair with
          | mk anchor span =>
              simp only [anchorAt, List.getElem?_map] at selected
              cases rowAt : body.sapling.spends[index]? with
              | none => simp [rowAt] at selected
              | some row =>
                  have same : (⟨anchor, row.nullifier⟩ : Spend) = spend := by simpa [rowAt] using selected
                  cases same
                  exact Or.inr (Or.inr ⟨body, row, span, atView, rowAt, anchorAt, rfl, bytes⟩)

private theorem modern_bundle_bytes {first last : Cursor} {bundle : WireV5.View}
    {index : Nat} {row : WireV5.Spend.View} {anchor : Hash32} {span : Span}
    (wire : WireV5.ViewWireSpec first bundle last)
    (atRow : bundle.spends[index]? = some row)
    (atAnchor : bundle.anchor = some (anchor, span)) :
    span.ValidFor first.bytes ∧ span.extract first.bytes = anchor.toWireBytes ∧
    (spendNullifierSpanModern row.span).ValidFor first.bytes ∧
    (spendNullifierSpanModern row.span).extract first.bytes = row.nullifier.toWireBytes := by
  obtain ⟨_, _, s, t, _, _, _, _, _, _, rowWire, _, _, rowBytes, _, _, _, _, _⟩ :=
    wire.spend_proof_signature_association atRow
  obtain ⟨value, anchorSpan, a, b, found, _, anchorWire, anchorBytes, _, _, _, start, stop⟩ :=
    wire.spend_shared_anchor atRow
  have eq : (value, anchorSpan) = (anchor, span) := Option.some.inj (found.symm.trans atAnchor)
  cases eq
  have anchorResult := hash_span anchorWire start stop
  have rowResult := modern_spend_bytes rowWire
  rw [anchorBytes] at anchorResult
  rw [rowBytes] at rowResult
  exact ⟨anchorResult.1, anchorResult.2, rowResult.1, rowResult.2⟩

private theorem physicalSpend_bytes {raw : ByteArray} {view : Zcash.Block.Supported.View}
    {ordinal index : Nat} {spend : Spend}
    (wire : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ view ⟨raw, raw.size, raw.size⟩)
    (site : PhysicalSpendSite raw view ordinal index spend) :
    SpendBytes raw view ordinal index spend := by
  rcases site with ⟨body, row, atTx, atRow, same, _⟩ |
    ⟨body, row, span, atTx, atRow, anchor, nullifier, _⟩ |
    ⟨body, row, span, atTx, atRow, anchor, nullifier, _⟩
  · obtain ⟨source, bytes, _, _⟩ := wire.transaction_at atTx
    obtain ⟨_, _, _, _, envelope, _, bodyWire⟩ := source
    obtain ⟨_, _, _, _, _, _, _, _, _, inputs, outs, lock, _, expiry, _, balance,
      spends, _, _, _, _⟩ := bodyWire
    obtain ⟨first, _, spendWire, eq, _, _, _⟩ :=
      spends.at_index WireV4.Spend.elementMinimum atRow
    have a := balance.1.bytes_eq
    obtain ⟨_, expiryLE, _⟩ := expiry
    obtain ⟨_, lockLE, _⟩ := lock
    have backing : first.bytes = raw :=
      eq.trans (a.trans (expiryLE.1.bytes_eq.trans (lockLE.1.bytes_eq.trans
        ((outs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum).2.1.trans
          ((inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).2.1.trans
            (envelope.advances.2.1.trans bytes))))))
    have result := v4_spend_bytes spendWire
    rw [backing] at result
    exact Or.inl ⟨body, row, atTx, atRow, same, by simpa [same] using result⟩
  · obtain ⟨source, bytes, _, _⟩ := wire.transaction_at atTx
    obtain ⟨origin, start, stop, after, envelope, _, bodyWire⟩ := source
    have front : Zcash.Transaction.V5.FrontWireSpec body.cursor body body.next :=
      ⟨origin, start, stop, after, envelope, bodyWire⟩
    obtain ⟨first, last, sapling, backing, _⟩ := front.sapling_source
    have result := modern_bundle_bytes sapling atRow anchor
    change body.cursor.bytes = raw at bytes
    rw [backing, bytes] at result
    exact Or.inr (Or.inl ⟨body, row, span, atTx, atRow, anchor, nullifier,
      by simpa [nullifier] using result⟩)
  · obtain ⟨source, bytes, _, _⟩ := wire.transaction_at atTx
    obtain ⟨middle, front⟩ := source.front_source
    obtain ⟨first, last, sapling, backing, _⟩ := front.sapling_source
    have result := modern_bundle_bytes sapling atRow anchor
    rw [backing, bytes] at result
    exact Or.inr (Or.inr ⟨body, row, span, atTx, atRow, anchor, nullifier,
      by simpa [nullifier] using result⟩)

theorem spendReadback {sha hash raw projection ordinal index tx spend}
    (source : MixedBlockProjection.Source sha hash ⟨raw, 0, raw.size⟩ projection)
    (atTx : projection.block.transactions[ordinal]? = some tx)
    (selected : tx.saplingSpends[index]? = some spend) :
    SpendSite raw projection.view ordinal index spend := by
  have site := physicalSpendReadback source atTx selected
  obtain ⟨plan, transactions, wire, _, _, assembled⟩ := source
  have viewEq : projection.view = plan.view := by
    simpa [MixedBlockProjection.Plan.assemble, BlockProjection.fields] using
      congrArg MixedBlockProjection.Projection.view assembled
  exact ⟨site, physicalSpend_bytes (viewEq ▸ wire) site⟩

/-- The consumer's modern component is exactly the same transaction and
both DTO arrays are the complete physical arrays in their original order. -/
theorem modernReadback {sha hash cursor projection} {ordinal : Nat}
    {tx : Transaction} {transaction : ActionAuthorization.TxView}
    (source : MixedBlockProjection.Source sha hash cursor projection)
    (atTx : projection.block.transactions[ordinal]? = some tx)
    (indexed : projection.view.transactions[ordinal]? = some transaction.supported) :
    tx.saplingSpends = SaplingAuthorization.Occurrence.projectedSpends
        (SaplingAuthorization.componentOf transaction) ∧
    tx.saplingCommitments = (SaplingAuthorization.componentOf transaction).outputs.map (·.cmu) := by
  have fields := transactionReadback source atTx indexed
  cases transaction <;>
    simpa [sourceSpends, sourceCommitments, outputs, ActionAuthorization.TxView.supported,
      SaplingAuthorization.componentOf, List.map_map, Function.comp_def] using fields

/-- The selected DTO Spend selects exactly the modern component row at the
same local ordinal and the shared physical anchor. -/
theorem modernSpendAt {sha hash cursor projection} {ordinal index : Nat}
    {tx : Transaction} {transaction : ActionAuthorization.TxView} {spend : Spend}
    (source : MixedBlockProjection.Source sha hash cursor projection)
    (atTx : projection.block.transactions[ordinal]? = some tx)
    (indexed : projection.view.transactions[ordinal]? = some transaction.supported)
    (selected : tx.saplingSpends[index]? = some spend) :
    ∃ row span, (SaplingAuthorization.componentOf transaction).spends[index]? = some row ∧
      (SaplingAuthorization.componentOf transaction).anchor = some (spend.anchor, span) ∧
      row.nullifier = spend.nullifier := by
  rw [(modernReadback source atTx indexed).1] at selected
  unfold SaplingAuthorization.Occurrence.projectedSpends at selected
  cases anchor : (SaplingAuthorization.componentOf transaction).anchor with
  | none => simp [anchor] at selected
  | some pair =>
      cases pair with
      | mk value span =>
          simp only [anchor, List.getElem?_map] at selected
          cases rowAt : (SaplingAuthorization.componentOf transaction).spends[index]? with
          | none => simp [rowAt] at selected
          | some row =>
              have same : (⟨value, row.nullifier⟩ : Spend) = spend := by
                simpa [rowAt] using selected
              cases same
              exact ⟨row, span, rfl, rfl, rfl⟩

theorem modernOutputAt {sha hash cursor projection} {ordinal index : Nat}
    {tx : Transaction} {transaction : ActionAuthorization.TxView} {cmu : Hash32}
    (source : MixedBlockProjection.Source sha hash cursor projection)
    (atTx : projection.block.transactions[ordinal]? = some tx)
    (indexed : projection.view.transactions[ordinal]? = some transaction.supported)
    (selected : tx.saplingCommitments[index]? = some cmu) :
    ∃ row, (SaplingAuthorization.componentOf transaction).outputs[index]? = some row ∧
      row.cmu = cmu := by
  rw [(modernReadback source atTx indexed).2, List.getElem?_map] at selected
  cases rowAt : (SaplingAuthorization.componentOf transaction).outputs[index]? with
  | none => simp [rowAt] at selected
  | some row => exact ⟨row, rfl, by simpa [rowAt] using selected⟩

/-- An empty modern Spend list never produces a shared anchor in a
well-formed physical component. -/
theorem modernEmptySpends {transaction : ActionAuthorization.TxView}
    {first last : Cursor}
    (wire : Zcash.Pools.Sapling.WireV5.ViewWireSpec first
      (SaplingAuthorization.componentOf transaction) last)
    (empty : (SaplingAuthorization.componentOf transaction).spends = []) :
    (SaplingAuthorization.componentOf transaction).anchor = none := by
  obtain ⟨_, _, afterSpends, afterOutputs, _, _, tail⟩ := wire
  cases outputs : (SaplingAuthorization.componentOf transaction).outputs with
  | nil =>
      simp only [empty, outputs] at tail
      exact tail.2.1
  | cons head rest =>
      simp only [empty, outputs] at tail
      obtain ⟨_, _, _, _, _, _, _, anchor⟩ := tail
      simp only [empty, ite_true] at anchor
      exact anchor.1

/-- The converse uses the original row, not membership in a flattened set. -/
theorem spendSite_to_dto {sha hash raw projection ordinal index tx spend}
    (source : MixedBlockProjection.Source sha hash ⟨raw, 0, raw.size⟩ projection)
    (atTx : projection.block.transactions[ordinal]? = some tx)
    (site : SpendSite raw projection.view ordinal index spend) :
    tx.saplingSpends[index]? = some spend := by
  rcases site.1 with ⟨body, row, indexed, rowAt, same, _⟩ |
    ⟨body, row, span, indexed, rowAt, anchor, nullifier, _⟩ |
    ⟨body, row, span, indexed, rowAt, anchor, nullifier, _⟩
  · rw [(transactionReadback source atTx indexed).1]
    simp [sourceSpends, rowAt, same]
  · rw [(transactionReadback source atTx indexed).1]
    simp [sourceSpends, SaplingAuthorization.Occurrence.projectedSpends, anchor, rowAt, nullifier]
  · rw [(transactionReadback source atTx indexed).1]
    simp [sourceSpends, SaplingAuthorization.Occurrence.projectedSpends, anchor, rowAt, nullifier]

theorem outputReadback {sha hash raw projection ordinal index tx cmu}
    (source : MixedBlockProjection.Source sha hash ⟨raw, 0, raw.size⟩ projection)
    (atTx : projection.block.transactions[ordinal]? = some tx)
    (selected : tx.saplingCommitments[index]? = some cmu) :
    OutputSite raw projection.view ordinal index cmu := by
  have bound : ordinal < projection.view.transactions.length := by
    rw [source.occurrence_lengths]
    exact (List.getElem?_eq_some_iff.mp atTx).1
  let view := projection.view.transactions[ordinal]
  have atView : projection.view.transactions[ordinal]? = some view := List.getElem?_eq_getElem bound
  have eq := (transactionReadback source atTx atView).2
  rw [eq, sourceCommitments, List.getElem?_map] at selected
  cases found : (outputs view)[index]? with
  | none => simp [found] at selected
  | some output =>
      cases output with
      | mk format pair =>
        cases pair with
        | mk span value =>
          have same : value = cmu := by simpa [found] using selected
          subst value
          have site : OriginalSite projection.view ordinal index format span cmu := ⟨view, atView, found⟩
          obtain ⟨plan, transactions, wire, framed, roles, assembled⟩ := source
          have viewEq : projection.view = plan.view := by
            simpa [MixedBlockProjection.Plan.assemble, BlockProjection.fields] using
              congrArg MixedBlockProjection.Projection.view assembled
          have proof := site.readback (viewEq ▸ wire)
          exact ⟨format, span, site, proof⟩

theorem outputSite_to_dto {sha hash raw projection ordinal index tx cmu}
    (source : MixedBlockProjection.Source sha hash ⟨raw, 0, raw.size⟩ projection)
    (atTx : projection.block.transactions[ordinal]? = some tx)
    (site : OutputSite raw projection.view ordinal index cmu) :
    tx.saplingCommitments[index]? = some cmu := by
  obtain ⟨format, span, ⟨view, atView, atOutput⟩, _⟩ := site
  rw [(transactionReadback source atTx atView).2, sourceCommitments, List.getElem?_map, atOutput]
  rfl

theorem historicalSpendReadback {sha hash blocks state spend} {blockIndex ordinal index : Nat}
    {occurrence : CheckedHistory.AcceptedOccurrence} {tx : Transaction}
    (history : ShieldedHistory.SourceHistory sha hash blocks state)
    (found : blocks[blockIndex]? = some occurrence)
    (atTx : occurrence.block.transactions[ordinal]? = some tx)
    (selected : tx.saplingSpends[index]? = some spend) :
    ∃ projection, projection.block = occurrence.block ∧
      MixedBlockProjection.Source sha hash ⟨occurrence.raw, 0, occurrence.raw.size⟩ projection ∧
      SpendSite occurrence.raw projection.view ordinal index spend := by
  obtain ⟨projection, same, source⟩ := history.originalAt found
  exact ⟨projection, same, source, spendReadback source (same.symm ▸ atTx) selected⟩

/-- Readback at an actual accepted-history occurrence, without replacing the
recorded raw buffer or the indexed transaction. -/
theorem historicalOutputReadback {sha hash blocks state cmu} {blockIndex ordinal index : Nat}
    {occurrence : CheckedHistory.AcceptedOccurrence} {tx : Transaction}
    (history : ShieldedHistory.SourceHistory sha hash blocks state)
    (found : blocks[blockIndex]? = some occurrence)
    (atTx : occurrence.block.transactions[ordinal]? = some tx)
    (selected : tx.saplingCommitments[index]? = some cmu) :
    ∃ projection, projection.block = occurrence.block ∧
      MixedBlockProjection.Source sha hash ⟨occurrence.raw, 0, occurrence.raw.size⟩ projection ∧
      OutputSite occurrence.raw projection.view ordinal index cmu := by
  obtain ⟨projection, same, source⟩ := history.originalAt found
  exact ⟨projection, same, source, outputReadback source (same.symm ▸ atTx) selected⟩

end Zcash.Chain.Historical.SaplingHistory
