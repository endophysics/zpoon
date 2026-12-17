module

public import Zcash.Validation.Historical.SaplingTreeOccurrences
public import Zcash.Validation.Historical.PoolStateEffectsSpec
public import Zcash.Block.Supported.Proofs
public import Zcash.Transaction.V5.LayoutProofs
public import Zcash.Transaction.V6.LayoutProofs
public import Zcash.Transaction.V4.Proofs
public import Zcash.Pools.Sapling.WireV5.ReaderProofs

@[expose] public section

namespace Zcash.Validation.Historical.SaplingTreeOccurrences

open Zcash.Encoding.Fields Zcash.Encoding.Words
open Zcash.Types (Hash32)

private theorem fromOutputs_order {α : Type} (tx format index position : Nat)
    (span : α → Span) (value : α → Hash32) (values : List α) (rest : List Occurrence) :
    fromOutputs tx format span value index position values rest =
      place position ((((values.map fun output => (format, cmuSpan (span output), value output)).zipIdx index).map
        fun (output, i) p => entry tx i p output)) ++ rest := by
  induction values generalizing index position with
  | nil => rfl
  | cons output values ih =>
      simp [fromOutputs, entry, place, ih (index + 1) (position + 1)]

private theorem fromViews_order (tx position : Nat) (views : List Zcash.Transaction.Supported.View) :
    fromViews tx position views = place position (sourceSites tx views) := by
  induction views generalizing tx position with
  | nil => rfl
  | cons view views ih =>
      cases view <;>
        simp only [fromViews, outputs, fromOutputs_order, ih, sourceSites, List.zipIdx_cons,
          List.flatMap_cons, place, List.zipIdx_append, List.map_append, outputSites,
          List.length_map, List.length_zipIdx, List.zipIdx_nil, List.map_nil, List.nil_append]

theorem fromOriginal_ordered (parentCount : Nat) (projection : MixedBlockProjection.Projection) :
    fromOriginal parentCount projection = orderedSource parentCount projection.view :=
  fromViews_order 0 parentCount _

private theorem mem_sourceSites {view : Zcash.Block.Supported.View} {make : Nat → Occurrence} :
    make ∈ sourceSites 0 view.transactions ↔
      ∃ tx index format span value, OriginalSite view tx index format span value ∧
        make = fun position => entry tx index position (format, span, value) := by
  simp only [sourceSites, List.mem_flatMap, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨transaction, tx⟩, txAt, member⟩
    simp only [outputSites, List.mem_map, List.mem_zipIdx_iff_getElem?] at member
    obtain ⟨⟨⟨format, span, value⟩, index⟩, atOutput, rfl⟩ := member
    exact ⟨tx, index, format, span, value, ⟨transaction, txAt, atOutput⟩, rfl⟩
  · rintro ⟨tx, index, format, span, value, ⟨transaction, txAt, atOutput⟩, rfl⟩
    exact ⟨(transaction, tx), txAt, by
      simp only [outputSites, List.mem_map, List.mem_zipIdx_iff_getElem?]
      exact ⟨((format, span, value), index), atOutput, rfl⟩⟩

/-- Every indexed result names its original transaction/output and position. -/
theorem fromOriginal_at {parentCount localIndex : Nat}
    {projection : MixedBlockProjection.Projection} {occurrence : Occurrence}
    (found : (fromOriginal parentCount projection)[localIndex]? = some occurrence) :
    OriginalSite projection.view occurrence.transactionIndex occurrence.outputIndex occurrence.format
        occurrence.cmuSpan occurrence.value ∧ occurrence.position = parentCount + localIndex := by
  rw [fromOriginal_ordered, orderedSource, place, List.getElem?_map, List.getElem?_zipIdx] at found
  cases site : (sourceSites 0 projection.view.transactions)[localIndex]? with
  | none => simp [site] at found
  | some make =>
      obtain ⟨tx, index, format, span, value, original, rfl⟩ :=
        mem_sourceSites.mp (List.mem_of_getElem? site)
      simp only [site, Option.map_some, Option.some.injEq] at found
      subst occurrence
      exact ⟨original, rfl⟩

/-- Each selected site is an output from exactly the appropriate physical
format; legacy and V3 transactions cannot supply a Sapling occurrence. -/
theorem OriginalSite.physical {view : Zcash.Block.Supported.View}
    {tx index format : Nat} {span : Span} {value : Hash32}
    (site : OriginalSite view tx index format span value) :
    (∃ body output, view.transactions[tx]? = some (.v4 body) ∧
      body.saplingOutputs[index]? = some output ∧ format = 4 ∧
      span = cmuSpan output.span ∧ value = output.cmu) ∨
    (∃ body output, view.transactions[tx]? = some (.v5 body) ∧
      body.sapling.outputs[index]? = some output ∧ format = 5 ∧
      span = cmuSpan output.span ∧ value = output.cmu) ∨
    (∃ body output, view.transactions[tx]? = some (.v6 body) ∧
      body.sapling.outputs[index]? = some output ∧ format = 6 ∧
      span = cmuSpan output.span ∧ value = output.cmu) := by
  obtain ⟨transaction, atTx, atOutput⟩ := site
  cases transaction with
  | legacy body => simp [outputs] at atOutput
  | v3 body => simp [outputs] at atOutput
  | v4 body =>
      simp only [outputs, List.getElem?_map] at atOutput
      cases indexed : body.saplingOutputs[index]? with
      | none => simp [indexed] at atOutput
      | some output =>
          simp only [indexed, Option.map_some, Option.some.injEq, Prod.mk.injEq] at atOutput
          exact Or.inl ⟨body, output, atTx, indexed, atOutput.1.symm, atOutput.2.1.symm, atOutput.2.2.symm⟩
  | v5 body =>
      simp only [outputs, List.getElem?_map] at atOutput
      cases indexed : body.sapling.outputs[index]? with
      | none => simp [indexed] at atOutput
      | some output =>
          simp only [indexed, Option.map_some, Option.some.injEq, Prod.mk.injEq] at atOutput
          exact Or.inr (Or.inl ⟨body, output, atTx, indexed, atOutput.1.symm, atOutput.2.1.symm, atOutput.2.2.symm⟩)
  | v6 body =>
      simp only [outputs, List.getElem?_map] at atOutput
      cases indexed : body.sapling.outputs[index]? with
      | none => simp [indexed] at atOutput
      | some output =>
          simp only [indexed, Option.map_some, Option.some.injEq, Prod.mk.injEq] at atOutput
          exact Or.inr (Or.inr ⟨body, output, atTx, indexed, atOutput.1.symm, atOutput.2.1.symm, atOutput.2.2.symm⟩)

theorem fromOriginal_distinct_positions {parentCount i j : Nat}
    {projection : MixedBlockProjection.Projection} {left right : Occurrence}
    (hi : (fromOriginal parentCount projection)[i]? = some left)
    (hj : (fromOriginal parentCount projection)[j]? = some right)
    (different : i ≠ j) : left.position ≠ right.position := by
  have li := (fromOriginal_at hi).2
  have rj := (fromOriginal_at hj).2
  omega

theorem fromOriginal_complete (parentCount : Nat) {projection : MixedBlockProjection.Projection}
    {tx index format : Nat} {span : Span} {value : Hash32}
    (site : OriginalSite projection.view tx index format span value) :
    ∃ localIndex, (fromOriginal parentCount projection)[localIndex]? =
      some (entry tx index (parentCount + localIndex) (format, span, value)) := by
  let make := fun position => entry tx index position (format, span, value)
  have member : make ∈ sourceSites 0 projection.view.transactions :=
    mem_sourceSites.mpr ⟨tx, index, format, span, value, site, rfl⟩
  obtain ⟨localIndex, found⟩ := List.getElem?_of_mem member
  exact ⟨localIndex, by simp [fromOriginal_ordered, orderedSource, place, List.getElem?_zipIdx, found, make]⟩

private theorem place_outputs (tx index position : Nat) (values : List (Nat × Span × Hash32)) :
    (place position ((values.zipIdx index).map fun (output, i) p => entry tx i p output)).map
      Occurrence.value = values.map (fun output => output.2.2) := by
  induction values generalizing index position with
  | nil => rfl
  | cons output rest ih =>
      change output.2.2 ::
        (place (position + 1) ((rest.zipIdx (index + 1)).map
          fun (output, i) p => entry tx i p output)).map Occurrence.value =
          output.2.2 :: rest.map (fun output => output.2.2)
      rw [ih]

private theorem sourceSites_values (start position : Nat) (views : List Zcash.Transaction.Supported.View) :
    (place position (sourceSites start views)).map Occurrence.value =
      views.flatMap (fun view => (outputs view).map (fun output => output.2.2)) := by
  induction views generalizing start position with
  | nil => rfl
  | cons view views ih =>
      simp only [sourceSites, List.zipIdx_cons, List.flatMap_cons, place, List.zipIdx_append,
        List.map_append, List.flatMap_cons]
      change (place position (outputSites start (outputs view))).map Occurrence.value ++
        (place (position + (outputSites start (outputs view)).length)
          (sourceSites (start + 1) views)).map Occurrence.value = _
      rw [ih, show outputSites start (outputs view) =
        ((outputs view).zipIdx 0).map (fun (output, i) p => entry start i p output) from rfl,
        place_outputs]

private theorem legacy_commitments (sha : Zcash.Primitives.Sha256.Interpretation)
    (view : Zcash.Transaction.Supported.View)
    (domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view)
    (bounded : view.outputs.length ≤ UInt32.size) :
    (outputs view).map (fun output => output.2.2) =
      (SupportedProjection.fields (Zcash.Transaction.Identity.PreV5.identify sha)
        (SupportedBlockProjection.restrictedCursor view) view domain bounded).saplingCommitments := by
  cases view <;> first | contradiction | simp [outputs, SupportedProjection.fields,
    SupportedProjection.fieldsWithJoinSplits, LegacyProjection.fieldsWithComponents, List.map_map, Function.comp_def]

theorem transactionSource_commitments {sha : Zcash.Primitives.Sha256.Interpretation}
    {hash : Zcash.Primitives.Blake2b256.Interpretation} {index : Nat}
    {plans : List MixedBlockProjection.PlannedTransaction} {transactions : List Transaction}
    (source : MixedBlockProjection.TransactionSource sha hash index plans transactions) :
    (plans.map MixedBlockProjection.PlannedTransaction.view).flatMap
      (fun view => (outputs view).map (fun output => output.2.2)) =
      transactions.flatMap Transaction.saplingCommitments := by
  induction source with
  | nil => rfl
  | @preV5 index view domain bounded tx plans txs _ eq _ ih =>
      subst tx
      simp only [List.map_cons, MixedBlockProjection.PlannedTransaction.view, List.flatMap_cons, ih,
        legacy_commitments sha view domain bounded]
  | @v5 index view admission id auth tx plans txs _ _ eq _ ih =>
      subst tx
      simp only [List.map_cons, MixedBlockProjection.PlannedTransaction.view, List.flatMap_cons, ih]
      simp [outputs, V5ComputedProjection.assemble, V5Projection.Body.saplingCommitments,
        V5Projection.fields, List.map_map, Function.comp_def]
  | @v6 index view admission tx plans txs record _ ih =>
      simp only [List.map_cons, MixedBlockProjection.PlannedTransaction.view, List.flatMap_cons, ih]
      rw [record.saplingCommitments]
      simp [outputs, V6Projection.sourceSaplingCommitments, List.map_map, Function.comp_def]

theorem fromOriginal_commitments {sha : Zcash.Primitives.Sha256.Interpretation}
    {hash : Zcash.Primitives.Blake2b256.Interpretation} {cursor : Cursor}
    {projection : MixedBlockProjection.Projection} (parentCount : Nat)
    (source : MixedBlockProjection.Source sha hash cursor projection) :
    (fromOriginal parentCount projection).map Occurrence.value =
      projection.block.transactions.flatMap Transaction.saplingCommitments := by
  obtain ⟨plan, transactions, _, framed, roles, assembled⟩ := source
  subst projection
  rw [fromOriginal_ordered]
  change (place parentCount (sourceSites 0 plan.view.transactions)).map Occurrence.value =
    transactions.flatMap Transaction.saplingCommitments
  rw [sourceSites_values, ← framed]
  exact transactionSource_commitments roles

/-- The established pool event inventory is the same ordered source stream. -/
theorem fromOriginal_readback {sha : Zcash.Primitives.Sha256.Interpretation}
    {hash : Zcash.Primitives.Blake2b256.Interpretation} {cursor : Cursor}
    {projection : MixedBlockProjection.Projection} {prepared : Prepared}
    {events : List PoolStateEffects.SourcePoolOccurrenceEvents}
    (parentCount : Nat) (source : MixedBlockProjection.Source sha hash cursor projection)
    (binding : prepared.block = projection.block)
    (readback : PoolStateEffects.SourcePoolEventReadback prepared events) :
    (fromOriginal parentCount projection).map Occurrence.value =
      events.flatMap PoolStateEffects.SourcePoolOccurrenceEvents.saplingCommitments := by
  have inventory (start : Nat) (transactions : List Transaction) :
      (PoolStateEffects.sourcePoolOccurrences start transactions).flatMap
          PoolStateEffects.SourcePoolOccurrenceEvents.saplingCommitments =
        transactions.flatMap Transaction.saplingCommitments := by
    induction transactions generalizing start with
    | nil => rfl
    | cons tx rest ih => simp [PoolStateEffects.sourcePoolOccurrences, ih]
  rw [show events = _ from readback, inventory, binding]
  exact fromOriginal_commitments parentCount source

private theorem commitments_length (transactions : List Transaction) :
    (transactions.flatMap Transaction.saplingCommitments).length =
      (transactions.map fun tx => tx.saplingCommitments.length).sum := by
  induction transactions with
  | nil => rfl
  | cons tx rest ih => simp [ih]

theorem fromOriginal_count {sha : Zcash.Primitives.Sha256.Interpretation}
    {hash : Zcash.Primitives.Blake2b256.Interpretation} {cursor : Cursor}
    {projection : MixedBlockProjection.Projection} {prepared : Prepared}
    (parentCount : Nat) (source : MixedBlockProjection.Source sha hash cursor projection)
    (binding : prepared.block = projection.block)
    (preparedFold : SourcePreparedFold prepared.before prepared.block prepared) :
    (fromOriginal parentCount projection).length = prepared.saplingCommitments := by
  have size := congrArg List.length (fromOriginal_commitments parentCount source)
  rw [List.length_map, commitments_length, ← binding] at size
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sapling, _, _⟩ := preparedFold
  exact size.trans sapling.symm

private theorem cmu_wire {first afterCv afterCmu : Cursor} {span : Span} {cv value : Hash32}
    (start : span.start = first.position)
    (cvWire : Hash32WireSpec first cv afterCv)
    (cmuWire : Hash32WireSpec afterCv value afterCmu) :
    (cmuSpan span).ValidFor first.bytes ∧
      (cmuSpan span).extract first.bytes = value.toWireBytes := by
  obtain ⟨_, cvLE, _⟩ := cvWire
  have raw := cmuWire.source_extract_eq_toWireBytes
  obtain ⟨_, cmuLE, _⟩ := cmuWire
  have bytes := cvLE.1.bytes_eq
  have left := cvLE.1.position_eq
  have right := cmuLE.1.position_eq
  have valid := cmuLE.1.nextValid
  have fits := valid.2
  rw [cmuLE.1.bytes_eq, bytes] at fits
  constructor
  · simp only [Span.ValidFor, cmuSpan]
    have stopLe := valid.1
    omega
  · simpa only [cmuSpan, Span.extract, start, left, right, bytes, Nat.add_assoc] using raw

private theorem v4_output_wire {first last : Cursor} {output : Zcash.Pools.Sapling.WireV4.Output.View}
    (wire : Zcash.Pools.Sapling.WireV4.Output.ViewWireSpec first output last) :
    (cmuSpan output.span).ValidFor first.bytes ∧
      (cmuSpan output.span).extract first.bytes = output.cmu.toWireBytes := by
  obtain ⟨start, _, _, _, _, _, _, cv, cmu, _⟩ := wire
  exact cmu_wire start cv cmu

private theorem v5_output_wire {first last : Cursor} {output : Zcash.Pools.Sapling.WireV5.Output.View}
    (wire : Zcash.Pools.Sapling.WireV5.Output.ViewWireSpec first output last) :
    (cmuSpan output.span).ValidFor first.bytes ∧
      (cmuSpan output.span).extract first.bytes = output.cmu.toWireBytes := by
  obtain ⟨start, _, _, _, _, _, cv, cmu, _⟩ := wire
  exact cmu_wire start cv cmu

private theorem modern_output_wire {first last : Cursor} {bundle : Zcash.Pools.Sapling.WireV5.View}
    {index : Nat} {output : Zcash.Pools.Sapling.WireV5.Output.View}
    (wire : Zcash.Pools.Sapling.WireV5.ViewWireSpec first bundle last)
    (indexed : bundle.outputs[index]? = some output) :
    (cmuSpan output.span).ValidFor first.bytes ∧
      (cmuSpan output.span).extract first.bytes = output.cmu.toWireBytes := by
  obtain ⟨_, _, _, _, spends, outs, _⟩ := wire
  obtain ⟨outFirst, _, source, same, _, _, _⟩ :=
    outs.at_index Zcash.Pools.Sapling.WireV5.Output.elementMinimum indexed
  simpa only [same, (spends.advances Zcash.Pools.Sapling.WireV5.Spend.elementMinimum).2.1] using
    v5_output_wire source

theorem OriginalSite.readback {cursor next : Cursor} {block : Zcash.Block.Supported.View}
    {tx index format : Nat} {span : Span} {value : Hash32}
    (site : OriginalSite block tx index format span value)
    (wire : Zcash.Block.Supported.ViewWireSpec cursor block next) :
    span.ValidFor cursor.bytes ∧ span.extract cursor.bytes = value.toWireBytes := by
  obtain ⟨transaction, atTx, atOutput⟩ := site
  obtain ⟨source, bytes, _, _⟩ := wire.transaction_at atTx
  cases transaction with
  | legacy view => simp [outputs] at atOutput
  | v3 view => simp [outputs] at atOutput
  | v4 view =>
      simp only [outputs, List.getElem?_map] at atOutput
      cases indexed : view.saplingOutputs[index]? with
      | none => simp [indexed] at atOutput
      | some output =>
          simp only [indexed, Option.map_some, Option.some.injEq, Prod.mk.injEq] at atOutput
          obtain ⟨rfl, rfl, rfl⟩ := atOutput
          obtain ⟨_, _, _, _, envelope, _, body⟩ := source
          obtain ⟨_, _, _, _, _, _, _, _, _, inputs, outs, lock, _, expiry, _, balance,
            spends, saplingOutputs, _, _, _⟩ := body
          obtain ⟨first, _, outputWire, same, _, _, _⟩ :=
            saplingOutputs.at_index Zcash.Pools.Sapling.WireV4.Output.elementMinimum indexed
          have b := (spends.advances Zcash.Pools.Sapling.WireV4.Spend.elementMinimum).2.1
          have a := balance.1.bytes_eq
          obtain ⟨_, expiryLE, _⟩ := expiry
          obtain ⟨_, lockLE, _⟩ := lock
          have e := expiryLE.1.bytes_eq
          have l := lockLE.1.bytes_eq
          have o := (outs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum).2.1
          have i := (inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).2.1
          have env := envelope.advances.2.1
          have backing : first.bytes = cursor.bytes :=
            same.trans (b.trans (a.trans (e.trans (l.trans (o.trans (i.trans (env.trans bytes)))))))
          simpa only [backing] using v4_output_wire outputWire
  | v5 view =>
      simp only [outputs, List.getElem?_map] at atOutput
      cases indexed : view.sapling.outputs[index]? with
      | none => simp [indexed] at atOutput
      | some output =>
          simp only [indexed, Option.map_some, Option.some.injEq, Prod.mk.injEq] at atOutput
          obtain ⟨rfl, rfl, rfl⟩ := atOutput
          obtain ⟨origin, start, stop, after, envelope, _, body⟩ := source
          have front : Zcash.Transaction.V5.FrontWireSpec view.cursor view view.next :=
            ⟨origin, start, stop, after, envelope, body⟩
          obtain ⟨first, last, sapling, same, _⟩ := front.sapling_source
          change view.cursor.bytes = cursor.bytes at bytes
          simpa only [same, bytes] using modern_output_wire sapling indexed
  | v6 view =>
      simp only [outputs, List.getElem?_map] at atOutput
      cases indexed : view.sapling.outputs[index]? with
      | none => simp [indexed] at atOutput
      | some output =>
          simp only [indexed, Option.map_some, Option.some.injEq, Prod.mk.injEq] at atOutput
          obtain ⟨rfl, rfl, rfl⟩ := atOutput
          obtain ⟨middle, front⟩ := source.front_source
          obtain ⟨first, last, sapling, same, _⟩ := front.sapling_source
          have backing : first.bytes = cursor.bytes := same.trans bytes
          simpa only [backing] using modern_output_wire sapling indexed

theorem fromOriginal_wire {sha : Zcash.Primitives.Sha256.Interpretation}
    {hash : Zcash.Primitives.Blake2b256.Interpretation} {cursor : Cursor}
    {projection : MixedBlockProjection.Projection}
    {parentCount localIndex : Nat} {occurrence : Occurrence}
    (source : MixedBlockProjection.Source sha hash cursor projection)
    (found : (fromOriginal parentCount projection)[localIndex]? = some occurrence) :
    occurrence.cmuSpan.ValidFor cursor.bytes ∧
      occurrence.cmuSpan.extract cursor.bytes = occurrence.value.toWireBytes := by
  obtain ⟨site, _⟩ := fromOriginal_at found
  obtain ⟨plan, transactions, wire, _, _, assembled⟩ := source
  subst projection
  exact site.readback wire

end Zcash.Validation.Historical.SaplingTreeOccurrences
