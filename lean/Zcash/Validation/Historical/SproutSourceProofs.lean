module

public import Zcash.Validation.Historical.SproutSource
public import Zcash.Validation.Historical.MixedBlockValidationSpec
public import Zcash.Validation.Historical.StateInvariantSpec
public import Zcash.Block.Supported.Proofs
public import Zcash.Pools.Sprout.Wire.SourceBytesProofs
public import Zcash.Pools.Sprout.Groth16Wire.Proofs

@[expose] public section

namespace Zcash.Validation.Historical.SproutSource

open Zcash.Encoding.Fields Zcash.Encoding.Words
open Zcash.Pools.Sprout Zcash.Transaction
open Zcash.Types (Hash32)

/-- The selected original transaction owns a vector in exactly one proof
layout, or no vector on V1, V5 and V6. -/
def descriptions : Supported.View → List Description
  | .legacy (.effectiveV2 body) => body.joinSplits.map .phgr
  | .v3 body => body.joinSplits.map .phgr
  | .v4 body => body.joinSplits.map .groth16
  | .legacy (.v1 _) | .v5 _ | .v6 _ => []

def SourceSite (view : Zcash.Block.Supported.View) (row : Occurrence) : Prop :=
  ∃ transaction, view.transactions[row.txIndex]? = some transaction ∧
    (descriptions transaction)[row.joinSplitIndex]? = some row.description

/-- The reference order enumerates all transaction ordinals before enumerating
inside each selected JoinSplit vector. -/
def orderedSource (view : Zcash.Block.Supported.View) : List Occurrence :=
  view.transactions.zipIdx.flatMap fun (transaction, txIndex) =>
    (descriptions transaction).zipIdx.map fun (description, jsIndex) => ⟨txIndex, jsIndex, description⟩

private theorem fromDescriptions_order {α : Type} (tx index : Nat) (describe : α → Description)
    (values : List α) (tail : List Occurrence) :
    fromDescriptions tx describe index values tail =
      ((values.map describe).zipIdx index).map (fun (item, i) => ⟨tx, i, item⟩) ++ tail := by
  induction values generalizing index with
  | nil => rfl
  | cons value more ih => simp [fromDescriptions, ih, List.zipIdx_cons]

private theorem fromViews_order (start : Nat) (views : List Supported.View) :
    fromViews start views = (views.zipIdx start).flatMap (fun (transaction, txIndex) =>
      (descriptions transaction).zipIdx.map fun (description, jsIndex) => ⟨txIndex, jsIndex, description⟩) := by
  induction views generalizing start with
  | nil => rfl
  | cons view views ih =>
      cases view with
      | legacy body => cases body <;> simp [fromViews, descriptions, List.zipIdx_cons, fromDescriptions_order, ih]
      | v3 | v4 | v5 | v6 => simp [fromViews, descriptions, List.zipIdx_cons, fromDescriptions_order, ih]

theorem fromOriginal_ordered (projection : MixedBlockProjection.Projection) :
    fromOriginal projection = orderedSource projection.view :=
  fromViews_order 0 _

theorem mem_orderedSource_iff {view : Zcash.Block.Supported.View} {row : Occurrence} :
    row ∈ orderedSource view ↔ SourceSite view row := by
  simp only [orderedSource, List.mem_flatMap, List.mem_zipIdx_iff_getElem?, List.mem_map, SourceSite]
  constructor
  · rintro ⟨⟨transaction, _⟩, txAt, ⟨⟨item, _⟩, jsAt, rfl⟩⟩
    exact ⟨transaction, txAt, jsAt⟩
  · rintro ⟨transaction, txAt, jsAt⟩
    exact ⟨(transaction, row.txIndex), txAt, (row.description, row.joinSplitIndex), jsAt, by cases row; rfl⟩

theorem mem_fromOriginal_iff {projection : MixedBlockProjection.Projection} {row : Occurrence} :
    row ∈ fromOriginal projection ↔ SourceSite projection.view row := by
  rw [fromOriginal_ordered, mem_orderedSource_iff]

@[simp] theorem leaves_length (sources : List Occurrence) :
    (leaves sources).length = sources.length * 2 := by
  induction sources with
  | nil => rfl
  | cons source sources ih => simp [leaves, ih, Nat.add_mul]

/-- The first and second leaves occupy disjoint positions, even for equal
commitment values. The absolute positions add the current parent's count. -/
theorem leaves_at {sources : List Occurrence} {index : Nat} {row : Occurrence}
    (atRow : sources[index]? = some row) :
    (leaves sources)[2 * index]? = some row.description.scalars.commitments.1 ∧
      (leaves sources)[2 * index + 1]? = some row.description.scalars.commitments.2 := by
  induction sources generalizing index with
  | nil => simp at atRow
  | cons first sources ih =>
      cases index with
      | zero =>
          have eq : first = row := by simpa using atRow
          subst first
          simp [leaves]
      | succ index =>
          have tail := ih (index := index) (by simpa using atRow)
          rw [show 2 * (index + 1) = 2 * index + 1 + 1 by omega]
          simpa [leaves] using tail

private theorem descriptions_fields (view : Supported.View) :
    (descriptions view).map Description.fields = SupportedProjection.nativeJoinSplits view := by
  cases view with
  | legacy body =>
      cases body with
      | v1 => rfl
      | effectiveV2 =>
          simp only [descriptions, SupportedProjection.nativeJoinSplits, LegacyProjection.nativeJoinSplits,
            List.map_map]
          rfl
  | v3 | v4 =>
      simp only [descriptions, SupportedProjection.nativeJoinSplits, List.map_map]
      rfl
  | v5 | v6 => rfl

private theorem map_triple_fromDescriptions {α : Type} (tx index : Nat)
    (describe : α → Description) (values : List α) (tail : List Occurrence) :
    (fromDescriptions tx describe index values tail).map Occurrence.triple =
      semanticAllJoinSplits.forTransaction tx index (values.map fun value => (describe value).fields) ++
        tail.map Occurrence.triple := by
  induction values generalizing index with
  | nil => rfl
  | cons value more ih => simp [fromDescriptions, Occurrence.triple, semanticAllJoinSplits.forTransaction, ih]

/-- Use the fieldwise laws of the executable `JoinSplit` equality. No change
to the historical record type or to the original-stream check is needed. -/
local instance : LawfulBEq JoinSplit where
  eq_of_beq := by
    intro left right same
    change instBEqJoinSplit.beq left right = true at same
    cases left
    cases right
    simpa [instBEqJoinSplit.beq] using same
  rfl := by
    intro source
    change instBEqJoinSplit.beq source source = true
    cases source
    simp [instBEqJoinSplit.beq]

private theorem triples_go {views : List Supported.View} {transactions : List Transaction}
    (agree : fieldsAgree views transactions = true) (index : Nat) :
    (fromViews index views).map Occurrence.triple = semanticAllJoinSplits.go index transactions := by
  induction views generalizing transactions index with
  | nil => cases transactions <;> simp_all [fieldsAgree, fromViews, semanticAllJoinSplits.go]
  | cons view views ih =>
      cases transactions with
      | nil => simp [fieldsAgree] at agree
      | cons tx txs =>
          have both : SupportedProjection.nativeJoinSplits view = tx.joinSplits ∧
              fieldsAgree views txs = true := by simpa [fieldsAgree] using agree
          have head := (descriptions_fields view).trans both.1
          rw [semanticAllJoinSplits.go, ← head, ← ih both.2 (index + 1)]
          cases view with
          | legacy body => cases body <;> simp [fromViews, descriptions, map_triple_fromDescriptions,
              semanticAllJoinSplits.forTransaction, Function.comp_def]
          | v3 | v4 | v5 | v6 => simp [fromViews, descriptions, map_triple_fromDescriptions,
              semanticAllJoinSplits.forTransaction, Function.comp_def]

theorem triples_of_fieldsAgree {projection : MixedBlockProjection.Projection} {transactions : List Transaction}
    (agree : fieldsAgree projection.view.transactions transactions = true) :
    (fromOriginal projection).map Occurrence.triple = semanticAllJoinSplits transactions :=
  triples_go agree 0

private theorem preV5_fields (digest : SupportedProjection.Digest) (cursor : Cursor)
    (view : Supported.View) (domain : Identity.PreV5.IdentityDomain view)
    (bounded : view.outputs.length ≤ UInt32.size) :
    (SupportedProjection.fields digest cursor view domain bounded).joinSplits =
      SupportedProjection.nativeJoinSplits view := by
  cases view with
  | legacy | v3 | v4 => rfl
  | v5 | v6 => exact False.elim domain

private theorem transactionSource_fields {sha blake index plans transactions}
    (roles : MixedBlockProjection.TransactionSource sha blake index plans transactions) :
    fieldsAgree (plans.map MixedBlockProjection.PlannedTransaction.view) transactions = true := by
  induction roles with
  | nil => rfl
  | @preV5 index view domain bounded tx plans txs _ eq _ ih =>
      subst tx
      simp [fieldsAgree, MixedBlockProjection.PlannedTransaction.view, preV5_fields, ih]
  | @v5 index view admission id auth tx plans txs _ _ eq _ ih =>
      subst tx
      simp [fieldsAgree, MixedBlockProjection.PlannedTransaction.view,
        SupportedProjection.nativeJoinSplits, V5ComputedProjection.assemble, ih]
  | @v6 index view admission tx plans txs record _ ih =>
      simp [fieldsAgree, MixedBlockProjection.PlannedTransaction.view,
        SupportedProjection.nativeJoinSplits, record.joinSplits, ih]

theorem mixed_fieldsAgree {sha blake cursor projection}
    (source : MixedBlockProjection.Source sha blake cursor projection) :
    fieldsAgree projection.view.transactions projection.block.transactions = true := by
  obtain ⟨plan, transactions, _, framed, roles, rfl⟩ := source
  change fieldsAgree plan.view.transactions transactions = true
  rw [← framed]
  exact transactionSource_fields roles

theorem mixed_wire {sha blake cursor projection}
    (source : MixedBlockProjection.Source sha blake cursor projection) :
    Zcash.Block.Supported.ViewWireSpec cursor projection.view { cursor with position := cursor.limit } := by
  obtain ⟨plan, transactions, wire, _, _, rfl⟩ := source
  exact wire

/-- Complete PHGR/Groth16 grammar of the actual selected source description.
This does not claim that its opaque proof authorizes a spend. -/
def Description.Wire (description : Description) (first last : Cursor) : Prop :=
  match description with
  | .phgr view => Zcash.Pools.Sprout.Wire.ViewWireSpec first view last
  | .groth16 view => Groth16Wire.ViewWireSpec first view last

private theorem u32Consumes {first last : Cursor} {word : UInt32}
    (source : UInt32WireSpec first word last) : first.Consumes last 4 := by
  obtain ⟨_, wire, _⟩ := source
  exact wire.1

private theorem description_wire_at {cursor next : Cursor} {transaction : Supported.View}
    {index : Nat} {description : Description}
    (wire : Supported.ViewWireSpec cursor transaction next)
    (atDescription : (descriptions transaction)[index]? = some description) :
    ∃ first last, description.Wire first last ∧ first.bytes = cursor.bytes ∧ first.limit = cursor.limit := by
  cases transaction with
  | legacy legacy =>
      cases legacy with
      | v1 _ => simp [descriptions] at atDescription
      | effectiveV2 body =>
          change EffectiveV2.ViewWireSpec cursor body next at wire
          obtain ⟨_, _, _, _, _, _, _, _, version, _, inputs, outputs, lock, joins, _⟩ := wire
          simp only [descriptions, List.getElem?_map, Option.map_eq_some_iff] at atDescription
          obtain ⟨value, indexed, rfl⟩ := atDescription
          obtain ⟨first, last, source, bytes, limit, _, _⟩ := joins.at_index Wire.elementMinimum indexed
          have v := version.1.1.advances
          have i := inputs.advances Transparent.Wire.inputWireMinimum
          have o := outputs.advances Transparent.Wire.outputWireMinimum
          have l := (u32Consumes lock).advances
          exact ⟨first, last, source, bytes.trans (l.2.1.trans (o.2.1.trans (i.2.1.trans v.2.1))),
            limit.trans (l.2.2.1.trans (o.2.2.1.trans (i.2.2.1.trans v.2.2.1)))⟩
  | v3 body =>
      change V3.ViewWireSpec cursor body next at wire
      obtain ⟨_, _, _, _, _, _, _, _, _, _, version, group, _, inputs, outputs, lock, _, expiry, joins, _⟩ := wire
      simp only [descriptions, List.getElem?_map, Option.map_eq_some_iff] at atDescription
      obtain ⟨value, indexed, rfl⟩ := atDescription
      obtain ⟨first, last, source, bytes, limit, _, _⟩ := joins.at_index Wire.elementMinimum indexed
      have v := version.1.1.advances
      have g := (u32Consumes group).advances
      have i := inputs.advances Transparent.Wire.inputWireMinimum
      have o := outputs.advances Transparent.Wire.outputWireMinimum
      have l := (u32Consumes lock).advances
      have e := (u32Consumes expiry).advances
      exact ⟨first, last, source, bytes.trans (e.2.1.trans (l.2.1.trans (o.2.1.trans (i.2.1.trans
        (g.2.1.trans v.2.1))))), limit.trans (e.2.2.1.trans (l.2.2.1.trans (o.2.2.1.trans
          (i.2.2.1.trans (g.2.2.1.trans v.2.2.1)))))⟩
  | v4 body =>
      change V4.ViewWireSpec cursor body next at wire
      obtain ⟨_, _, _, _, envelope, _, bodyWire⟩ := wire
      obtain ⟨_, _, _, _, _, _, _, _, _, inputs, outputs, lock, _, expiry, _, balance, spends, saplingOutputs,
        joins, _, _⟩ := bodyWire
      simp only [descriptions, List.getElem?_map, Option.map_eq_some_iff] at atDescription
      obtain ⟨value, indexed, rfl⟩ := atDescription
      obtain ⟨first, last, source, bytes, limit, _, _⟩ := joins.at_index Groth16Wire.elementMinimum indexed
      have v := envelope.advances
      have i := inputs.advances Transparent.Wire.inputWireMinimum
      have o := outputs.advances Transparent.Wire.outputWireMinimum
      have l := (u32Consumes lock).advances
      have e := (u32Consumes expiry).advances
      have b := balance.1.advances
      have s := spends.advances Zcash.Pools.Sapling.WireV4.Spend.elementMinimum
      have so := saplingOutputs.advances Zcash.Pools.Sapling.WireV4.Output.elementMinimum
      exact ⟨first, last, source, bytes.trans (so.2.1.trans (s.2.1.trans (b.2.1.trans (e.2.1.trans
        (l.2.1.trans (o.2.1.trans (i.2.1.trans v.2.1))))))),
        limit.trans (so.2.2.1.trans (s.2.2.1.trans (b.2.2.1.trans (e.2.2.1.trans
        (l.2.2.1.trans (o.2.2.1.trans (i.2.2.1.trans v.2.2.1)))))))⟩
  | v5 | v6 => simp [descriptions] at atDescription

/-- Bind a retained occurrence to its actual transaction ordinal, selected
layout, and original block backing array, with no reparsed/repaired offset. -/
theorem SourceSite.wire {view : Zcash.Block.Supported.View} {cursor next : Cursor} {row : Occurrence}
    (site : SourceSite view row) (wire : Zcash.Block.Supported.ViewWireSpec cursor view next) :
    ∃ transaction first last, view.transactions[row.txIndex]? = some transaction ∧
      (descriptions transaction)[row.joinSplitIndex]? = some row.description ∧
      Supported.ViewWireSpec transaction.cursor transaction transaction.next ∧
      row.description.Wire first last ∧ first.bytes = cursor.bytes ∧ first.limit = cursor.limit := by
  obtain ⟨transaction, atTx, atDescription⟩ := site
  obtain ⟨txWire, bytes, limit, _⟩ := wire.transaction_at atTx
  obtain ⟨first, last, jsWire, jsBytes, jsLimit⟩ := description_wire_at txWire atDescription
  exact ⟨transaction, first, last, atTx, atDescription, txWire, jsWire, jsBytes.trans bytes, jsLimit.trans limit⟩

private theorem hashConsumes {first last : Cursor} {hash : Hash32}
    (source : Hash32WireSpec first hash last) : first.Consumes last 32 := by
  obtain ⟨_, wire, _⟩ := source
  exact wire.1

private theorem Description.Wire.scalar {description : Description} {first last : Cursor}
    (wire : description.Wire first last) :
    description.span.start = first.position ∧
      ∃ after, Fields.ScalarWireSpec first description.scalars after := by
  cases description with
  | phgr view =>
      obtain ⟨start, _, afterOld, afterNew, afterAnchor, afterNull0, afterNull1, afterCm0, afterCm1,
        afterEph, afterSeed, afterMac0, after, _, _, old, new, anchor, null0, null1,
        cm0, cm1, eph, seed, mac0, mac1, _, _, _⟩ := wire
      exact ⟨start, after, afterOld, afterNew, afterAnchor, afterNull0, afterNull1, afterCm0, afterCm1,
        afterEph, afterSeed, afterMac0, old, new, anchor, null0, null1, cm0, cm1, eph, seed, mac0, mac1⟩
  | groth16 view =>
      obtain ⟨start, _, after, _, _, scalars, _, _, _⟩ := wire
      exact ⟨start, after, scalars⟩

/-- Prove both precise source slices independently of hex display and the
chosen proof body. They are separate intervals even when their bytes agree. -/
theorem Description.Wire.commitment_bytes {description : Description} {first last : Cursor}
    (wire : description.Wire first last) :
    (description.commitmentSpan 0).extract first.bytes = description.scalars.commitments.1.toWireBytes ∧
      (description.commitmentSpan 1).extract first.bytes = description.scalars.commitments.2.toWireBytes := by
  obtain ⟨start, after, _, _, _, _, afterNull1, afterCm0, afterCm1, _, _, _,
    ⟨_, old, _⟩, ⟨_, new, _⟩, anchor, null0, null1, cm0, cm1, _, _, _, _⟩ := wire.scalar
  have scalarHead : first.Consumes afterNull1 112 :=
    ((((old.1.trans new.1).trans (hashConsumes anchor)).trans (hashConsumes null0)).trans
      (hashConsumes null1))
  have p := scalarHead.position_eq
  have c0 := (hashConsumes cm0).position_eq
  have c1 := (hashConsumes cm1).position_eq
  have b := scalarHead.bytes_eq
  have b0 := (hashConsumes cm0).bytes_eq
  have firstExtract := cm0.source_extract_eq_toWireBytes
  have secondExtract := cm1.source_extract_eq_toWireBytes
  exact ⟨by simpa [Description.commitmentSpan, Span.extract, start, p, c0, b] using firstExtract,
    by simpa [Description.commitmentSpan, Span.extract, start, p, c0, c1, b0, b, Nat.add_assoc] using secondExtract⟩

/-- The actual preparation's checked aggregate counts those same descriptions,
not an independent list of leaves or a count carried by a provider. -/
theorem prepared_count {sha blake state cursor time scope}
    (source : MixedBlockValidation.PreparedSource sha blake state cursor time scope)
    (fold : SourcePreparedFold state scope.prepared.block scope.prepared) :
    scope.prepared.sproutCommitments =
      (leaves (fromOriginal scope.commitments.projection)).length := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, count, _⟩ :=
    fold
  have fields : fieldsAgree scope.commitments.projection.view.transactions scope.prepared.block.transactions = true := by
    rw [source.binding.2.1]
    exact mixed_fieldsAgree source.commitments.projection
  have triples := congrArg List.length (triples_of_fieldsAgree fields)
  simp only [List.length_map] at triples
  rw [count, leaves_length, triples]

/-- Both leaves from an indexed global occurrence are the actual block byte
slices at the indicated slots, not fields read back from a trace reply. -/
theorem mixed_leaf_bytes_at {sha blake cursor projection index row}
    (source : MixedBlockProjection.Source sha blake cursor projection)
    (indexed : (fromOriginal projection)[index]? = some row) :
    ∃ cm0 cm1,
      (leaves (fromOriginal projection))[2 * index]? = some cm0 ∧
      (leaves (fromOriginal projection))[2 * index + 1]? = some cm1 ∧
      (row.description.commitmentSpan 0).extract cursor.bytes = cm0.toWireBytes ∧
      (row.description.commitmentSpan 1).extract cursor.bytes = cm1.toWireBytes := by
  have site := mem_fromOriginal_iff.mp (List.mem_of_getElem? indexed)
  obtain ⟨_, first, _, _, _, _, wire, bytes, _⟩ := site.wire (mixed_wire source)
  have leafAt := leaves_at indexed
  have leafBytes := wire.commitment_bytes
  rw [bytes] at leafBytes
  exact ⟨_, _, leafAt.1, leafAt.2, leafBytes.1, leafBytes.2⟩

end Zcash.Validation.Historical.SproutSource
