module

public import Zcash.Validation.Historical.LocalSaplingRecoveryProofs
public import Zcash.Block.Supported.Proofs
public import Zcash.Transaction.V4.Proofs
public import Zcash.Transaction.V5.LayoutProofs
public import Zcash.Transaction.V6.LayoutProofs
public import Zcash.Pools.Sapling.WireV5.ReaderProofs

@[expose] public section

namespace Zcash.Validation.Historical.LocalSaplingRecovery

open Zcash.Encoding.Fields Zcash.Pools.Sapling
open SaplingAuthorization (componentOf)

/-- The selected original output grammar includes all three decoded fields
and both ciphertext slices; the V4 constructor also binds the inline proof. -/
def OutputView.ExactWire (raw : ByteArray) (out : OutputView) : Prop :=
  ∃ first last : Cursor, first.bytes = raw ∧
    match out with
    | .v4 v => WireV4.Output.ViewWireSpec first v last
    | .modern v => WireV5.Output.ViewWireSpec first v last

private theorem modernOutputWire {first last : Cursor} {bundle : WireV5.View} {i : Nat}
    {out : WireV5.Output.View} (wire : WireV5.ViewWireSpec first bundle last)
    (indexed : bundle.outputs[i]? = some out) : (OutputView.modern out).ExactWire first.bytes := by
  obtain ⟨_, _, _, _, spends, outs, _⟩ := wire
  obtain ⟨start, stop, source, backing, _, _, _⟩ := outs.at_index WireV5.Output.elementMinimum indexed
  exact ⟨start, stop, backing.trans (spends.advances WireV5.Spend.elementMinimum).2.1, source⟩

private theorem TransactionView.outputWire {tx : TransactionView} {i : Nat} {out : OutputView}
    (wire : Zcash.Transaction.Supported.ViewWireSpec tx.original.cursor tx.original tx.original.next)
    (indexed : tx.outputs[i]? = some out) : out.ExactWire tx.original.cursor.bytes := by
  cases tx with
  | v4 view =>
    simp only [TransactionView.outputs, List.getElem?_map] at indexed
    cases h : view.saplingOutputs[i]? with
    | none => simp [h] at indexed
    | some v =>
      simp only [h, Option.map_some, Option.some.injEq] at indexed
      subst out
      obtain ⟨_, _, _, _, envelope, _, body⟩ := wire
      obtain ⟨_, _, _, _, _, _, _, _, _, inputs, outs, lock, _, expiry, _, balance, spends,
        saplingOutputs, _, _, _⟩ := body
      obtain ⟨first, last, source, backing, _, _, _⟩ := saplingOutputs.at_index WireV4.Output.elementMinimum h
      obtain ⟨_, expiryLE, _⟩ := expiry
      obtain ⟨_, lockLE, _⟩ := lock
      refine ⟨first, last, ?_, source⟩
      exact backing.trans ((spends.advances WireV4.Spend.elementMinimum).2.1.trans
        (balance.1.bytes_eq.trans (expiryLE.1.bytes_eq.trans (lockLE.1.bytes_eq.trans
          ((outs.advances Zcash.Transaction.Transparent.Wire.outputWireMinimum).2.1.trans
            ((inputs.advances Zcash.Transaction.Transparent.Wire.inputWireMinimum).2.1.trans envelope.advances.2.1))))))
  | modern tx =>
    simp only [TransactionView.outputs, List.getElem?_map] at indexed
    cases h : (componentOf tx).outputs[i]? with
    | none => simp [h] at indexed
    | some v =>
      simp only [h, Option.map_some, Option.some.injEq] at indexed
      subst out
      cases tx with
      | v5 view =>
        obtain ⟨origin, start, stop, after, envelope, _, body⟩ := wire
        have front : Zcash.Transaction.V5.FrontWireSpec view.cursor view view.next :=
          ⟨origin, start, stop, after, envelope, body⟩
        obtain ⟨first, last, sapling, backing, _⟩ := front.sapling_source
        change (OutputView.modern v).ExactWire view.cursor.bytes
        simpa only [backing] using modernOutputWire sapling h
      | v6 view =>
        obtain ⟨_, front⟩ := Zcash.Transaction.V6.ViewWireSpec.front_source wire
        obtain ⟨first, last, sapling, backing, _⟩ := front.sapling_source
        simpa only [backing] using modernOutputWire sapling h

/-- Lift the producer result to the original block's grammar: every canonical
summary has the local note and ordered conversation for this exact output of
the original first transaction. No recovery receipt or native operation meaning
appears among the premises. -/
theorem SourceProduced.original_output
    {sha : Zcash.Primitives.Sha256.Interpretation} {blake : Zcash.Primitives.Blake2b256.Interpretation}
    {cursor : Cursor} {projection : MixedBlockProjection.Projection} {prepared : Prepared}
    {job : Zcash.Primitives.Historical.Job} {p : Produced} {i : Nat} {out : OutputView}
    (h : SourceProduced projection prepared job p)
    (original : MixedBlockProjection.Source sha blake cursor projection)
    (indexed : p.source.transaction.outputs[i]? = some out) :
    ∃ r, p.rows[i]? = some r ∧ p.outputs[i]? = some r.project ∧
      RowSource p.source i out r ∧ out.ExactWire cursor.bytes ∧
      Recovery.Local.Related Recovery.localPrimitives p.source.version (out.input cursor.bytes) r.note := by
  have atHead : projection.view.transactions[0]? = some p.source.transaction.original := by
    have head := h.selected.original
    cases txs : projection.view.transactions with
    | nil => simp [txs] at head
    | cons hd tl => simpa [txs] using head
  obtain ⟨plan, txs, blockWire, _, _, assembled⟩ := original
  subst projection
  obtain ⟨wire, bytes, _, _⟩ := blockWire.transaction_at atHead
  obtain ⟨r, atRow, rowSource⟩ := h.rows.atIndex indexed
  simp only [Nat.zero_add] at rowSource
  have outWire := p.source.transaction.outputWire wire indexed
  refine ⟨r, atRow, by simp [Produced.outputs, List.getElem?_map, atRow], rowSource, ?_, ?_⟩
  · rwa [bytes] at outWire
  · simpa only [bytes] using rowSource.related

end Zcash.Validation.Historical.LocalSaplingRecovery
