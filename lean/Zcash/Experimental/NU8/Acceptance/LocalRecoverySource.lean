module

public import Zcash.Experimental.NU8.Acceptance.ResolutionRecovery
public import Zcash.Experimental.NU8.Economics.LocalRecoveryProofs
public import Zcash.Transaction.V7.Shielded.IndexProofs
public import Zcash.Transaction.V7.Envelope.PayloadProofs
public import Zcash.Transaction.V6.LayoutProofs
import all Zcash.Experimental.NU8.Block.WireProofs
import all Zcash.Experimental.NU8.Economics.RecoveryProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.LocalRecoverySource
open Zcash.Encoding.Fields Zcash.Pools.Orchard Zcash.Transaction.V7
open Economics (RecoveryJob recoveryJob)

/-- The selected job is bounded by the first original transaction, not the
Ironwood effect payload alone. Every Action is indexed inside that cursor. -/
structure Extracted (p : Policy.Prepared) : Prop where
  occurrence : ∃ tx, p.block.view.transactions[0]? = some tx ∧ (recoveryJob p).source = tx.source
  selected : RecoveryCoinbase p
  cursor : (recoveryJob p).source.Valid
  action : ∀ {i : Nat} {a : WireV5.Action.View}, (recoveryJob p).actions[i]? = some a →
    ∃ first last, WireV5.Action.ViewWireSpec first a last ∧ first.bytes = (recoveryJob p).source.bytes ∧
      Economics.LocalRecovery.InCoinbase (recoveryJob p) a

private theorem ordBounds {job : RecoveryJob} {first last : Cursor} {a : WireV5.Action.View}
    (wire : WireV5.Action.ViewWireSpec first a last) (lower : job.source.position ≤ first.position)
    (upper : last.position ≤ job.source.limit) : Economics.LocalRecovery.InCoinbase job a := by
  have advance := wire.consumes.position_eq
  change last.position = first.position + 820 at advance
  change job.source.position ≤ a.span.start ∧ a.span.stop - a.span.start = 820 ∧ a.span.stop ≤ job.source.limit
  rw [wire.1,wire.2.1]
  exact ⟨lower,by omega,upper⟩

private theorem v6Action {source : Cursor} {v : Zcash.Transaction.V6.View} {i : Nat} {a : WireV5.Action.View}
    (wire : Zcash.Transaction.V6.ViewWireSpec source v { source with position := source.limit })
    (hit : v.ironwood.actions[i]? = some a) :
    ∃ first last, WireV5.Action.ViewWireSpec first a last ∧ first.bytes = source.bytes ∧
      source.position ≤ first.position ∧ last.position ≤ source.limit := by
  obtain ⟨_,_,first,last,_,_,_,_,_,parsed,_,signature,bytes,_,_,_,lower,before,upper⟩ :=
    wire.ironwood_action_signature_association hit
  exact ⟨first,last,parsed,bytes,lower,before.trans (signature.1.advances.position_le.trans upper)⟩

private theorem v7Action {source : Cursor} {v : Zcash.Transaction.Digest.V7.Joined}
    {owner : Shielded.Owned Shielded.Protocol.View} {i : Nat} {a : WireV5.Action.View}
    (wire : Zcash.Transaction.Digest.V7.Source source v) (chosen : v.shielded.ironwood = some owner)
    (hit : owner.body.effects.actions[i]? = some a) :
    ∃ first last, WireV5.Action.ViewWireSpec first a last ∧ first.bytes = source.bytes ∧
      source.position ≤ first.position ∧ last.position ≤ source.limit := by
  have selected := wire.shielded.ironwood
  rw [chosen] at selected
  obtain ⟨owned,body⟩ := selected
  obtain ⟨_,first,last,_,_,_,_,_,_,_,parsed,loc,_,_,_,_,_,_,_⟩ := body.action hit
  have outer : owner.owner.envelope = v.envelope := owned.2.1.trans wire.shieldedEnvelope
  have lookup : Envelope.lookup v.envelope.effects 4 = some owner.owner.effect := by
    simpa only [Envelope.View.join, wire.shieldedEnvelope] using owned.2.2.1
  obtain ⟨stop,rendered,endAt⟩ := wire.envelope
  obtain ⟨_,lower,upper,raw,start,limit⟩ := rendered.payload_scope (.inl (Envelope.lookup_mem lookup).1)
  simp only [Shielded.Owner.effectCursor,outer] at loc
  have outerLower := start.symm ▸ lower
  have outerUpper := limit.symm ▸ (by rwa [← endAt] : owner.owner.effect.2.item.body.stop ≤ source.limit)
  exact ⟨first,last,parsed,loc.1.trans raw,Nat.le_trans outerLower loc.2.2.1,Nat.le_trans loc.2.2.2 outerUpper⟩

theorem extracted {sha q p} (prepared : Policy.PreparedFrom sha q p) : Extracted p := by
  have nonempty : p.block.view.transactions ≠ [] := by
    rw [prepared.view]; exact prepared.flight.policy.nonempty
  cases txs : p.block.view.transactions with
  | nil => exact False.elim (nonempty txs)
  | cons tx rest =>
    have hit : p.block.view.transactions[0]? = some tx := by simp [txs]
    obtain ⟨_,_,_,row,_,_,_,_,_,found,_,_,request,_,original,_,_⟩ := prepared.original hit
    have first : p.proposal.rows.head? = some row := by
      simpa only [List.head?_eq_getElem?] using found
    have source : Coins.Original p.request.parameters row.frame.request row.frame := by
      rw [original.request]; exact original
    have selected := RecoveryCoinbase.of_original first source
    obtain ⟨wire,_,_,_,raw⟩ := prepared.bindings.1.toInventory.wire.transaction_at hit
    have advances := Block.Wire.txMinimum wire
    have endpoints := Block.Wire.txSpan wire
    have cursor : tx.source.Valid := by
      rw [raw]
      refine ⟨?_,?_⟩
      · simpa only [endpoints.1,endpoints.2] using advances.position_le
      · have bytes := (prepared.bindings.1.toInventory.wire.transaction_at hit).2.1
        rw [← bytes]
        simpa only [endpoints.2] using advances.2.2.2.2.trans advances.1.2
    have jobSource : (recoveryJob p).source = tx.source := by
      simp [recoveryJob, first, request]
    refine ⟨⟨tx,hit,jobSource⟩,selected,jobSource.symm ▸ cursor,?_⟩
    intro i a action
    cases frame : row.frame.body with
    | old b =>
      cases b with
      | v5 b => rw [(Economics.recoveryJob_v5 p row b first frame).2.1] at action; cases action
      | v6 b =>
        obtain ⟨v,id,exactFrame,parsed,_⟩ := Economics.originalV6 source frame
        obtain ⟨sourceEq,actions,_⟩ := Economics.recoveryJob_v6 p row v id first exactFrame parsed
        rw [actions] at action
        obtain ⟨left,right,parsed,bytes,lower,upper⟩ := v6Action parsed.1 action
        exact ⟨left,right,parsed,bytes.trans (congrArg Cursor.bytes sourceEq.symm),
          ordBounds parsed (by rwa [sourceEq]) (by rwa [sourceEq])⟩
    | modern v roots =>
      obtain ⟨parsed,actions⟩ := Economics.recoveryJob_v7_original p row v roots first source frame
      have sourceEq := (Economics.recoveryJob_v7 p row v roots first frame).1
      rw [actions] at action
      cases chosen : v.shielded.ironwood with
      | none => simp [chosen] at action
      | some o =>
        simp only [chosen,Option.elim_some] at action
        obtain ⟨left,right,parsed,bytes,lower,upper⟩ := v7Action parsed chosen action
        exact ⟨left,right,parsed,bytes.trans (congrArg Cursor.bytes sourceEq.symm),
          ordBounds parsed (by rwa [sourceEq]) (by rwa [sourceEq])⟩

/-- The recovery plan's `rho` is the exact original nullifier word, not a
plaintext field or a reduced reconstruction. -/
theorem rho_of_wire {first last : Cursor} {a : WireV5.Action.View}
    (wire : WireV5.Action.ViewWireSpec first a last) :
    Recovery.wire a.nullifier = first.bytes.extract (a.span.start + 32) (a.span.start + 64) := by
  obtain ⟨start,_,afterCv,afterNullifier,_,_,_,_,cv,nf,_,_,_,_,_⟩ := wire
  have bytes := Zcash.Encoding.Words.Hash32WireSpec.source_extract_eq_appendLE nf
  obtain ⟨_,cvRead,_⟩ := cv
  obtain ⟨_,nfRead,_⟩ := nf
  rw [cvRead.1.bytes_eq, nfRead.1.position_eq, cvRead.1.position_eq, ← start] at bytes
  exact bytes.symm

theorem progress {sha s c} (prepared : Economics.PreparedFrom sha s c)
    (recovered : ∀ a ∈ (recoveryJob c.prepared).actions,
      ∃ n, Recovery.Related Economics.LocalRecovery.primitives
        (a.materialize (recoveryJob c.prepared).source.bytes) n)
    (paid : Economics.Payouts c.schedule.required c.prepared.proposal.rows) :
    ∃ r x, Economics.LocalRecovery.collect c.job = .ok r ∧ Economics.finish c r = .ok x := by
  have own := extracted prepared.policy
  apply Economics.LocalRecovery.economic_progress prepared.job ?_ paid
  refine ⟨own.selected.ready,own.cursor,?_⟩
  intro a mem
  obtain ⟨i,hit⟩ := List.getElem?_of_mem mem
  obtain ⟨_,_,_,_,within⟩ := own.action hit
  exact ⟨within,recovered a mem⟩

theorem empty_v5 {sha q p row b} (prepared : Policy.PreparedFrom sha q p)
    (first : p.proposal.rows.head? = some row) (frame : row.frame.body = .old (.v5 b)) :
    Economics.LocalRecovery.collect (recoveryJob p) = .ok ⟨recoveryJob p,[],[]⟩ := by
  obtain ⟨_,absent,ready⟩ := Economics.recoveryJob_v5 p row b first frame
  exact Economics.LocalRecovery.no_actions ready (extracted prepared).cursor absent

theorem absent_v7 {sha q p row v roots} (prepared : Policy.PreparedFrom sha q p)
    (first : p.proposal.rows.head? = some row) (frame : row.frame.body = .modern v roots)
    (noneSelected : v.shielded.ironwood = none) :
    Economics.LocalRecovery.collect (recoveryJob p) = .ok ⟨recoveryJob p,[],[]⟩ := by
  obtain ⟨_,actions,ready⟩ := Economics.recoveryJob_v7 p row v roots first frame
  exact Economics.LocalRecovery.no_actions ready (extracted prepared).cursor (by simp [actions,noneSelected])

end Zcash.Experimental.NU8.Acceptance.LocalRecoverySource
