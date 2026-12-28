module

public import Zcash.Experimental.NU8.Acceptance.SaplingInputsConcrete
public import Zcash.Experimental.NU8.Acceptance.ProtocolPedersenOutputs
import Zcash.Transaction.Supported.LocalityProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SaplingInputs

open Zcash.Types Zcash.Encoding.Fields Zcash.Pools.Sapling.Statement
open Zcash.Validation.Historical
open Zcash.Validation.Historical.SaplingAuthorization (componentOf OutputSource Rows outputKey)
open Authorization.Shielded (Call Receipt)
open MixedShielded (oldSpendCalls oldOutputCalls)

private theorem spendCallCount {raw msg anchor start effects proofs sigs rs xs calls rest}
    (ok : oldSpendCalls raw msg anchor start effects proofs sigs rs = some (xs,calls,rest)) :
    calls.length = 2*effects.length := by
  induction effects generalizing start proofs sigs rs xs calls rest with
  | nil => cases proofs <;> cases sigs <;> simp_all [oldSpendCalls]
  | cons effect effects ih =>
    cases proofs with
    | nil => simp [oldSpendCalls] at ok
    | cons proof proofs =>
      cases sigs with
      | nil => simp [oldSpendCalls] at ok
      | cons sig sigs =>
        cases rs with
        | nil => simp [oldSpendCalls] at ok
        | cons p rs =>
          cases rs with
          | nil => simp [oldSpendCalls] at ok
          | cons s rs =>
            simp only [oldSpendCalls] at ok
            split at ok
            next =>
              split at ok
              next =>
                simp only [bind,Option.bind] at ok
                cases ht : oldSpendCalls raw msg anchor (start+1) effects proofs sigs rs with
                | none => simp [ht] at ok
                | some nextRows =>
                  rcases nextRows with ⟨ys, cs, remaining⟩
                  simp only [ht] at ok
                  split at ok
                  · contradiction
                  · cases ok
                    have count := ih ht
                    simp only [List.length_cons,count]; omega
              next => contradiction
            next => contradiction

def oldProofCall (raw : ByteArray) (i : Nat) (input : OutputInputs) (proof : Span) : Call :=
  ⟨.outputProof i, .proof [input.instanceValues.map encodeBase] (proof.extract raw)⟩

private theorem outputCallAt {raw start effects proofs rs xs calls rest}
    (ok : oldOutputCalls raw start effects proofs rs = some (xs,calls,rest)) {j effect}
    (hit : effects[j]? = some effect) :
    ∃ input proof, xs[j]? = some input ∧ proofs[j]? = some proof ∧ OutputSource group effect input ∧
      calls[j]? = some (oldProofCall raw (start+j) input proof) := by
  induction effects generalizing start proofs rs xs calls rest j with
  | nil => simp at hit
  | cons effect' effects ih =>
    cases proofs with
    | nil => simp [oldOutputCalls] at ok
    | cons proof' proofs =>
      cases rs with
      | nil => simp [oldOutputCalls] at ok
      | cons q rs =>
        simp only [oldOutputCalls] at ok
        split at ok
        next =>
          split at ok
          next input _ =>
            simp only [bind,Option.bind] at ok
            cases ht : oldOutputCalls raw (start+1) effects proofs rs with
            | none => simp [ht] at ok
            | some nextRows =>
              rcases nextRows with ⟨ys,cs,remaining⟩
              simp only [ht] at ok
              split at ok
              · contradiction
              · cases ok
                cases j with
                | zero =>
                  simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
                  subst effect
                  exact ⟨input.val,proof',rfl,rfl,input.property,by simp [oldProofCall]⟩
                | succ j =>
                  obtain ⟨input',proof,atI,atP,source,atCall⟩ := ih ht hit
                  refine ⟨input',proof,atI,atP,source,?_⟩
                  simpa only [List.getElem?_cons_succ, show start+1+j = start+(j+1) by omega] using atCall
          next => contradiction
        next => contradiction

/-- The suffix's legacy dispatch, with the original V5/V6 source and common
message over the same resolved inputs. Witness-free proof readback is
available at each original Output position. -/
structure OldOutputsAt (p : Policy.Prepared) (plan : MixedShielded.Plan) (es : List MixedShielded.Evidence)
    (i : Nat) (v : ActionAuthorization.TxView) (r : Coins.Resolved) (row : MixedShielded.OldRow)
    (k : Nat) (e : MixedShielded.Evidence) (prim : MixedShielded.Primitives) (outputs : List OutputInputs) : Prop where
  transaction : p.block.view.transactions[i]? = some (.old v.supported)
  resolved : p.proposal.rows[i]? = some r
  source : RedPallas.ResolvedOccurrence p i (.old v.supported) r
  view : row.view = v
  previous : MixedShielded.LegacyPrevious r.spent row.previousOutputs
  message : v.CommonMessage Zcash.Primitives.Blake2b256.Model.hash row.previousOutputs row.message
  jobAt : (MixedShielded.jobs plan)[RedPallas.jobIndex plan i k]? = some (.old row .sapling)
  evidenceAt : es[RedPallas.jobIndex plan i k]? = some e
  associated : MixedShielded.association (.old row .sapling) e = true
  effects : (componentOf v).outputs = ProtocolPedersen.originalSaplingOutputs r.frame
  representation : Rows (OutputSource group) (componentOf v).outputs outputs
  proofAt : ∀ (j : Nat) effect, (componentOf v).outputs[j]? = some effect →
    ∃ input proof receipt, outputs[j]? = some input ∧ (componentOf v).outputProofs[j]? = some proof ∧
      OutputSource group effect input ∧ e.receipts[2*(componentOf v).spends.length+j]? = some receipt ∧
      receipt.accepted = true ∧ receipt.call = oldProofCall v.bytes j input proof ∧
      (algorithms prim).outputProof outputKey input.instanceValues (proof.extract v.bytes)

private theorem old_outputs_of_check {r e prim}
    (checked : MixedShielded.association (.old r .sapling) e = true)
    (accepted : ∀ q ∈ e.receipts, q.accepted = true)
    (meaning : ∀ q ∈ e.receipts, prim.meaning (.old r .sapling) q.call) :
    ∃ outputs, Rows (OutputSource group) (componentOf r.view).outputs outputs ∧
      ∀ (j : Nat) effect, (componentOf r.view).outputs[j]? = some effect →
        ∃ input proof receipt, outputs[j]? = some input ∧ (componentOf r.view).outputProofs[j]? = some proof ∧
          OutputSource group effect input ∧ e.receipts[2*(componentOf r.view).spends.length+j]? = some receipt ∧
          receipt.accepted = true ∧ receipt.call = oldProofCall r.view.bytes j input proof ∧
          (algorithms prim).outputProof outputKey input.instanceValues (proof.extract r.view.bytes) := by
  change MixedShielded.checkOldSapling r e.derived e.receipts = true at checked
  let s := componentOf r.view
  cases bal : s.balance with
  | none => simp [MixedShielded.checkOldSapling,show componentOf r.view = s from rfl,bal] at checked
  | some amount =>
    rcases amount with ⟨balance,span⟩
    cases sig : s.bindingSig with
    | none => simp [MixedShielded.checkOldSapling,show componentOf r.view = s from rfl,bal,sig] at checked
    | some binding =>
      cases sp : oldSpendCalls r.view.bytes r.message (s.anchor.map Prod.fst) 0 s.spends
          s.spendProofs s.spendAuthSigs e.receipts with
      | none => simp [MixedShielded.checkOldSapling,show componentOf r.view = s from rfl,bal,sig,sp] at checked
      | some tuple =>
        rcases tuple with ⟨spends,sc,rest⟩
        cases op : oldOutputCalls r.view.bytes 0 s.outputs s.outputProofs rest with
        | none => simp [MixedShielded.checkOldSapling,show componentOf r.view = s from rfl,bal,sig,sp,op] at checked
        | some tuple =>
          rcases tuple with ⟨outputs,oc,remaining⟩
          have same : componentOf r.view = s := rfl
          simp only [MixedShielded.checkOldSapling,same,bal,sig,sp,op] at checked
          change decide (_ ∧ _ ∧ _) = true at checked
          have checked := of_decide_eq_true checked
          refine ⟨outputs,MixedShielded.oldOutputCalls_source op,?_⟩
          intro j effect hit
          obtain ⟨input,proof,atI,atP,relation,atCall⟩ := outputCallAt op hit
          have scLen := spendCallCount sp
          have call := atCall
          simp only [Nat.zero_add] at call
          have atReceipt : (e.receipts.map Receipt.call)[2*s.spends.length+j]? =
              some (oldProofCall r.view.bytes j input proof) := by
            rw [checked.2.2,List.append_assoc,List.getElem?_append_right (by rw [scLen]; omega),scLen,
              Nat.add_sub_cancel_left,List.getElem?_append_left (List.getElem?_eq_some_iff.mp call).1]
            exact call
          rw [List.getElem?_map] at atReceipt
          obtain ⟨receipt,atQ,eq⟩ := Option.map_eq_some_iff.mp atReceipt
          have member := List.mem_of_getElem? atQ
          have proofTruth := meaning receipt member
          rw [eq] at proofTruth
          exact ⟨input,proof,receipt,atI,atP,relation,atQ,accepted receipt member,eq,
            rfl,by simpa [MixedShielded.Primitives.meaning,MixedShielded.Job.pool,oldProofCall] using proofTruth⟩

/-- The bounded old resolver and the block dispatch are two views of the
same original decoding; narrowing the cursor changes no Output row. -/
private theorem old_effects {params i v f b}
    (wire : v.Wire) (src : Coins.Original params ⟨i,(Block.Wire.Tx.old v.supported).source,.all⟩ f)
    (body : f.body = .old b) : (componentOf v).outputs = ProtocolPedersen.originalSaplingOutputs f := by
  rcases src with old | ⟨_,_,_,rfl⟩
  · cases v with
    | v5 v =>
      have wire : Zcash.Transaction.V5.ViewWireSpec v.cursor v v.next := wire
      have advance := wire.advances
      have frame : v.cursor.Replacement v.next {v.cursor with limit := v.next.position} :=
        ⟨⟨advance.position_le,Nat.le_trans advance.2.2.2.2 advance.1.2⟩,rfl,Nat.le_refl _,fun _ _ _ => rfl⟩
      let cursor := (Block.Wire.Tx.old (.v5 v)).source
      have cursorEq : cursor = {v.cursor with limit := v.next.position} := by
        change Cursor.mk v.cursor.bytes v.span.start v.span.stop = _
        rw [wire.2.1]
        rfl
      have bounded : Zcash.Transaction.V5.ViewWireSpec cursor (v.replaceSource cursor)
          {cursor with position := cursor.limit} := by
        rw [cursorEq]
        exact wire.replace_source frame
      cases old with
      | v5 other _ _ _ _ _ _ source =>
        have same := (Zcash.Transaction.V5.ViewWireSpec.unique bounded source.1).1
        subst other
        rfl
      | v6 _ _ _ _ _ _ _ earlier _ => exact (earlier ⟨_,bounded⟩).elim
    | v6 v =>
      have wire : Zcash.Transaction.V6.ViewWireSpec v.cursor v v.next := wire
      have advance := wire.advances
      have frame : v.cursor.Replacement v.next {v.cursor with limit := v.next.position} :=
        ⟨⟨advance.position_le,Nat.le_trans advance.2.2.2.2 advance.1.2⟩,rfl,Nat.le_refl _,fun _ _ _ => rfl⟩
      let cursor := (Block.Wire.Tx.old (.v6 v)).source
      have cursorEq : cursor = {v.cursor with limit := v.next.position} := by
        change Cursor.mk v.cursor.bytes v.span.start v.span.stop = _
        rw [wire.2.1]
        rfl
      have bounded : Zcash.Transaction.V6.ViewWireSpec cursor (v.replaceSource cursor)
          {cursor with position := cursor.limit} := by
        rw [cursorEq]
        exact wire.replace_source frame
      cases old with
      | v5 other _ _ _ _ _ _ source =>
        have five := (Zcash.Transaction.Supported.decodePrefix_view_iff cursor (.v5 other) _).mpr source.1
        have six := (Zcash.Transaction.Supported.decodePrefix_view_iff cursor (.v6 (v.replaceSource cursor)) _).mpr bounded
        cases Except.ok.inj (five.symm.trans six)
      | v6 other _ _ _ _ _ _ _ source =>
        have same := (Zcash.Transaction.V6.ViewWireSpec.unique bounded source.1).1
        subst other
        rfl
  · cases body

/-- A V5/V6 Output in the NU8 suffix is verified by the old mixed job, not
by replay as a historical block or by a V7 plan. -/
theorem oldOutputsAt {m q child build c w a trees mmr answers i v r b}
    (step : Transition m q child build c w answers a trees mmr)
    (hit : c.prepared.block.view.transactions[i]? = some (.old v.supported))
    (resolved : c.prepared.proposal.rows[i]? = some r) (body : r.frame.body = .old b)
    (active : 0 < (componentOf v).outputs.length) :
    ∃ row k e outputs, OldOutputsAt c.prepared w.plan answers.shielded i v r row k e m.shielded outputs := by
  have wire := MixedShielded.original_old_wire step.economic.ready.policy hit
  have present : (componentOf v).bindingSig.isSome = true := by
    cases v with
    | v5 v =>
      obtain ⟨cursor,start,stop,after,header,_,body⟩ := wire
      have front : Zcash.Transaction.V5.FrontWireSpec v.cursor v v.next := ⟨cursor,start,stop,after,header,body⟩
      obtain ⟨_,last,sw,_,_⟩ := front.sapling_source
      have nonempty : v.sapling.outputs ≠ [] := by simpa [componentOf,List.length_pos_iff] using active
      obtain ⟨_,_,_,afterOutputs,_,_,tail⟩ := sw
      have activeTail : Zcash.Pools.Sapling.WireV5.ActiveTailWireSpec afterOutputs v.sapling last := by
        cases ho : v.sapling.outputs with
        | nil => exact (nonempty ho).elim
        | cons =>
          cases hs : v.sapling.spends <;> rw [hs,ho] at tail <;> exact tail
      obtain ⟨_,_,_,_,_,_,_,auth⟩ := activeTail
      have bindingPresent {start : Cursor} (rows : Zcash.Pools.Sapling.WireV5.AuthorizationWireSpec
          v.sapling.spends.length v.sapling.outputs.length start v.sapling last) : v.sapling.bindingSig.isSome = true := by
        obtain ⟨_,_,_,_,_,_,_,_,_,_,binding,_⟩ := rows
        simp [binding]
      by_cases empty : v.sapling.spends = []
      · rw [ite_eq_left empty] at auth
        exact bindingPresent auth.2
      · rw [ite_eq_right empty] at auth
        obtain ⟨_,_,_,_,_,_,_,rows⟩ := auth
        exact bindingPresent rows
    | v6 v =>
      have nonempty : v.sapling.outputs ≠ [] := by simpa [componentOf,List.length_pos_iff] using active
      obtain ⟨_,_,_,binding⟩ := wire.sapling_active_balance_binding_present (Or.inr nonempty)
      simp [componentOf,binding]
  obtain ⟨previous,message,prev,common,scheduled⟩ := step.shielded.old i v r b hit resolved body
  obtain ⟨k,slot⟩ := List.mem_iff_getElem?.mp (MixedShielded.sapling_pool_present v present)
  let row : MixedShielded.OldRow := ⟨i,r,v,previous,message,MixedShielded.pools v⟩
  have atJob : (MixedShielded.jobs w.plan)[RedPallas.jobIndex w.plan i k]? = some (.old row .sapling) :=
    RedPallas.job_at scheduled (by simp [RedPallas.rowJobs,row,List.getElem?_map,slot])
  obtain ⟨e,atEvidence,assoc,accepted⟩ := step.shielded.ordered.at atJob
  have consumes := verifiedAt step.shielded.verified atJob atEvidence
  obtain ⟨outputs,rep,proofs⟩ := old_outputs_of_check assoc accepted consumes
  obtain ⟨br,r',_,_,atBlock,atR,_,_,ord,src,request,id,original,aligned,_⟩ := step.shielded.original i (.old v.supported) hit
  rw [resolved] at atR; cases atR
  have bound : RedPallas.ResolvedOccurrence c.prepared i (.old v.supported) r :=
    ⟨⟨br,atBlock,ord,src,id,original⟩,request,aligned⟩
  have origin : Coins.Original c.prepared.request.parameters ⟨i,(Block.Wire.Tx.old v.supported).source,.all⟩ r.frame := by
    simpa [Block.Resolver.occurrence,ord,src] using original
  exact ⟨row,k,e,outputs,⟨hit,resolved,bound,rfl,MixedShielded.previous_source prev,common,atJob,atEvidence,assoc,
    old_effects wire origin body,rep,proofs⟩⟩

/-- Select the old creator directly from the proposal's original frame
output, using the proof that the old dispatch decoded the same bytes. -/
theorem oldOutputsAtOriginal {m q child build c w a trees mmr answers i v r b} {j : Nat} {effect}
    (step : Transition m q child build c w answers a trees mmr)
    (hit : c.prepared.block.view.transactions[i]? = some (.old v.supported))
    (resolved : c.prepared.proposal.rows[i]? = some r) (body : r.frame.body = .old b)
    (output : (ProtocolPedersen.originalSaplingOutputs r.frame)[j]? = some effect) :
    ∃ row k e outputs, OldOutputsAt c.prepared w.plan answers.shielded i v r row k e m.shielded outputs ∧
      (componentOf v).outputs[j]? = some effect := by
  obtain ⟨br,r',_,_,_,atR,_,_,ord,src,_,_,original,_,_⟩ := step.shielded.original i (.old v.supported) hit
  rw [resolved] at atR; cases atR
  have origin : Coins.Original c.prepared.request.parameters ⟨i,(Block.Wire.Tx.old v.supported).source,.all⟩ r.frame := by
    simpa [Block.Resolver.occurrence,ord,src] using original
  have effects := old_effects (MixedShielded.original_old_wire step.economic.ready.policy hit) origin body
  rw [← effects] at output
  have bound := (List.getElem?_eq_some_iff.mp output).1
  obtain ⟨row,k,e,inputs,source⟩ := oldOutputsAt step hit resolved body (by omega)
  exact ⟨row,k,e,inputs,source,output⟩

/-- Extracted V5/V6 creator witnesses are indexed by this old job and its
actual receipt inventory. Successful binding extraction is not required. -/
def OldOutputExtraction (prim : MixedShielded.Primitives) (row : MixedShielded.OldRow)
    (es : List Receipt) (inputs : List OutputInputs)
    (extract : MixedShielded.OldRow → List Receipt → Option (List OutputWitness)) : Prop :=
  (∀ (j : Nat) (input : OutputInputs), inputs[j]? = some input → ∃ proof : Span,
    (componentOf row.view).outputProofs[j]? = some proof ∧
    (algorithms prim).outputProof outputKey input.instanceValues (proof.extract row.view.bytes)) →
  ∃ assignment, extract row es = some assignment ∧ Rows (OutputMeaning group Concrete.primitives) inputs assignment

theorem OldOutputsAt.extract {p plan es i v r row k e prim inputs extract}
    (h : OldOutputsAt p plan es i v r row k e prim inputs)
    (laws : OldOutputExtraction prim row e.receipts inputs extract) :
    ∃ assignment, extract row e.receipts = some assignment ∧ Rows (OutputMeaning group Concrete.primitives) inputs assignment := by
  apply laws
  intro j input atInput
  obtain ⟨effect,atEffect,_⟩ := h.representation.atIndex atInput
  obtain ⟨other,proof,receipt,atOther,atProof,_,_,_,_,accepted⟩ := h.proofAt j effect atEffect
  have same := Option.some.inj (atOther.symm.trans atInput)
  exact ⟨proof,by simpa only [h.view] using atProof,by simpa only [h.view,same] using accepted⟩

end Zcash.Experimental.NU8.Acceptance.SaplingInputs
