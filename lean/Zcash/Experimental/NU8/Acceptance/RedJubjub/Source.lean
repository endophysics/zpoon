module

public import Zcash.Experimental.NU8.Acceptance.RedJubjub.Validation
public import Zcash.Experimental.NU8.Acceptance.RedPallas.Source
import all Zcash.Experimental.NU8.Acceptance.RedJubjub.Plan

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.RedJubjub

open Authorization.Shielded (Bundle job SaplingPlan Spend Output SignedSite Receipt)
open Zcash.Transaction.Digest.V7 (Joined Computed)
open Zcash.Pools.Sapling.Statement

private theorem prepare_modern {j : Authorization.Shielded.Job} {b : SaplingPlan} {w} {x : Inputs w}
    (owned : j.bundle = .sapling b) (h : prepare (.modern j) = .ok (some ⟨w,x⟩)) : w = modernWire b := by
  cases s : supported b
  · simp [prepare,wire,owned,s,bind,Except.bind] at h
  · cases hread : (modernWire b).decode with
    | error f => simp [prepare,wire,owned,s,hread,bind,Except.bind] at h
    | ok inputs =>
      have same : (⟨modernWire b,inputs⟩ : Sigma Inputs) = ⟨w,x⟩ := by
        simpa [prepare,wire,owned,s,hread,bind,pure,Except.bind,Except.pure] using h
      exact (congrArg Sigma.fst same).symm

/-- The signed value entering the local binding fold is the physical
accounting delta, including an absent delta for a present zero-balance bundle. -/
theorem modern_balance {p plan i tx r v s bs owner}
    (src : RedPallas.ModernSource p plan i tx r v s bs)
    (present : v.shielded.sapling = some owner) :
    owner.owner.balance = Fees.delta v.envelope 2 ∧ SignedBalance owner.owner.balance := by
  obtain ⟨_,_,bound⟩ := src.bound
  have whole := bound.computation.ready.original
  rw [bound.view] at whole
  have h := whole.shielded.sapling
  rw [present, Zcash.Transaction.V7.Shielded.SelectionSpec] at h
  have hOwner : owner.owner.Original v.envelope 2 := whole.shieldedEnvelope ▸ h.1
  have delta := hOwner.2.2.2.2
  have balance : owner.owner.balance = Fees.delta v.envelope 2 := by
    simp only [Zcash.Transaction.V7.Shielded.Owner.balance,Zcash.Transaction.V7.Shielded.Owner.physical,
      Fees.delta,Zcash.Transaction.V7.Envelope.Join.deltaValue]
    rw [delta]
    cases owner.owner.delta <;> rfl
  refine ⟨balance,?_⟩
  rw [balance]
  obtain ⟨_,wire,_⟩ := whole.envelope
  cases found : Zcash.Transaction.V7.Envelope.lookup v.envelope.deltas 2 with
  | none =>
    rw [Fees.delta,v.envelope.join_delta_absent _ found]
    unfold SignedBalance
    decide
  | some loc =>
    have read := (wire.delta_lookup_source found).1
    change SignedBalance ((v.envelope.join 2).deltaValue)
    rw [Zcash.Transaction.V7.Envelope.View.join,found]
    change SignedBalance loc.2.item.body
    rw [read]
    exact Zcash.Encoding.Fields.signedI64Value_in_range _ _

/-- The selected Sapling bundle has a physical slot in the complete modern
inventory. Its signature contexts belong to the same original/resolved row. -/
theorem original_modern_inventory {sha q p plan i tx r v roots owner es}
    (source : Policy.PreparedFrom sha q p) (prepared : MixedShielded.prepare p = .ok plan)
    (hit : p.block.view.transactions[i]? = some (.v7 tx))
    (resolved : p.proposal.rows[i]? = some r) (body : r.frame.body = .modern v roots)
    (present : v.shielded.sapling = some owner)
    (covered : MixedShielded.Covered (MixedShielded.jobs plan) es)
    (passed : (inspect plan es).result = .ok ()) :
    ∃ (s : Computed) (bs : List Bundle) (k : Nat) (b : SaplingPlan) (e : MixedShielded.Evidence)
      (x : Inputs (modernWire b)),
      RedPallas.ModernSource p plan i tx r v s bs ∧ bs[k]? = some (.sapling b) ∧ b.source = owner ∧
      (let n := RedPallas.jobIndex plan i k
       let j := MixedShielded.Job.modern (job p.request.parent.economics.cut s (.sapling b))
       (MixedShielded.jobs plan)[n]? = some j ∧ es[n]? = some e ∧ CheckedInputs n j e x) ∧
      (∀ (n : Nat) (sp : Spend), b.spends[n]? = some sp → RedPallas.SiteMessage i r v s sp.auth) ∧
      RedPallas.SiteMessage i r v s b.binding := by
  obtain ⟨s,bs,src⟩ := RedPallas.original_modern_source source prepared hit resolved body
  have listed : Authorization.Shielded.Required.sapling owner ∈ Authorization.Shielded.required v := by
    simp [Authorization.Shielded.required,present]
  rw [← src.inventory.owners] at listed
  obtain ⟨b,mem,owned⟩ := List.mem_map.mp listed
  cases b with
  | protocol a => contradiction
  | sapling b =>
    have ownerEq : b.source = owner := by simpa [Bundle.required] using owned
    obtain ⟨k,slot⟩ := List.mem_iff_getElem?.mp mem
    let j := job p.request.parent.economics.cut s (.sapling b)
    have atJob := src.jobAt slot
    obtain ⟨e,atEvidence,_,_⟩ := covered.at atJob
    have bound := inspect_at passed atJob atEvidence
    obtain ⟨w,x,h,checked⟩ := bound.sapling (show (MixedShielded.Job.modern j).pool = .sapling from rfl)
    have wireEq := prepare_modern (j := j) rfl h
    subst w
    refine ⟨s,bs,k,b,e,x,src,slot,ownerEq,⟨atJob,atEvidence,checked⟩,?_,?_⟩
    · intro n sp atSpend
      have before := (List.getElem?_eq_some_iff.mp atSpend).1
      apply src.messageAt slot
      unfold Bundle.signed
      rw [List.getElem?_append_left (by simpa using before),List.getElem?_map,atSpend]
      rfl
    · apply src.messageAt (n := b.spends.length) slot
      unfold Bundle.signed
      rw [List.getElem?_append_right (by simp)]
      simp

private theorem prepare_old {row : MixedShielded.OldRow} {w} {x : Inputs w}
    (h : prepare (.old row .sapling) = .ok (some ⟨w,x⟩)) : oldWire row = some w := by
  cases raw : oldWire row with
  | none => simp [prepare,wire,raw,bind,Except.bind] at h
  | some rawWire =>
    cases hread : rawWire.decode with
    | error f => simp [prepare,wire,raw,hread,bind,Except.bind] at h
    | ok inputs =>
      have same : (⟨rawWire,inputs⟩ : Sigma Inputs) = ⟨w,x⟩ := by
        simpa [prepare,wire,raw,hread,bind,pure,Except.bind,Except.pure] using h
      exact congrArg some (congrArg Sigma.fst same)

/-- V5/V6 have the same decoded plan and indexed local coverage but keep
both the older wire grammar and its one source-derived common message. -/
theorem original_old_inventory {sha q p plan i v r b es}
    (source : Policy.PreparedFrom sha q p) (prepared : MixedShielded.prepare p = .ok plan)
    (hit : p.block.view.transactions[i]? = some (.old v.supported))
    (resolved : p.proposal.rows[i]? = some r) (body : r.frame.body = .old b)
    (present : (Zcash.Validation.Historical.SaplingAuthorization.componentOf v).bindingSig.isSome = true)
    (covered : MixedShielded.Covered (MixedShielded.jobs plan) es)
    (passed : (inspect plan es).result = .ok ()) :
    ∃ previous message k e w, ∃ x : Inputs w,
      let row : MixedShielded.OldRow := ⟨i,r,v,previous,message,MixedShielded.pools v⟩
      let n := RedPallas.jobIndex plan i k
      RedPallas.ResolvedOccurrence p i (.old v.supported) r ∧
      MixedShielded.LegacyPrevious r.spent previous ∧
      v.CommonMessage Zcash.Primitives.Blake2b256.Model.hash previous message ∧
      (MixedShielded.jobs plan)[n]? = some (.old row .sapling) ∧ es[n]? = some e ∧
      oldWire row = some w ∧ CheckedInputs n (.old row .sapling) e x := by
  obtain ⟨previous,message,coins,common,scheduled⟩ :=
    MixedShielded.original_old_vector source prepared hit resolved body
  obtain ⟨k,slot⟩ := List.mem_iff_getElem?.mp (MixedShielded.sapling_pool_present v present)
  let row : MixedShielded.OldRow := ⟨i,r,v,previous,message,MixedShielded.pools v⟩
  have atJob : (MixedShielded.jobs plan)[RedPallas.jobIndex plan i k]? = some (.old row .sapling) :=
    RedPallas.job_at scheduled (by simp [RedPallas.rowJobs,row,List.getElem?_map,slot])
  obtain ⟨e,atEvidence,_,_⟩ := covered.at atJob
  have exactJob := inspect_at passed atJob atEvidence
  obtain ⟨w,x,built,checked⟩ := exactJob.sapling rfl
  exact ⟨previous,message,k,e,w,x,RedPallas.resolved_occurrence source prepared hit resolved,
    coins,common,atJob,atEvidence,prepare_old built,checked⟩

/-- Installed readback retains the actual resolved proposal, source transition,
and locally verified inventory at the exact same receipt and source job index. -/
theorem Installed.inventory {m q child} (h : Installed m q child) :
    ∃ build c w r a trees mmr, Transition (meaning m) q child build c w r a trees mmr ∧
      Economics.PreparedFrom m.sha q c ∧ MixedShielded.prepare c.prepared = .ok w.plan ∧
      ∀ i j e, (MixedShielded.jobs w.plan)[i]? = some j → r.shielded[i]? = some e → Checked i j e := by
  obtain ⟨build,c,w,r,a,trees,mmr,transition,original,plan,checked,_⟩ := h
  exact ⟨build,c,w,r,a,trees,mmr,transition,original,plan,fun _ _ _ a b => inspect_at checked a b⟩

end Zcash.Experimental.NU8.Acceptance.RedJubjub
