module

public import Zcash.Experimental.NU8.Acceptance.RedPallas.Validation
public import Zcash.Experimental.NU8.Acceptance.RedPallas.Source

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.RedPallas
open MixedShielded (jobs)
open Authorization.Shielded (job)

/-- Readback at a mixed job position. The local plan actually used is recovered
from the source preparation; the provider supplies neither the plan nor a
signature-meaning hypothesis. -/
theorem matched {plan es} (ok : (inspect plan es).result = .ok ()) (n : Nat) (j : MixedJob)
    (hit : (jobs plan)[n]? = some j) (action : j.pool ≠ .sapling) :
    ∃ e x, es[n]? = some e ∧ Matched j e x := by
  obtain ⟨e,reply,checked⟩ := checked_at ok hit
  obtain ⟨_,_,x,_,key,calls,_⟩ := checked.expected action
  exact ⟨e,x,reply,checked.associated,calls,key,checked.fold⟩

structure Executed (n : Nat) (j : MixedJob) (e : MixedShielded.Evidence) (x : Pallas.Expected) : Prop where
  source : Matched j e x
  trace : (checkJob n j e).observations = (operations n j x.calls).map positive
  valid : ∀ op ∈ operations n j x.calls, op.Valid

theorem executed_at {plan es n j e x} (ok : (inspect plan es).result = .ok ())
    (jobAt : (jobs plan)[n]? = some j) (replyAt : es[n]? = some e) (src : Matched j e x) :
    Executed n j e x := by
  obtain ⟨e',atE,h⟩ := checked_at ok jobAt
  rw [replyAt] at atE; cases atE
  exact ⟨src,by rw [← src.calls]; exact h.trace,by rw [← src.calls]; exact h.valid⟩

theorem Executed.at {n j e x} {k : Nat} {op : Operation} (ran : Executed n j e x)
    (selected : (operations n j x.calls)[k]? = some op) :
    (checkJob n j e).observations[k]? = some ⟨op,true,true⟩ ∧ op.Valid := by
  refine ⟨?_,ran.valid _ (List.mem_of_getElem? selected)⟩
  simp [ran.trace,List.getElem?_map,selected,positive]

/-- For each original present pool the exact job, Action sites, binding and
concrete fold are recovered at the computed schedule index. The signature
list is exhaustive by `ModernUses.ordinals`; `ModernSource.absent` rules out
an extra bundle for any absent pool. -/
theorem verified_pool {sha q p plan i tx r v roots pool owner es}
    (source : Policy.PreparedFrom sha q p) (prepared : MixedShielded.prepare p = .ok plan)
    (hit : p.block.view.transactions[i]? = some (.v7 tx))
    (resolved : p.proposal.rows[i]? = some r) (body : r.frame.body = .modern v roots)
    (present : v.shielded.protocol pool = some owner) (ok : (inspect plan es).result = .ok ()) :
    ∃ s bs k a e x, ModernSource p plan i tx r v s bs ∧ bs[k]? = some (.protocol a) ∧
      a.pool = pool ∧ a.source = owner ∧
      let j : MixedJob := .modern (job p.request.parent.economics.cut s (.protocol a))
      (jobs plan)[jobIndex plan i k]? = some j ∧ es[jobIndex plan i k]? = some e ∧
      ModernUses i tx r v s (jobIndex plan i k) j a x ∧ Executed (jobIndex plan i k) j e x := by
  obtain ⟨s,bs,k,a,e,x,src,slot,poolAt,ownerAt,jobAt,replyAt,bound,uses⟩ :=
    original_modern_pool_inventory source prepared hit resolved body present (matched ok)
  exact ⟨s,bs,k,a,e,x,src,slot,poolAt,ownerAt,jobAt,replyAt,uses,executed_at ok jobAt replyAt bound⟩

/-- In particular V7 verification cannot be established by passing a filtered
list of signing sites. Start with a transaction in the installed block. -/
theorem Installed.authorization {m q child} (installed : Installed m q child) :
    ∃ build c w r a trees mmr, Transition (meaning m) q child build c w r a trees mmr ∧
      ∀ i tx, c.prepared.block.view.transactions[i]? = some (.v7 tx) →
        ∃ row v roots s bs, c.prepared.proposal.rows[i]? = some row ∧ row.frame.body = .modern v roots ∧
          ModernSource c.prepared w.plan i tx row v s bs ∧
          ∀ k b, bs[k]? = some (.protocol b) →
            let n := jobIndex w.plan i k
            let j : MixedJob := .modern (job c.prepared.request.parent.economics.cut s (.protocol b))
            ∃ e x, r.shielded[n]? = some e ∧ (jobs w.plan)[n]? = some j ∧
              ModernUses i tx row v s n j b x ∧ Executed n j e x := by
  obtain ⟨build,c,w,r,a,trees,mmr,transition,planned,passed,_⟩ := installed
  refine ⟨build,c,w,r,a,trees,mmr,transition,?_⟩
  intro i tx hit
  obtain ⟨row,v,roots,s,bs,atRow,body,src⟩ :=
    prepared_modern_source transition.transparent.prepared planned hit
  refine ⟨row,v,roots,s,bs,atRow,body,src,?_⟩
  intro k b slot
  have atJob := src.jobAt slot
  have action : (MixedShielded.Job.modern (job c.prepared.request.parent.economics.cut s (.protocol b))).pool ≠ .sapling := by
    cases hp : b.pool <;> simp [MixedShielded.Job.pool,job,hp]
  obtain ⟨e,x,atE,bound⟩ := matched passed _ _ atJob action
  exact ⟨e,x,atE,atJob,src.local_inventory_at slot bound,executed_at passed atJob atE bound⟩

end Zcash.Experimental.NU8.Acceptance.RedPallas
