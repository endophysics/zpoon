module

public import Zcash.Experimental.NU8.Acceptance.ProtocolSinsemillaProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla

open Zcash.Primitives Zcash.Pools.Orchard
open Zcash.Experimental.NU8.Authorization.Shielded (job)
open RedPallas (ModernSource ModernUses operation operations jobIndex MixedJob)

/-- Read from an original V7 occurrence in the actually installed block.
`ModernUses` retains every Action index, original signature bytes and full
site context, including the binding; each is proved against the role's base. -/
theorem installed_v7 {m q child} (h : Installed m q child) (other : Statement.Primitives) :
    ∃ build c w r a trees mmr, Transition (meaning m) q child build c w r a trees mmr ∧
      ∀ i tx, c.prepared.block.view.transactions[i]? = some (.v7 tx) →
        ∃ row v roots s bs, c.prepared.proposal.rows[i]? = some row ∧ row.frame.body = .modern v roots ∧
          ModernSource c.prepared w.plan i tx row v s bs ∧
          ∀ k b, bs[k]? = some (.protocol b) →
            let n := jobIndex w.plan i k
            let j : MixedJob := .modern (job c.prepared.request.parent.economics.cut s (.protocol b))
            ∃ e x, r.shielded[n]? = some e ∧ (MixedShielded.jobs w.plan)[n]? = some j ∧
              ModernUses i tx row v s n j b x ∧
              (∃ points : List Statement.Point,
                MixedShielded.ActionCommitments (b.source.body.effects.actions.map (·.cv)) points ∧
                (Pallas.bindingKey points b.source.owner.balance).representation = x.derived ∧
                Pallas.toSW (Pallas.bindingKey points b.source.owner.balance) = (points.map Pallas.toSW).sum -
                  b.source.owner.balance • Pallas.toSW ((primitives other).groupHash "z.cash:Orchard-cv" "v")) ∧
              ∀ (l : Nat) op, (operations n j x.calls)[l]? = some op →
                (RedPallas.checkJob n j e).observations[l]? = some ⟨op,true,true⟩ ∧
                Zcash.Primitives.RedPallas.ProtocolValid (primitives other) op.role
                  op.key.toWireBytes op.message.val op.signature := by
  obtain ⟨build,c,w,r,a,trees,mmr,step,inventory⟩ := h.authorization
  refine ⟨build,c,w,r,a,trees,mmr,step,?_⟩
  intro i tx hit
  obtain ⟨row,v,roots,s,bs,atRow,body,src,all⟩ := inventory i tx hit
  refine ⟨row,v,roots,s,bs,atRow,body,src,?_⟩
  intro k b slot
  obtain ⟨e,x,atEvidence,atJob,uses,ran⟩ := all k b slot
  exact ⟨e,x,atEvidence,atJob,uses,fold_protocol other uses.fold,fun _ _ => executed_at_protocol other ran⟩

/-- Read the old-format bundle at its original transaction and typed resolved
row. The historical common message is confined to this format and the original
action/binding byte inventory is not filtered by balance or output flags. -/
theorem installed_old {m q child} (h : Installed m q child) (other : Statement.Primitives) :
    ∃ build c w r a trees mmr, Transition (meaning m) q child build c w r a trees mmr ∧
      ∀ i (v : MixedShielded.OldView) row body,
        c.prepared.block.view.transactions[i]? = some (.old v.supported) →
        c.prepared.proposal.rows[i]? = some row → row.frame.body = .old body →
        ∀ ironwood : Bool,
          (∃ component tail, v.region (RedPallas.historicalPool ironwood) = some component ∧ component.tail = some tail) →
          ∃ outputs message k e x component tail,
            let n := jobIndex w.plan i k
            let old : MixedShielded.OldRow := ⟨i,row,v,outputs,message,MixedShielded.pools v⟩
            let j : MixedJob := .old old (RedPallas.oldActionPool ironwood)
            RedPallas.ResolvedOccurrence c.prepared i (.old v.supported) row ∧
            MixedShielded.LegacyPrevious row.spent outputs ∧ v.CommonMessage Blake2b256.Model.hash outputs message ∧
            (MixedShielded.jobs w.plan)[n]? = some j ∧ r.shielded[n]? = some e ∧
            RedPallas.OldInventory n old ironwood x component tail ∧
            ∀ (l : Nat) op, (operations n j x.calls)[l]? = some op →
              (RedPallas.checkJob n j e).observations[l]? = some ⟨op,true,true⟩ ∧
              Zcash.Primitives.RedPallas.ProtocolValid (primitives other) op.role
                op.key.toWireBytes op.message.val op.signature := by
  obtain ⟨build,c,w,r,a,trees,mmr,step,planned,passed,_⟩ := h
  refine ⟨build,c,w,r,a,trees,mmr,step,?_⟩
  intro i v row body hit resolved format ironwood present
  obtain ⟨outputs,message,k,e,x,component,tail,source,previous,common,_,_,atJob,atEvidence,matched,inventory⟩ :=
    RedPallas.original_old_pool_inventory step.transparent.prepared planned hit resolved format ironwood present
      (RedPallas.matched passed)
  exact ⟨outputs,message,k,e,x,component,tail,source,previous,common,atJob,atEvidence,inventory,
    fun _ _ => executed_at_protocol other (RedPallas.executed_at passed atJob atEvidence matched)⟩

end Zcash.Experimental.NU8.Acceptance.ProtocolSinsemilla
