module

public import Zcash.Experimental.NU8.Acceptance.RedPallas

public section

namespace Downstream.NU8RedPallas
open Zcash.Experimental.NU8.Acceptance (Transition)
open Zcash.Experimental.NU8.Acceptance.RedPallas

/-- Read the invocation for one original effect and the separate binding
invocation for its pool. No additional public key or digest is supplied. -/
theorem readback {i tx r v s n j b x e} {k : Nat} {effect : Zcash.Pools.Orchard.WireV5.Action.View}
    (sites : ModernUses i tx r v s n j b x) (ran : Executed n j e x)
    (selected : b.source.body.effects.actions[k]? = some effect) :
    ∃ a record, b.actions[k]? = some a ∧ b.source.body.auth.actionSigs[k]? = some record ∧
      SiteMessage i r v s a.auth ∧ SiteMessage i r v s b.binding ∧
      Zcash.Primitives.RedPallas.Valid .spendAuth effect.rk.toWireBytes a.auth.message.val
        (record.signature.extract tx.cursor.bytes) ∧
      Zcash.Primitives.RedPallas.Valid .binding x.derived.toWireBytes b.binding.message.val
        (b.source.body.auth.binding.signature.extract tx.cursor.bytes) := by
  obtain ⟨a,record,action,_,sig,_,_,ctx,_,spend⟩ := sites.actionAt selected
  obtain ⟨_,_,bindCtx,_,binding⟩ := sites.bindingAt
  exact ⟨a,record,action,sig,ctx,bindCtx,(ran.at spend).2,(ran.at binding).2⟩

/-- Each V7 transaction of the installed transition has its resolved row;
the shielded inventory is not a caller-selected subset of its signatures. -/
theorem installedRows {m q child} (h : Installed m q child) :
    ∃ build c w r a trees mmr, Transition (meaning m) q child build c w r a trees mmr ∧
      ∀ i tx, c.prepared.block.view.transactions[i]? = some (.v7 tx) →
        ∃ row v roots s bs, c.prepared.proposal.rows[i]? = some row ∧
          row.frame.body = .modern v roots ∧ ModernSource c.prepared w.plan i tx row v s bs := by
  obtain ⟨build,c,w,r,a,trees,mmr,transition,rows⟩ := h.authorization
  refine ⟨build,c,w,r,a,trees,mmr,transition,?_⟩
  intro i tx hit
  obtain ⟨row,v,roots,s,bs,atRow,body,source,_⟩ := rows i tx hit
  exact ⟨row,v,roots,s,bs,atRow,body,source⟩

end Downstream.NU8RedPallas
