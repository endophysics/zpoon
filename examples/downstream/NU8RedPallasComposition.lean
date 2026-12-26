module

public import Zcash.Experimental.NU8.Acceptance.RedPallas

public section

namespace Downstream.NU8RedPallas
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

end Downstream.NU8RedPallas
