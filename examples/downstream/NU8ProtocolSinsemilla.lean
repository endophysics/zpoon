module

public import Zcash.Experimental.NU8.Acceptance.ProtocolSinsemillaAuthorization
public import Zcash.Experimental.NU8.Acceptance.ProtocolSinsemillaHistory
public import Zcash.Experimental.NU8.Acceptance.ProtocolSinsemillaProgress

public section

namespace Downstream.NU8ProtocolSinsemilla

open Zcash.Experimental.NU8.Acceptance ProtocolSinsemilla
open Zcash.Pools.Orchard.Statement
open Zcash.Validation.Historical

/-- At the installed scope there is no native tree-truth, table-agreement,
or empty-Action-root premise. The Sapling and other environment conditions
are unchanged; supplying an opaque snapshot does not establish fidelity. -/
theorem checked {m q b out} (prior : Fidelity (meaning m) q.before) (providers : Providers m q b)
    (ok : ProtocolSinsemilla.validateM b q = .ok out) :
    Source (meaning m) q out.after ∧ NoteTreeValidation.InitialRootAgreement (meaning m).sinsemilla :=
  ⟨(validateM_installed prior providers ok).source,initial_root m⟩

/-- The selected inventory supplies both invocations for an original
V7 Action and its binding, with the original enclosing scope and site. -/
theorem signaturePair (other : Primitives) {i tx row v s n j b x e} {k : Nat}
    {effect : Zcash.Pools.Orchard.WireV5.Action.View}
    (sites : RedPallas.ModernUses i tx row v s n j b x) (ran : RedPallas.Executed n j e x)
    (selected : b.source.body.effects.actions[k]? = some effect) :
    ∃ action record, b.actions[k]? = some action ∧ b.source.body.auth.actionSigs[k]? = some record ∧
      RedPallas.SiteMessage i row v s action.auth ∧ RedPallas.SiteMessage i row v s b.binding ∧
      Zcash.Primitives.RedPallas.ProtocolValid (primitives other) .spendAuth effect.rk.toWireBytes
        action.auth.message.val (record.signature.extract tx.cursor.bytes) ∧
      Zcash.Primitives.RedPallas.ProtocolValid (primitives other) .binding x.derived.toWireBytes
        b.binding.message.val (b.source.body.auth.binding.signature.extract tx.cursor.bytes) := by
  obtain ⟨action,record,atAction,_,atSig,_,_,ctx,_,spend⟩ := sites.actionAt selected
  obtain ⟨_,_,bindCtx,_,binding⟩ := sites.bindingAt
  exact ⟨action,record,atAction,atSig,ctx,bindCtx,
    (executed_at_protocol other ran spend).2,(executed_at_protocol other ran binding).2⟩

end Downstream.NU8ProtocolSinsemilla
