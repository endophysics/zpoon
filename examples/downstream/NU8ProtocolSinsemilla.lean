module

public import Zcash.Experimental.NU8.Acceptance.ProtocolSinsemillaAuthorization
public import Zcash.Experimental.NU8.Acceptance.ProtocolSinsemillaHistory
public import Zcash.Experimental.NU8.Acceptance.ProtocolSinsemillaProgress

public section

namespace Downstream.NU8ProtocolSinsemilla

open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance ProtocolSinsemilla
open Zcash.Primitives.Historical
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

/-- Use the actual greatest-work publication with both whole Action appends
disabled as semantic premises. A genuine successful compared receipt makes
the stronger provider claim impossible, but not the checked publication. -/
theorem publicationConsumer {m pr root} {s : Selection.Book} {key : Selection.Ticket}
    (old : Nat → Zcash.Chain.Historical.Branch.Controller → Zcash.Chain.Historical.Branch.Candidate →
      Zcash.Chain.Historical.Branch.Backend Id)
    (new : Nat → Scope → Backend Id) (a : Authority m pr root)
    (oldProviders : ∀ session, HistoricalProviders m (old session))
    (newProviders : ∀ session q, Providers m q (new session q))
    (registry : Selection.Registry.Sound (validators old new) (Selection.primitives (meaning m)) root s)
    (current : Selection.Valid (validators old new) root s.current.session s.current.active)
    (residual : ∀ u ∈ Selection.eligible s, Residual pr root u.path.image)
    (ok : (Selection.publishM (validators old new) s key).status = .published)
    (fresh : Residual pr root (Selection.publishM (validators old new) s key).book.current.active.image)
    {edge : Zcash.Chain.Historical.Branch.Edge}
    (present : edge ∈ (Selection.publishM (validators old new) s key).book.current.active.image.past.records.take
      ((Selection.publishM (validators old new) s key).book.current.active.image.past.records.length - root.records.length))
    (job : Job) (receipt : Receipt) (wanted : job ∈ edge.result.prepared.jobs)
    (provided : receipt ∈ edge.result.receipts) (success : SuccessfulNativeReceipt job receipt)
    (kind : job.kind = .orchardAppend ∨ job.kind = .ironwoodAppend) :
    let next := (Selection.publishM (validators old new) s key).book.current.active.image
    Across m (withoutActionAppends pr) root next ∧
      EdgeResidual (withoutActionAppends pr) edge ∧
        ¬ Zcash.Chain.Historical.Branch.SourceResidual (withoutActionAppends pr) edge := by
  obtain ⟨⟨_,_,_,_,_,_,published,_⟩,impossible⟩ :=
    publication_without_action_appends old new a oldProviders newProviders registry current residual ok fresh
  exact ⟨published,(fresh edge present).withoutActionAppends,
    fun full => impossible _ job receipt kind (full.2 job receipt wanted provided success)⟩

end Downstream.NU8ProtocolSinsemilla
