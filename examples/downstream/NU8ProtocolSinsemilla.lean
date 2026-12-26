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

/-- Starting with the actual installed block, read an original Action and
its matching binding at their original sites. No supplied execution witness,
key interpretation, fixed-base agreement or digest association is needed. -/
theorem signaturePair {m q child} (installed : ProtocolSinsemilla.Installed m q child) (other : Primitives) :
    ∃ build c w r a trees mmr, Transition (meaning m) q child build c w r a trees mmr ∧
      ∀ i tx, c.prepared.block.view.transactions[i]? = some (.v7 tx) →
        ∃ row v roots s bs, c.prepared.proposal.rows[i]? = some row ∧ row.frame.body = .modern v roots ∧
          RedPallas.ModernSource c.prepared w.plan i tx row v s bs ∧
          ∀ (k : Nat) (b : Authorization.Shielded.ActionPlan),
            bs[k]? = some (Authorization.Shielded.Bundle.protocol b) →
            ∃ (x : Zcash.Experimental.NU8.Acceptance.Pallas.Expected),
              ∀ (l : Nat) (effect : Zcash.Pools.Orchard.WireV5.Action.View),
              b.source.body.effects.actions[l]? = some effect →
              ∃ action record, b.actions[l]? = some action ∧ b.source.body.auth.actionSigs[l]? = some record ∧
                RedPallas.SiteMessage i row v s action.auth ∧ RedPallas.SiteMessage i row v s b.binding ∧
                Zcash.Primitives.RedPallas.ProtocolValid (primitives other) .spendAuth effect.rk.toWireBytes
                  action.auth.message.val (record.signature.extract tx.cursor.bytes) ∧
                Zcash.Primitives.RedPallas.ProtocolValid (primitives other) .binding x.derived.toWireBytes
                  b.binding.message.val (b.source.body.auth.binding.signature.extract tx.cursor.bytes) := by
  obtain ⟨build,c,w,r,a,trees,mmr,step,inventory⟩ := installed_v7 installed other
  refine ⟨build,c,w,r,a,trees,mmr,step,?_⟩
  intro i tx hit
  obtain ⟨row,v,roots,s,bs,atRow,body,source,bundles⟩ := inventory i tx hit
  refine ⟨row,v,roots,s,bs,atRow,body,source,?_⟩
  intro k b slot
  obtain ⟨_,x,_,_,sites,_,accepted⟩ := bundles k b slot
  refine ⟨x,?_⟩
  intro l effect selected
  obtain ⟨action,record,atAction,_,atSig,_,_,ctx,_,spend⟩ := sites.actionAt selected
  obtain ⟨_,_,bindCtx,_,binding⟩ := sites.bindingAt
  exact ⟨action,record,atAction,atSig,ctx,bindCtx,(accepted _ _ spend).2,(accepted _ _ binding).2⟩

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
