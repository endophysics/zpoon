import Zcash.Experimental.NU8.Acceptance.Lifecycle

open Zcash.Experimental.NU8.Acceptance Zcash.Experimental.NU8.Acceptance.Lifecycle
open Zcash.Experimental.NU8.Authorization.Shielded.Ironwood
open Zcash.Pools.Orchard.Statement Zcash.Pools.Orchard
open Zcash.Primitives Zcash.Primitives.Ironwood Zcash.Primitives.Ironwood.Deployment

/-- An external client can use the proof branch without providing any
compatibility axiom for the realized Action operations. -/
theorem concreteOriginal {m p plan es u} {use : AcceptedUse m p plan es u}
    {actIndex effect action row witness other}
    (site : RowAt use actIndex effect action row)
    (relation : ActionRelation Pallas.group (Nullifier.primitives other) .postNu63 row witness) :
    (nullifierSite u.ordinal actIndex effect).field.span.extract u.tx.cursor.bytes = (concreteKey witness).toWireBytes :=
  site.concreteBytes relation

/-- In particular, the handle remains stale even for the identical edge. -/
theorem oldHandleCannotReapply {before after : Zcash.Experimental.NU8.Selection.Book}
    (fresh : before.current.generation < after.current.generation) (edge : RetainedCore.Edge) :
    RetainedCore.applicable (handleController after) edge
      (RetainedCore.handle (handleController before) edge) = false := retiredHandle fresh

open Zcash.Experimental.NU8
open Zcash.Pools.Orchard.Statement.Ironwood

/-- Select even a non-tip published Action. Neither a detached `Installed`
certificate nor an independent second validation equation is an input. -/
theorem publishedAction {m pr root} {s : Selection.Book} {key : Selection.Ticket}
    (historical : Nat → Zcash.Chain.Historical.Branch.Controller → Zcash.Chain.Historical.Branch.Candidate →
      Zcash.Chain.Historical.Branch.Backend Id)
    (modern : Nat → Scope → Backend Id) (a : ProtocolSinsemilla.Authority m pr root)
    (oldProviders : ∀ session, ProtocolSinsemilla.HistoricalProviders m (historical session))
    (newProviders : ∀ session q, ProtocolSinsemilla.Providers m q (modern session q))
    (registry : Selection.Registry.Sound (ProtocolSinsemilla.validators historical modern)
      (Selection.primitives (ProtocolSinsemilla.meaning m)) root s)
    (current : Selection.Valid (ProtocolSinsemilla.validators historical modern) root s.current.session s.current.active)
    (residual : ∀ u ∈ Selection.eligible s, ProtocolSinsemilla.Residual pr root u.path.image)
    (ok : (Selection.publishM (ProtocolSinsemilla.validators historical modern) s key).status = .published)
    (fresh : ProtocolSinsemilla.Residual pr root
      (Selection.publishM (ProtocolSinsemilla.validators historical modern) s key).book.current.active.image) :
    let published := (Selection.publishM (ProtocolSinsemilla.validators historical modern) s key).book.current.active.image
    ∀ n : Nat, ∀ edge, published.recent[n]? = some edge →
    let q := scope edge.before.view edge.issued edge.source
    ∃ recent build c work replies authorized trees mmr,
      ∃ prior : Parent (ProtocolSinsemilla.meaning m) published.past recent q.before,
      ∃ step : Transition (ProtocolSinsemilla.meaning m) q edge.checked.after build c work replies authorized trees mmr,
      ∀ (i : Nat) tx resolved view roots pool source (j : Nat) effect,
        c.prepared.block.view.transactions[i]? = some (.v7 tx) →
        c.prepared.proposal.rows[i]? = some resolved → resolved.frame.body = .modern view roots →
        view.shielded.protocol pool = some source → source.body.effects.actions[j]? = some effect →
        ∃ u, u.ordinal = i ∧ u.resolved = resolved ∧ u.action.pool = pool ∧
        ∃ use : AcceptedUse (ProtocolSinsemilla.meaning m) c.prepared work.plan replies.shielded u,
        ∃ action row, ScopeAt prior step use j effect action row ∧
        ∀ (f : Family use.input) (other : Primitives), use.input.check use.supported postNu63 = true →
          Matches use.supported f →
          (∃ ws, Extracted use.input f (Nullifier.primitives other) ws ∧
            ∃ w, ws[j]? = some w ∧
              (nullifierSite u.ordinal j effect).field.span.extract u.tx.cursor.bytes = (concreteKey w).toWireBytes ∧
              Insertion (historicalPool u.action.pool) q.before edge.checked.after
                (keys (historicalPool u.action.pool) (Zcash.Chain.Historical.Branch.occurrences published.past) recent)
                work.effects.rows (candidateIndex (historicalPool u.action.pool) work.effects.rows i j) (concreteKey w)) ∨
            Zcash.Primitives.Ironwood.Deployment.Failure f := by
  intro published n edge found q
  obtain ⟨installed,recent,prior,_⟩ := publishedInstalled historical modern a oldProviders newProviders
    registry current residual ok fresh n edge found
  obtain ⟨build,c,work,replies,authorized,trees,mmr,step,_,choose⟩ := select installed prior
  refine ⟨recent,build,c,work,replies,authorized,trees,mmr,prior,step,?_⟩
  intro i tx resolved view roots pool source j effect atTx atRow body atPool atAction
  obtain ⟨u,ord,_,owner,_,_,hp,_,use,action,row,selected⟩ :=
    choose i tx resolved view roots pool source j effect atTx atRow body atPool atAction
  refine ⟨u,ord,owner,hp,use,action,row,selected,?_⟩
  intro f other passed linked
  rcases consume (other := other) selected passed linked with ⟨ws,extracted,w,hit,_,bytes,inserted,_⟩ | failure
  · exact .inl ⟨ws,extracted,w,hit,bytes,by rw [← ord]; exact inserted⟩
  · exact .inr failure

/-- Old-format Ironwood in a modern block is not a V7 transaction. Its actual
old-job signature and ordered creator relation remain available. -/
theorem oldSuffixIronwood {e : Acceptance.Occurrence} {index site i j effect resolved m build c work replies auth trees mmr}
    {v : MixedShielded.OldView} {body : Fees.LegacyBody} {component tail spendInput w other}
    (creation : CreationRow .ironwood e index site i j effect resolved)
    (step : Transition (ProtocolSinsemilla.meaning m) e.request e.child build c work replies auth trees mmr)
    (original : e.rows = c.prepared.proposal.rows)
    (planned : MixedShielded.prepare c.prepared = .ok work.plan)
    (checked : (RedPallas.inspect work.plan replies.shielded).result = .ok ())
    (wire : c.prepared.block.view.transactions[i]? = some (.old v.supported))
    (oldBody : resolved.frame.body = .old body)
    (region : v.region .ironwood = some component) (atTail : component.tail = some tail)
    (atAction : component.actions[j]? = some effect)
    (oldLeaf : site.field.value = encodeBase w.cmOld.extract)
    (spender : ActionRelation Pallas.group (Nullifier.primitives other) .postNu63 spendInput w) :
    ∃ rows sig, tail.actionSigs[j]? = some sig ∧ MixedShielded.oldActionRows true tail component.actions rows = true ∧
      ∀ inputs ws, encodedRows inputs = rows →
        OrderedActions (ActionRelation Pallas.group (Nullifier.primitives other) .postNu63) inputs ws →
        ∃ input aux, inputs[j]? = some input ∧ ws[j]? = some aux ∧
          ((Zcash.Chain.Historical.Lifecycle.created input aux = Zcash.Chain.Historical.Lifecycle.old w ∧
            w.oldCommitment (Nullifier.primitives other) = some w.cmOld ∧ w.rhoOld = input.nullifier) ∨
            Zcash.Chain.Historical.Lifecycle.OpeningFailure (Nullifier.primitives other) input aux w) := by
  obtain ⟨_,_,_,_,_,rows,sig,_,_,_,_,_,sigAt,_,_,matrix,applyOpening⟩ :=
    CreationRow.old_opening (ironwood := true) creation step original planned checked wire oldBody
      region atTail atAction oldLeaf spender
  exact ⟨rows,sig,sigAt,matrix,applyOpening⟩

#check @publishedAction
#check @oldSuffixIronwood
#check @ScopeAt.protocol_accounting
