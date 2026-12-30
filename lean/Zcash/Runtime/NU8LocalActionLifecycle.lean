import Zcash.Runtime.NU8LocalActionSelected
import Zcash.Experimental.NU8.Acceptance.Lifecycle
import Zcash.Experimental.NU8.Acceptance.LocalActionCheckFormal

namespace Zcash.Runtime.NU8LocalAction

open Zcash.Experimental.NU8 Acceptance Lifecycle
open Zcash.Experimental.NU8.Authorization.Shielded
open Zcash.Experimental.NU8.Authorization.Shielded.Ironwood
open Zcash.Validation.Historical.Ironwood Zcash.Primitives.Ironwood
open Zcash.Pools.Orchard

private theorem rows_injective {xs ys} (same : encodedRows xs = encodedRows ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [encodedRows]
  | cons x xs ih =>
    cases ys with
    | nil => simp [encodedRows] at same
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.cons.inj same
      exact congrArg₂ List.cons (input_eq_of_encoded head) (ih tail)

/-- The locally checked typed input is the exact input read at the installed
occurrence. Its compatibility projection is not a second candidate input. -/
theorem localInput {m p plan es u a} (use : AcceptedUse m p plan es u)
    (localAt : u.evidence.action? = some a) (checker : a.residual.checker = LocalDecision.check) :
    a.residual.input = use.input ∧ FormalUse use := by
  have atHead : (u.evidence.receipts.map Receipt.call)[0]? = some a.residual.proofCall := by
    cases e : u.evidence with
    | mk | localSapling => simp [e,MixedShielded.Evidence.action?] at localAt
    | localAction checked =>
      simp only [e,MixedShielded.Evidence.action?,Option.some.injEq] at localAt
      subst a
      simp [MixedShielded.Evidence.receipts,LocalActionCheck.Residual.calls,MixedShielded.ActionEvidence.residual]
    | conditionalAction checked spends sound =>
      simp only [e,MixedShielded.Evidence.action?,Option.some.injEq] at localAt
      subst a
      simp [MixedShielded.Evidence.receipts,MixedShielded.ActionEvidence.residual]
  have args := congrArg Call.args (Option.some.inj (atHead.symm.trans use.aggregateAt))
  have fields : encodedRows a.residual.input.actions = encodedRows use.input.actions ∧
      a.residual.input.proof = use.input.proof := Arguments.proof.inj args
  have formal := a.residual.formal checker
  have revision := formal.1.revision.trans use.supported.revision.symm
  have same : a.residual.input = use.input := by
    generalize a.residual.input = supplied at revision fields ⊢
    generalize use.input = installed at revision fields ⊢
    cases supplied; cases installed
    exact Input.mk.injEq .. |>.mpr ⟨revision,rows_injective fields.1,fields.2⟩
  exact ⟨same,⟨same ▸ formal.2⟩⟩

/-- One V7 authorization at the actual returned edge and original ordinal.
The aggregate proof's input and original resolved signing messages are
read at the same mixed-plan index as the retained local evidence. -/
theorem ImageFacts.v7Action {p m session image} {n : Nat} {edge : RetainedCore.Edge}
    (h : ImageFacts p LocalDecision.check m session image) (hit : image.recent[n]? = some edge) :
    let q := scope edge.before.view edge.issued edge.source
    ∃ recent build c work replies authorized trees mmr,
      ∃ parent : BranchParent (selectedMeaning p LocalDecision.check m) image.past recent q.before,
      ∃ step : Transition (selectedMeaning p LocalDecision.check m) q edge.checked.after
        build c work replies authorized trees mmr,
      recent.map (fun x => (x.request,x.child)) = (image.recent.drop (n+1)).map
        (fun a => (scope a.before.view a.issued a.source,a.checked.after)) ∧
      ∀ (i : Nat) tx resolved view roots pool source (j : Nat) effect,
        c.prepared.block.view.transactions[i]? = some (.v7 tx) →
        c.prepared.proposal.rows[i]? = some resolved → resolved.frame.body = .modern view roots →
        view.shielded.protocol pool = some source → source.body.effects.actions[j]? = some effect →
        ∃ u, u.ordinal = i ∧ u.tx = tx ∧ u.resolved = resolved ∧ u.action.pool = pool ∧ u.action.source = source ∧
        ∃ use : AcceptedUse (selectedMeaning p LocalDecision.check m) c.prepared work.plan replies.shielded u,
        ∃ action row localEvidence,
          ScopedAt parent step use j effect action row ∧
          localEvidence ∈ edge.checked.localActions ∧ u.evidence.action? = some localEvidence ∧
          localEvidence.residual.owner = LocalActionCheck.owner session c.prepared u.evidenceIndex ∧
          localEvidence.residual.input = use.input ∧ FormalUse use := by
  intro q
  obtain ⟨recent,parent,paired,built⟩ := h.edge hit
  obtain ⟨build,c,work,replies,authorized,trees,mmr,step,inventory,checker,_⟩ := built
  refine ⟨recent,build,c,work,replies,authorized,trees,mmr,parent,step,paired,?_⟩
  intro i tx resolved view roots pool source j effect atTx atRow body atPool atAction
  obtain ⟨u,ord,wire,res,_,_,hp,hs,use,action,row,selected⟩ :=
    selectTransition step parent atTx atRow body atPool atAction
  have covered : LocalActionCheck.covers (u.job c.prepared) = true := by
    cases h : u.action.pool <;> simp [LocalActionCheck.covers,Occurrence.job,job,MixedShielded.Job.pool,h]
  obtain ⟨reply,a,replyAt,localAt,kept,owner,_⟩ := inventory.atJob use.jobAt covered
  cases Option.some.inj (replyAt.symm.trans use.evidenceAt)
  obtain ⟨same,formal⟩ := localInput use localAt (checker a kept)
  rw [step.shielded.prepared] at owner
  exact ⟨u,ord,wire,res,hp,hs,use,action,row,a,selected,kept,localAt,owner,same,formal⟩

/-- Relate a modern creator from the eligible cut to the actual retained
parent edge, not to an independently validated transaction at the same
height. Its worker-issued evidence can then be read by `ImageFacts.edge`. -/
theorem creatorEdge {m : Meaning} {image : Selection.Image} {recent old suffix pool key e} {n : Nat}
    (cut : AnchorCut m image.past recent pool key old suffix) (member : e ∈ suffix)
    (pairs : recent.map (fun x => (x.request,x.child)) = (image.recent.drop (n+1)).map
      (fun a => (scope a.before.view a.issued a.source,a.checked.after))) :
    ∃ k edge, image.recent[n+1+k]? = some edge ∧
      e.request = scope edge.before.view edge.issued edge.source ∧ e.child = edge.checked.after := by
  obtain ⟨k,atOccurrence⟩ := List.mem_iff_getElem?.mp (cut.modernMember member)
  have read := congrArg (fun rows : List (Scope × State) => rows[k]?) pairs
  rw [List.getElem?_map,atOccurrence,Option.map_some,List.getElem?_map,List.getElem?_drop] at read
  obtain ⟨edge,found,owned⟩ := Option.map_eq_some_iff.mp read.symm
  exact ⟨k,edge,found,(congrArg Prod.fst owned).symm,(congrArg Prod.snd owned).symm⟩

/-- A fixed protocol tree interpretation is compatible with the Action
semantics already installed by this worker. This equation does not rerun or
substitute the authorization checker. -/
theorem selected_protocol_meaning {p check m}
    (fixed : m.sinsemilla = Zcash.Primitives.Sinsemilla.tree) :
    ProtocolSinsemilla.meaning (selectedMeaning p check m) = selectedMeaning p check m := by
  unfold ProtocolSinsemilla.meaning selectedMeaning ActionLocal.meaning
  rw [← fixed]
  rfl

end Zcash.Runtime.NU8LocalAction
