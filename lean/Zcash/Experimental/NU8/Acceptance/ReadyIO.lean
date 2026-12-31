module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Experimental.NU8.Acceptance.Ready
import all Zcash.Experimental.NU8.Acceptance.ReadyProofs
public import Zcash.Experimental.NU8.Acceptance.ReadyProofs

@[expose] public section
namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical Zcash.Experimental.NU8.ShieldedState

/-- The actual world-token transition of a reached IO response. -/
def Returned (x : IO α) (a : α) : Prop := ∃ s t, x s = .ok a t

theorem returned_bind {x : IO α} {f : α → IO β} {s b t} (ok : (x >>= f) s = .ok b t) :
    ∃ a w, x s = .ok a w ∧ f a w = .ok b t := by
  change EST.bind x f s = _ at ok
  cases h : x s with
  | error => simp [EST.bind,h] at ok
  | ok a w => exact ⟨a,w,rfl,by simpa only [EST.bind,h] using ok⟩

structure ObservedValidation (b : Backend IO) (q : Scope) (out : Ready q)
    (c : Economics.Candidate) (w : Work) (r : Answers) (reply : Header.Reply)
    (a : Authorized) (trees : TreesAt) (mmr : MMR) : Prop where
  domain : Supported q
  prepared : Economics.staged b.send q = .ok c
  observedHeader : Returned (b.header (Header.request q c.prepared.block)) reply
  plan : beginChecks q c reply = .ok w
  collected : Returned (b.collect c w.plan) (.ok r)
  authorized : authorize b.build c w r = .ok a
  built : Returned (Trees.run b.sapling b.action (saplingContext q b.treeJob c)
    (actionContext q b.treeJob c) w.effects.inputs) (.ok trees)
  history : historyFor q c w trees = .ok mmr
  same : q.before.sprout.valueBalance = a.ledger.balances.physical.sprout
  result : out.after = child q c.prepared.block w.header (assemble q.before.asState w.effects trees) a.ledger mmr
  charges : out.charges = a.resources.charges
  locals : out.localSapling = a.localSapling
  actions : out.localActions = a.localActions
  skippedOutputs : out.skippedOutputs = Monetary.skippedOutputValue c.prepared.proposal.rows

private theorem observed_header {backend : Backend IO} {q c s h t}
    (ran : Header.checkM backend.header q c s = .ok (.ok h) t) :
    ∃ reply, Returned (backend.header (Header.request q c)) reply ∧ Header.check q c reply = .ok h := by
  unfold Header.checkM at ran
  cases prep : Header.prepare q c with
  | error f => rw [prep] at ran; cases ran
  | ok record =>
    simp only [prep] at ran
    obtain ⟨reply,u,raw,result⟩ := returned_bind ran
    exact ⟨reply,⟨s,u,raw⟩,by simpa [Header.check,Header.checkM,prep,bind,pure] using (EST.Out.ok.inj result).1⟩

/-- Common reached stages of both authorization routes. This is a readback
from the actual IO world transitions, not an alternate validator. -/
structure ObservedStages (b : Backend IO) (q : Scope) (out : Ready q)
    (c : Economics.Candidate) (w : Work) (reply : Header.Reply)
    (a : Authorized) (trees : TreesAt) (mmr : MMR) : Prop where
  domain : Supported q
  prepared : Economics.staged b.send q = .ok c
  observedHeader : Returned (b.header (Header.request q c.prepared.block)) reply
  plan : beginChecks q c reply = .ok w
  built : Returned (Trees.run b.sapling b.action (saplingContext q b.treeJob c)
    (actionContext q b.treeJob c) w.effects.inputs) (.ok trees)
  history : historyFor q c w trees = .ok mmr
  same : q.before.sprout.valueBalance = a.ledger.balances.physical.sprout
  result : out.after = child q c.prepared.block w.header (assemble q.before.asState w.effects trees) a.ledger mmr
  charges : out.charges = a.resources.charges
  locals : out.localSapling = a.localSapling
  actions : out.localActions = a.localActions
  skippedOutputs : out.skippedOutputs = Monetary.skippedOutputValue c.prepared.proposal.rows

private theorem validateWithIO_steps {b : Backend IO} {q out s t}
    {check : (c : Economics.Candidate) → Work → IO (Except Failure (Authorized × Assurance))}
    (ok : validateWithM b q check s = .ok (.ok out) t) :
    ∃ c w reply a trees mmr, ObservedStages b q out c w reply a trees mmr ∧
      Returned (check c w) (.ok (a,out.assurance)) := by
  unfold validateWithM at ok
  cases h : admit q with
  | error e => simp only [h] at ok; cases ok
  | ok x =>
    cases x
    simp only [h] at ok
    obtain ⟨⟨⟩,_,_,ok⟩ := returned_bind ok
    cases prep : Economics.staged b.send q with
    | error e => simp only [prep] at ok; cases ok
    | ok c =>
      simp only [prep] at ok
      obtain ⟨⟨⟩,u,_,afterPrep⟩ := returned_bind ok
      obtain ⟨hdr,v,header,afterHeader⟩ := returned_bind afterPrep
      cases plan : beginWithHeader q c hdr with
      | error e => simp only [plan] at afterHeader; cases afterHeader
      | ok w =>
        simp only [plan] at afterHeader
        obtain ⟨headerRecord,hh⟩ : ∃ h, hdr = .ok h := by
          cases hdr with
          | error f => simp [beginWithHeader,bind,Except.bind] at plan
          | ok value => exact ⟨value,rfl⟩
        subst hdr
        obtain ⟨reply,observed,bound⟩ := observed_header header
        obtain ⟨⟨⟩,s,_,afterPlan⟩ := returned_bind afterHeader
        obtain ⟨decision,t,collect,afterCollect⟩ := returned_bind afterPlan
        cases decision with
        | error f => cases afterCollect
        | ok data =>
          obtain ⟨a,assurance⟩ := data
          obtain ⟨⟨⟩,_,_,afterAuth⟩ := returned_bind afterCollect
          obtain ⟨built,_,work,afterBuild⟩ := returned_bind afterAuth
          cases built with
          | error f => cases afterBuild
          | ok trees =>
            obtain ⟨⟨⟩,_,_,afterTrees⟩ := returned_bind afterBuild
            cases history : historyFor q c w trees with
            | error f => simp only [history] at afterTrees; cases afterTrees
            | ok mmr =>
              simp only [history] at afterTrees
              obtain ⟨⟨⟩,_,_,afterHistory⟩ := returned_bind afterTrees
              obtain ⟨comp,_,_,afterComp⟩ := returned_bind afterHistory
              cases cmp : comparison mmr comp with
              | error f => simp only [cmp] at afterComp; cases afterComp
              | ok verdict =>
                simp only [cmp] at afterComp
                have issued := (EST.Out.ok.inj afterComp).1
                obtain ⟨same,result,charges⟩ := issue_exact issued
                exact ⟨c,w,reply,a,trees,mmr,⟨admitted h,prep,observed,
                  by simpa only [beginChecks,bound] using plan,⟨_,_,work⟩,history,same,result,charges,
                  issue_local issued,issue_localActions issued,issue_skippedOutputs issued⟩,
                  ⟨s,t,by rw [issue_assurance issued]; exact collect⟩⟩

/-- A successful `Ready` has the same entering guard, ordered stages and
observed individual collector; a caller cannot supply a different plan. -/
theorem validateIO_steps {b : Backend IO} {q out s t} (ok : validateM b q s = .ok (.ok out) t) :
    ∃ c w r reply a trees mmr, ObservedValidation b q out c w r reply a trees mmr := by
  obtain ⟨c,w,reply,a,trees,mmr,stages,s,t,decision⟩ :=
    validateWithIO_steps (check := readOrdinary b) ok
  unfold readOrdinary at decision
  obtain ⟨collected,u,collect,after⟩ := returned_bind decision
  cases collected with
  | error f => cases after
  | ok r =>
    obtain ⟨⟨⟩,_,_,afterLog⟩ := returned_bind after
    have mapped := (EST.Out.ok.inj afterLog).1
    obtain ⟨checked,auth,eq⟩ := mapped_ok mapped
    have same : checked = a := congrArg Prod.fst eq
    exact ⟨c,w,r,reply,a,trees,mmr,stages.domain,stages.prepared,stages.observedHeader,stages.plan,
      ⟨s,u,collect⟩,by rw [← same]; exact auth,stages.built,stages.history,stages.same,
      stages.result,stages.charges,stages.locals,stages.actions,stages.skippedOutputs⟩

theorem validateBatchIO_steps {b : BatchBackend IO} {q out}
    (ok : Returned (validateBatchM b q) (.ok out)) :
    ∃ c w reply a trees mmr, let p := Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan
      ∃ (r : Batch.Answers p), ObservedStages b.ordinary q out c w reply a trees mmr ∧
        Returned (b.collect p) (.ok r) ∧ authorizeBatch b.ordinary.build p r = .ok a ∧
        out.assurance = ⟨r.entries,r.audited,r.entries_positive⟩ := by
  obtain ⟨s,t,returned⟩ := ok
  obtain ⟨c,w,reply,a,trees,mmr,stages,s,t,decision⟩ :=
    validateWithIO_steps (check := readBatch b) returned
  unfold readBatch at decision
  obtain ⟨collected,u,collect,after⟩ := returned_bind decision
  cases collected with
  | error f => cases after
  | ok r =>
    obtain ⟨⟨⟩,_,_,afterLog⟩ := returned_bind after
    have mapped := (EST.Out.ok.inj afterLog).1
    obtain ⟨checked,auth,eq⟩ := mapped_ok mapped
    have same : checked = a := congrArg Prod.fst eq
    exact ⟨c,w,reply,a,trees,mmr,r,stages,⟨s,u,collect⟩,
      by rw [← same]; exact auth,(congrArg Prod.snd eq).symm⟩

theorem ObservedValidation.execution {b q out c w r reply a trees mmr} {sha pedersen sinsemilla}
    (valid : ObservedValidation b q out c w r reply a trees mmr)
    (hashes : Block.Batch.ShaSuccess sha (Block.Staged.shaChannel q.input.job b.send))
    (tree : Returned (Trees.run b.sapling b.action (saplingContext q b.treeJob c)
      (actionContext q b.treeJob c) w.effects.inputs) (.ok trees) →
      Trees.construct pedersen sinsemilla w.effects.inputs = .ok trees) :
    Execution sha pedersen sinsemilla b.build q reply r out c w a trees mmr := by
  exact ⟨valid.domain,Economics.staged_sound hashes valid.prepared,valid.plan,valid.authorized,
    tree valid.built,valid.history,valid.same,valid.result,valid.charges⟩

end Zcash.Experimental.NU8.Acceptance
