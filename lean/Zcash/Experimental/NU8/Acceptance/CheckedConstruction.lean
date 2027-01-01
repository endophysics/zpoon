module
import all Zcash.Experimental.NU8.Acceptance.Ready

public import Zcash.Experimental.NU8.Acceptance.PreparationProgress
public import Zcash.Experimental.NU8.Acceptance.ConstructionProgress

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Primitives Zcash.Validation.Historical ShieldedState

/-- Environmental obligations. Truth and validity of the individual events
are separate. The header, collection and comparison equations apply only at
the exact demanded request; the compression and hash channels are ideal. -/
structure Realizes (m : Meaning) (q : Scope) (x : Prescription) (plan : MixedShielded.Plan)
    (r : Answers) (b : Backend Id) : Prop where
  send : b.send = Digest.send m.sha
  header : b.header (Header.request q x.block) = Header.Reply.result (Header.request q x.block) true
  collect : ∀ c, Demanded q x c → b.collect c plan = Except.ok r
  sapling : b.sapling = SaplingTreeStaged.idealExchange m.pedersen
  action : b.action = NoteTreeStaged.idealExchange m.sinsemilla
  job : b.treeJob < 2 ^ 64
  compare : b.compare x.mmr = Except.ok none

/-- A witness to availability at this demand, not a soundness contract for
arbitrary requests. Off-scope observations are refused rather than replayed. -/
theorem realizing_provider (m : Meaning) (q : Scope) (x : Prescription)
    (plan : MixedShielded.Plan) (r : Answers) (build : Authorization.PQ.Build)
    (source : RawTransition m q x) (truth : Evidence m build plan r) :
    ∃ b : Backend Id, b.build = build ∧ Realizes m q x plan r b ∧ Faithful m q b := by
  classical
  let b : Backend Id := {
    send := Digest.send m.sha
    header := fun request => .result request (decide (m.equihash request))
    build := build
    collect := fun c p => if Demanded q x c ∧ p = plan then Except.ok r
      else Except.error (.stale "foreign schedule")
    sapling := SaplingTreeStaged.idealExchange m.pedersen
    action := NoteTreeStaged.idealExchange m.sinsemilla
    treeJob := q.input.job
    milestone := fun _ => ()
    compare := fun _ => Except.ok none }
  have valid : m.equihash (Header.request q x.block) := source.header.2.2.2.2.2.2.1
  refine ⟨b,rfl,⟨rfl,?_,?_,rfl,rfl,source.domain.2.2.2.2.2.2.2.2.1,rfl⟩,
    Digest.truth m.sha _,?_,?_,?_,?_⟩
  · simp [b,valid]
  · intro c demanded; simp [b,demanded]
  · intro request owner ok
    obtain ⟨rfl,accepted⟩ := Header.Reply.result.inj ok
    exact of_decide_eq_true accepted
  · intro c p a ok
    simp only [b] at ok
    split at ok
    · rename_i h
      cases ok
      rw [h.2]; exact truth
    · contradiction
  · intro request replies ok reply member _
    cases ok
    simp only [List.mem_singleton] at member
    subst reply; rfl
  · intro request replies ok reply member _
    cases ok
    simp only [List.mem_singleton] at member
    subst reply; rfl

/-- Source postconditions range over the actual physical occurrence lists.
The parent representations are universally quantified; none is supplied at
this cut. `Fidelity` supplies them from accepted ancestry. -/
structure ConstructibleState (m : Meaning) (q : Scope) (x : Prescription) : Prop where
  effects : EffectsAdmission q.before (x.view q) x.fresh
  trees : ∀ leaves inputs trees, Represents m q.before leaves → TreeLeafSource (x.view q) inputs →
    TreePost m leaves inputs trees → trees = x.trees
  history : History.Admissible q.before x.block (x.proposal.rows.map events)
    (roots (x.after q.before).pools) x.mmr

/-- The progress hypotheses are independent of any proposed validator
result. Only this intermediate lemma mentions the derived execution cuts. -/
theorem ConstructibleState.complete {m q x plan r b c}
    (s : ConstructibleState m q x) (real : Realizes m q x plan r b)
    (prior : Fidelity m q.before) (initialS : SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : NoteTreeValidation.InitialRootAgreement m.sinsemilla) (demand : Demanded q x c) :
    ∃ inputs, let e : ShieldedState.Prepared := ⟨x.block,(x.view q).request,x.proposal,
        x.proposal.rows.map events,x.fresh,inputs⟩
      Acceptance.effects q.before c.prepared = .ok e ∧
      Trees.construct m.pedersen m.sinsemilla e.inputs = .ok x.trees ∧
      Trees.run (m := Id) b.sapling b.action (saplingContext q b.treeJob c)
        (actionContext q b.treeJob c) e.inputs = .ok x.trees ∧
      historyFor q c ⟨x.header,e,plan⟩ x.trees = .ok x.mmr := by
  obtain ⟨e,_,effect,_,_,_,pureOk,ran⟩ := effects_tree_prescribed s.effects prior initialS initialM
    (saplingContext q b.treeJob c) (actionContext q b.treeJob c) real.job real.job x.trees s.trees
  obtain ⟨inputs,ef,_⟩ := effects_progress s.effects
  have same := effects_unique effect ef
  subst e
  obtain ⟨_,represented⟩ := prior
  refine ⟨inputs,?_,pureOk,?_,?_⟩
  · rw [demand.prepared]; exact ef
  · rw [real.sapling,real.action]; exact ran
  · unfold historyFor
    rw [demand.prepared]
    exact s.history.complete represented.mmr

/-- Internal execution join. It is not the converse: each stage hypothesis
is discharged by a source theorem in `scoped_complete`. The private ticket
is obtained through `issue`, never by exposing its constructor to clients. -/
theorem issue_progress {m q x plan r b c e a}
    (source : PreparedSource m q x) (eligible : Header.Eligible q x.block)
    (real : Realizes m q x plan r b) (demand : Demanded q x c)
    (pureOk : Economics.prepare m.sha q = .ok c)
    (stageOk : Economics.staged (Digest.send m.sha) q = .ok c)
    (effect : effects q.before c.prepared = .ok e)
    (fresh : e.fresh = x.fresh) (proposal : e.proposal = x.proposal)
    (planned : MixedShielded.prepare c.prepared = .ok plan)
    (auth : authorize b.build c ⟨x.header,e,plan⟩ r = .ok a)
    (money : a.ledger.candidate = c)
    (trees : Trees.construct m.pedersen m.sinsemilla e.inputs = .ok x.trees)
    (ran : Trees.run (m := Id) b.sapling b.action (saplingContext q b.treeJob c)
      (actionContext q b.treeJob c) e.inputs = .ok x.trees)
    (history : historyFor q c ⟨x.header,e,plan⟩ x.trees = .ok x.mmr) :
    ScopedProgress m q x b r := by
  let w : Work := ⟨x.header,e,plan⟩
  have block : c.prepared.block = x.block := by rw [demand.prepared]; rfl
  have head := Header.Admissible.complete _ _ _ _ source.header eligible
  have opened : beginWithHeader q c (.ok x.header) = .ok w := by
    simp [beginWithHeader, effect, planned, w, bind, Except.bind, pure, Except.pure, Except.mapError]
  have first : beginChecks q c (.result (Header.request q x.block) true) = .ok w := by
    rw [beginChecks, block, head]; exact opened
  have second : Header.checkM (m := Id) b.header q c.prepared.block = Except.ok x.header := by
    rw [Header.checkM_id, block, real.header]; exact head
  have ledger : a.ledger.candidate.prepared.proposal = x.proposal := by rw [money,demand.prepared]; rfl
  have untouched : q.before.sprout.valueBalance = a.ledger.balances.physical.sprout := by
    rw [Economics.Checked.balances,ledger]; exact source.unchanged
  have issued : ∃ t, issue q c w a x.trees x.mmr = .ok t ∧ t.after = x.after q.before := by
    unfold issue
    rw [ite_eq_left untouched]
    refine ⟨_,rfl,?_⟩
    simp only [child,w,block,assemble,fresh,proposal,Economics.Checked.balances,
      Economics.Checked.reserve,ledger]
    rfl
  obtain ⟨ticket,issueOk,post⟩ := issued
  have admitted : admit q = .ok () := by simp [admit,source.domain]
  have authorized : authorize b.build c w r = .ok a := auth
  have built : Trees.construct m.pedersen m.sinsemilla w.effects.inputs = .ok x.trees := trees
  have historyOk : historyFor q c w x.trees = .ok x.mmr := history
  have collected : b.collect c w.plan = Except.ok r := real.collect c demand
  have staged : Trees.run (m := Id) b.sapling b.action (saplingContext q b.treeJob c)
      (actionContext q b.treeJob c) w.effects.inputs = .ok x.trees := ran
  refine ⟨ticket,?_,?_,post⟩
  · simp only [validate,validateGuarded,admitted,bind,Except.bind,pureOk,first,authorized,built,
      Except.mapError,historyOk,issueOk]
  · simp only [validateM,validateWithM,readOrdinary,admitted,bind,pure,real.send,stageOk,second,opened,collected,
      authorized,Except.map,staged,historyOk,real.compare,comparison,issueOk]

end Zcash.Experimental.NU8.Acceptance
