module

public import Zcash.Runtime.NU8LateSource
public import Zcash.Runtime.NU8CapacityCheck
public import Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8Recovery
import all Zcash.Experimental.NU8.Acceptance.Ready
import all Zcash.Experimental.NU8.Acceptance.LateState
import all Zcash.Runtime.NU8LocalAction
import all Zcash.Runtime.NU8LocalSapling
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8AcceptanceSession
open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity
open Zcash.Validation.Historical
open NU8AttemptCapacity

/-- The selected original header observation. The completion equation is a
    consequence of the prepared header and associated primitive reply. -/
theorem LateHeader.service {q : Scope} {c : Economics.Candidate} {head : HeaderRecord}
    {b : Backend IO} {live : World → Prop} {r : Header.Reply}
    (prepared : Header.prepare q c.prepared.block = .ok head)
    (complete : Header.complete (Header.request q c.prepared.block) head r = .ok head)
    (received : Service live (b.header (Header.request q c.prepared.block)) r) :
    Service live (Header.checkM b.header q c.prepared.block) (.ok head) := by
  simp only [Header.checkM, prepared]
  exact received.bind (by rw [complete]; exact Service.pure live (.ok head : Except Failure HeaderRecord))

/-- Authorization failure before tree allocation. The conclusion threads
    the exact world after `planned` and the selected authorization effects. -/
private theorem collectGate {live : World → Prop} {b : Backend IO} {q : Scope} {c : Economics.Candidate}
    {w : Work} {f : Failure} {check : (c : Economics.Candidate) → Work → IO (Except Failure (Authorized × Assurance))}
    (preceding : LatePlan q c w) (send : b.send = Digest.send Digest.sha)
    (marks : ∀ stage, Service live (b.milestone stage) ())
    (header : Service live (Header.checkM b.header q c.prepared.block) (.ok w.header))
    (authorize : Service live (check c w) (.error f)) :
    Service live (validateWithM b q check) (.error f) := by
  simp only [validateWithM,admit,preceding.header.supported,↓reduceIte,send,preceding.header.prepared]
  apply (marks "admitted").bind
  apply (marks "prepared").bind
  apply header.bind
  rw [preceding.planned]
  exact (marks "planned").bind (authorize.bind (Service.pure live (.error f : Except Failure (Ready q))))

private theorem lateEffectsRefuse {live : World → Prop} {b : Backend IO} {q : Scope} {c : Economics.Candidate}
    {head f} {check : (c : Economics.Candidate) → Work → IO (Except Failure (Authorized × Assurance))}
    (preceding : LateHeader q c head) (bad : LateState.EffectsRefusal q c f)
    (send : b.send = Digest.send Digest.sha) (marks : ∀ stage, Service live (b.milestone stage) ())
    (header : Service live (Header.checkM b.header q c.prepared.block) (.ok head)) :
    Service live (validateWithM b q check) (.error f) := by
  simp only [validateWithM,admit,preceding.supported,↓reduceIte,send,preceding.prepared]
  apply (marks "admitted").bind
  apply (marks "prepared").bind
  apply header.bind
  rw [bad.beginWith head]
  exact Service.pure live (.error f : Except Failure (Ready q))

private theorem lateHistoryRefuses {live : World → Prop} {b : Backend IO} {q : Scope} {c : Economics.Candidate}
    {w : Work} {trees f a assurance}
    {check : (c : Economics.Candidate) → Work → IO (Except Failure (Authorized × Assurance))}
    (preceding : LatePlan q c w) (bad : LateState.HistoryRefusal q c w trees f)
    (send : b.send = Digest.send Digest.sha) (marks : ∀ stage, Service live (b.milestone stage) ())
    (header : Service live (Header.checkM b.header q c.prepared.block) (.ok w.header))
    (authorized : Service live (check c w) (.ok (a, assurance)))
    (built : Service live (ShieldedState.Trees.run b.sapling b.action (saplingContext q b.treeJob c)
      (actionContext q b.treeJob c) w.effects.inputs) (.ok trees)) :
    Service live (validateWithM b q check) (.error f) := by
  simp only [validateWithM,admit,preceding.header.supported,↓reduceIte,send,preceding.header.prepared]
  apply (marks "admitted").bind
  apply (marks "prepared").bind
  apply header.bind
  rw [preceding.planned]
  apply (marks "planned").bind
  apply authorized.bind
  apply (marks "authorized").bind
  apply built.bind
  apply (marks "built").bind
  rw [bad.check]
  exact Service.pure live (.error f : Except Failure (Ready q))

/-- The selected finalizer can refuse inconsistent provider accounting even
    after the original block's state commitments have passed. This is not
    a consensus-negative candidate, and cannot produce a Ready ticket. -/
private theorem lateLedgerDisagreement {live : World → Prop} {b : Backend IO} {q c w trees mmr a assurance}
    {check : (c : Economics.Candidate) → Work → IO (Except Failure (Authorized × Assurance))}
    (prior : LatePlan q c w) (send : b.send = Digest.send Digest.sha)
    (marks : ∀ stage, Service live (b.milestone stage) ())
    (header : Service live (Header.checkM b.header q c.prepared.block) (.ok w.header))
    (authorized : Service live (check c w) (.ok (a, assurance)))
    (built : Service live (ShieldedState.Trees.run b.sapling b.action (saplingContext q b.treeJob c)
      (actionContext q b.treeJob c) w.effects.inputs) (.ok trees))
    (history : historyFor q c w trees = .ok mmr)
    (compared : Service live (b.compare mmr) (.ok none))
    (different : q.before.sprout.valueBalance ≠ a.ledger.balances.physical.sprout) :
    Service live (validateWithM b q check) (.error (.provider "Sprout ledger disagreement")) := by
  simp only [validateWithM,admit,prior.header.supported,↓reduceIte,send,prior.header.prepared]
  apply (marks "admitted").bind
  apply (marks "prepared").bind
  apply header.bind
  rw [prior.planned]
  apply (marks "planned").bind
  apply authorized.bind
  apply (marks "authorized").bind
  apply built.bind
  apply (marks "built").bind
  rw [history]
  apply (marks "constructed").bind
  apply compared.bind
  simp only [comparison, LateState.issue_disagreement different]
  exact Service.pure live (.error (.provider "Sprout ledger disagreement") : Except Failure (Ready q))

theorem lateOrdinaryCollector {live : World → Prop} {b : Backend IO} {q c w f}
    (preceding : LatePlan q c w) (send : b.send = Digest.send Digest.sha)
    (marks : ∀ stage, Service live (b.milestone stage) ())
    (header : Service live (Header.checkM b.header q c.prepared.block) (.ok w.header))
    (collected : Service live (b.collect c w.plan) (.error f)) :
    Service live (validateM b q) (.error f) :=
  collectGate preceding send marks header
    (collected.bind (Service.pure live (.error f : Except Failure (Authorized × Assurance))))

private theorem collectorAt {live : World → Prop} {b : Backend IO} {q c w f initial}
    {check : (c : Economics.Candidate) → Work → IO (Except Failure (Authorized × Assurance))}
    (prior : LatePlan q c w) (send : b.send = Digest.send Digest.sha)
    (marks : ∀ stage, Service live (b.milestone stage) ())
    (header : Service live (Header.checkM b.header q c.prepared.block) (.ok w.header))
    (collected : ∀ t, CollectReached b q initial c w.header t → live t →
      At (check c w) t (fun out u => out = .error f ∧ live u))
    (alive : live initial) :
    At (validateWithM b q check) initial (fun out u => out = .error f ∧ live u) := by
  simp only [validateWithM,admit,prior.header.supported,↓reduceIte,send,prior.header.prepared]
  apply (At.capture (marks "admitted" initial alive)).bind
  intro value a ⟨signal,e,ha⟩
  subst value
  apply (At.capture (marks "prepared" a ha)).bind
  intro value b₀ ⟨prepared,e,hb⟩
  subst value
  apply (At.capture (header b₀ hb)).bind
  intro value checked ⟨headerRead,e,hc⟩
  subst value
  rw [prior.planned]
  apply (At.capture (marks "planned" checked hc)).bind
  intro value ready ⟨planned,e,hr⟩
  subst value
  have reached : CollectReached b q initial c w.header ready := ⟨a,b₀,checked,signal,prepared,headerRead,planned⟩
  apply (collected ready reached hr).bind
  intro value u ⟨eq,liveAt⟩
  subst value
  exact At.pure ⟨rfl,liveAt⟩

/-- Collector readiness is supplied only at the actual admitted/prepared/
    header/planned world, not universally on already retired worlds. -/
theorem lateOrdinaryCollectorAt {live : World → Prop} {b : Backend IO} {q c w f initial}
    (prior : LatePlan q c w) (send : b.send = Digest.send Digest.sha)
    (marks : ∀ stage, Service live (b.milestone stage) ())
    (header : Service live (Header.checkM b.header q c.prepared.block) (.ok w.header))
    (collected : ∀ t, CollectReached b q initial c w.header t → live t →
      At (b.collect c w.plan) t (fun out u => out = .error f ∧ live u))
    (alive : live initial) :
    At (validateM b q) initial (fun out u => out = .error f ∧ live u) :=
  collectorAt (check := readOrdinary b) prior send marks header (fun t reached ht => by
    unfold readOrdinary
    apply (collected t reached ht).bind
    intro result u ⟨eq,h⟩
    subst result
    exact At.pure ⟨rfl,h⟩) alive

theorem lateBatchCollectorAt {live : World → Prop} {b : BatchBackend IO} {q c w f initial}
    (prior : LatePlan q c w) (send : b.ordinary.send = Digest.send Digest.sha)
    (marks : ∀ stage, Service live (b.ordinary.milestone stage) ())
    (header : Service live (Header.checkM b.ordinary.header q c.prepared.block) (.ok w.header))
    (collected : ∀ t, CollectReached b.ordinary q initial c w.header t → live t →
      At (b.collect (Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan)) t
        (fun out u => out = .error f ∧ live u))
    (alive : live initial) :
    At (validateBatchM b q) initial (fun out u => out = .error f ∧ live u) :=
  collectorAt (check := readBatch b) prior send marks header (fun t reached ht => by
    unfold readBatch
    apply (collected t reached ht).bind
    intro result u ⟨eq,h⟩
    subst result
    exact At.pure ⟨rfl,h⟩) alive

theorem lateBatchCollector {live : World → Prop} {b : BatchBackend IO} {q c w f}
    (preceding : LatePlan q c w) (send : b.ordinary.send = Digest.send Digest.sha)
    (marks : ∀ stage, Service live (b.ordinary.milestone stage) ())
    (header : Service live (Header.checkM b.ordinary.header q c.prepared.block) (.ok w.header))
    (collected : Service live (b.collect (Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan)) (.error f)) :
    Service live (validateBatchM b q) (.error f) :=
  collectGate preceding send marks header
    (collected.bind (Service.pure live (.error f : Except Failure (Authorized × Assurance))))

theorem lateOrdinaryPayout {live : World → Prop} {b : Backend IO} {q c w r charged}
    (preceding : LatePlan q c w) (send : b.send = Digest.send Digest.sha)
    (marks : ∀ stage, Service live (b.milestone stage) ())
    (header : Service live (Header.checkM b.header q c.prepared.block) (.ok w.header))
    (collected : Service live (b.collect c w.plan) (.ok r))
    (transparent : Transparent.check c.prepared b.build r.scripts r.old = .ok charged)
    (shielded : MixedShielded.finish w.plan r.shielded = .ok ())
    (recovered : Economics.checkRecovery c.job r.recovery = .ok ())
    (unpaid : ¬ Economics.Payouts c.schedule.required c.prepared.proposal.rows) :
    Service live (validateM b q) (.error (.rejected .payout)) := by
  apply collectGate preceding send marks header
  unfold readOrdinary
  apply collected.bind
  apply (marks "collected").bind
  have failed := LateRecovery.payout recovered unpaid
  simp [authorize,authorizeWith,transparent,shielded,failed,Except.mapError,bind,Except.bind,Except.map]
  exact Service.pure live (.error (.rejected .payout) : Except Failure (Authorized × Assurance))

/-- Settlement checks the required payout after the actual batch reader
    has collected transparent, shielded and recovery evidence. No claim,
    tree construction or publication is required on this exit. -/
theorem lateBatchPayoutAt {live : World → Prop} {b : BatchBackend IO} {q c w initial}
    (prior : LatePlan q c w) (send : b.ordinary.send = Digest.send Digest.sha)
    (marks : ∀ stage, Service live (b.ordinary.milestone stage) ())
    (header : Service live (Header.checkM b.ordinary.header q c.prepared.block) (.ok w.header))
    (collected : let p := Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan
      ∀ t, CollectReached b.ordinary q initial c w.header t → live t →
      At (b.collect p) t (fun out u => live u ∧ ∃ replies charged,
        out = .ok replies ∧ Transparent.check c.prepared b.ordinary.build replies.scripts replies.old = .ok charged ∧
        Batch.finish p replies.shielded = .ok () ∧ Economics.checkRecovery c.job replies.recovery = .ok ()))
    (unpaid : ¬ Economics.Payouts c.schedule.required c.prepared.proposal.rows)
    (alive : live initial) :
    At (validateBatchM b q) initial (fun out u => out = .error (.rejected .payout) ∧ live u) := by
  refine collectorAt (check := readBatch b) prior send marks header ?_ alive
  intro t reached ht
  unfold readBatch
  apply (collected t reached ht).bind
  intro result u ⟨hl, replies, charged, accepted, scripts, shielded, recovered⟩
  subst result
  apply ((marks "collected") u hl).bind
  intro _ finish ⟨_,available⟩
  have failed := LateRecovery.payout recovered unpaid
  have decision := show authorizeBatch b.ordinary.build
      (Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan) replies = .error (.rejected .payout) by
    unfold authorizeBatch
    change authorizeWith _ c replies.scripts replies.old (Batch.finish _ replies.shielded) replies.recovery _ _ = _
    simp [authorizeWith,scripts,shielded,failed,Except.mapError,bind,Except.bind]
  simp only [decision,Except.map]
  exact At.pure ⟨rfl,available⟩

/-- The same proof refusal is observed at the local Sapling gate, without
    observing a native proof verdict. -/
theorem saplingGateRefuses {live : World → Prop} {keys session plan trace i j site f}
    (selected : LocalSaplingCheck.select j = .ok (some site))
    (bad : LocalSaplingCheck.Refuses keys site.wire f)
    (observe : ∀ f, Live live (trace.modify f)) :
    Service live (NU8LocalSapling.check keys session plan trace i j) (.error (NU8LocalSapling.failure j f)) := by
  have failed := bad.run (owner := LocalSaplingCheck.owner session plan.prepared i) selected
  unfold NU8LocalSapling.check
  simp only [failed]
  intro s hs
  exact (observe _ s hs).bind fun _ _ alive => At.pure ⟨rfl,alive⟩

/-- Individual Action checking uses every site, including every SpendAuth.
    No aggregate verdict is needed by this lemma or supplied to it. -/
theorem actionGateRefuses {live : World → Prop} {verify accepts session plan observe i j site prepared f}
    (selected : LocalActionCheck.select j = .ok (some site))
    (opened : LocalActionCheck.prepare site = .ok prepared)
    (decision : LocalActionCheck.Decision verify accepts)
    (bad : LocalActionCheck.Refuses accepts true prepared f) (logged : ∀ row, Live live (observe row)) :
    Service live (NU8LocalAction.check verify session plan observe i j)
      (.error (NU8LocalAction.failure j f)) := by
  have failed := bad.individual (who := LocalActionCheck.owner session plan.prepared i) selected opened decision
  simp only [NU8LocalAction.check, failed, NU8LocalAction.reject]
  intro s hs
  exact (logged _ s hs).bind fun _ _ alive => At.pure ⟨rfl,alive⟩

/-- Proof/Binding are still deterministic on the residual route. The gate
    itself performs no SpendAuth, so invalid-member rejection after a
    conditional-positive sample does not follow from this result. -/
theorem actionResidualRefuses {live : World → Prop} {verify accepts session plan observe i j site prepared f}
    (selected : LocalActionCheck.select j = .ok (some site))
    (opened : LocalActionCheck.prepare site = .ok prepared)
    (decision : LocalActionCheck.Decision verify accepts)
    (bad : LocalActionCheck.Refuses accepts false prepared f) (logged : ∀ row, Live live (observe row)) :
    Service live (NU8LocalAction.checkResidual verify session plan observe i j)
      (.error (NU8LocalAction.failure j f)) := by
  have failed := bad.residual (who := LocalActionCheck.owner session plan.prepared i) selected opened decision
  simp only [NU8LocalAction.checkResidual, failed, NU8LocalAction.reject]
  intro s hs
  exact (logged _ s hs).bind fun _ _ alive => At.pure ⟨rfl,alive⟩

/-- On the selected local route the failure comes from the original
    required job and exact interpreter. Logging cannot supply a verdict. -/
theorem recoveryGateRefuses {live : World → Prop} {q c i stop select binary trace}
    (selected : select.mode = .lean) (prepared : Economics.PreparedFrom Digest.sha q c)
    (bad : LateRecovery.Refuses c.job i stop) (logged : ∀ f, Live live (trace.modify f)) :
    Service live (NU8Recovery.selected select binary c.job trace)
      (.error (Economics.LocalRecovery.Refusal.note i stop).failure) := by
  have failed := bad.collect prepared
  unfold Economics.LocalRecovery.collect at failed
  simp only [NU8Recovery.selected, selected, NU8Recovery.Mode.noConfusion, reduceCtorEq, ↓reduceIte,
    true_or, Bool.true_or]
  intro s hs
  apply (logged _ s hs).bind
  intro _ _ alive
  exact At.pure ⟨failed,alive⟩

end Zcash.Runtime.NU8AcceptanceSession
