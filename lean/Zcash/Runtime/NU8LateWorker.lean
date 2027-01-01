module

public import Zcash.Runtime.NU8LateChecks
import all Zcash.Runtime.NU8LateChecks
public import Zcash.Runtime.NU8AttemptCapacityBatch
public import Zcash.Runtime.NU8SourceSupply
public import Zcash.Runtime.NU8LateBatch
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8AttemptCapacityBatch
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8ServeProof
import all Zcash.Experimental.NU8.Acceptance.Ready
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8AcceptanceSession
open Lean Zcash.Experimental.NU8 Acceptance NU8Acceptance
open Zcash.Runtime.Historical NU8Capacity NU8SourceSupply NU8AttemptCapacity

/-- Connect the source authority to the reached provider configuration,
    without treating the result of a checker as an operating condition. -/
structure LateAuthority.Selected (auth : LateAuthority) (p : Providers) (check : ActionCheck) : Prop where
  keys : p.localSapling = some auth.keys
  build : p.scripts.pq.identity = auth.build
  action : auth.check = check

@[no_expose] def lateOrdinaryReader (b : Backend IO) :
    Economics.Candidate → Work → IO (Except Failure (Authorized × Assurance)) := readOrdinary b

@[no_expose] def lateBatchReader (b : BatchBackend IO) :
    Economics.Candidate → Work → IO (Except Failure (Authorized × Assurance)) := readBatch b

/-- The selected stage, with the original mathematical reason and the
    separately reached operating inputs. `checked` is the authorization
    reader (ordinary or batch), not the `Ready` checker. -/
inductive LateStages (b : Backend IO) (checked : (c : Economics.Candidate) → Work →
    IO (Except Failure (Authorized × Assurance))) (q : Scope) (live : World → Prop) : Failure → Prop where
  | effects (prior : LateHeader q c header) (invalid : LateState.EffectsRefusal q c f)
      (delivered : Service live (Header.checkM b.header q c.prepared.block) (.ok header)) : LateStages b checked q live f
  | history (prior : LatePlan q c w) (invalid : LateState.HistoryRefusal q c w trees f)
      (delivered : Service live (Header.checkM b.header q c.prepared.block) (.ok w.header))
      (authorized : Service live (checked c w) (.ok (a, assurance)))
      (built : Service live (ShieldedState.Trees.run b.sapling b.action (saplingContext q b.treeJob c)
        (actionContext q b.treeJob c) w.effects.inputs) (.ok trees)) : LateStages b checked q live f
  | ledgerDisagreement (prior : LatePlan q c w)
      (delivered : Service live (Header.checkM b.header q c.prepared.block) (.ok w.header))
      (authorized : Service live (checked c w) (.ok (a, assurance)))
      (built : Service live (ShieldedState.Trees.run b.sapling b.action (saplingContext q b.treeJob c)
        (actionContext q b.treeJob c) w.effects.inputs) (.ok trees))
      (history : historyFor q c w trees = .ok mmr) (compared : Service live (b.compare mmr) (.ok none))
      (different : q.before.sprout.valueBalance ≠ a.ledger.balances.physical.sprout) :
      LateStages b checked q live (.provider "Sprout ledger disagreement")

inductive OrdinaryLate (b : Backend IO) (q : Scope) (live : World → Prop) (initial : World) : Failure → Prop where
  | stages : LateStages b (lateOrdinaryReader b) q live f → OrdinaryLate b q live initial f
  | collecting (prior : LatePlan q c w)
      (delivered : Service live (Header.checkM b.header q c.prepared.block) (.ok w.header))
      (backend : b = a.backend p (some verify) session rows)
      (supplies : ∀ t, CollectReached b q initial c w.header t → live t →
        ∃ (refs : References live) (input : CollectorOpening live a p (some verify) session c w.plan t),
          SetupWrites refs a ∧ OrdinaryCollectorStop input f) : OrdinaryLate b q live initial f
  | payout (prior : LatePlan q c w)
      (delivered : Service live (Header.checkM b.header q c.prepared.block) (.ok w.header))
      (collected : Service live (b.collect c w.plan) (.ok r))
      (transparent : Transparent.check c.prepared b.build r.scripts r.old = .ok charged)
      (shielded : MixedShielded.finish w.plan r.shielded = .ok ())
      (recovered : Economics.checkRecovery c.job r.recovery = .ok ())
      (unpaid : ¬ Economics.Payouts c.schedule.required c.prepared.proposal.rows) :
      OrdinaryLate b q live initial (.rejected .payout)

inductive BatchLate (b : BatchBackend IO) (q : Scope) (live : World → Prop) (initial : World) : Failure → Prop where
  | stages : LateStages b.ordinary (lateBatchReader b) q live f → BatchLate b q live initial f
  | script {config : BatchSetup} (prior : LatePlan q c w)
      (delivered : Service live (Header.checkM b.ordinary.header q c.prepared.block) (.ok w.header))
      (backend : b = config.backend p session h (some verify) mode)
      (reached : ∀ t, CollectReached b.ordinary q initial c w.header t → live t →
        ∃ (refs : References live), config.Owns refs ∧ BatchScriptRefusal live config p
          (Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan) t f) :
      BatchLate b q live initial f
  | wire {config : BatchSetup} (prior : LatePlan q c w)
      (delivered : Service live (Header.checkM b.ordinary.header q c.prepared.block) (.ok w.header))
      (backend : b = config.backend p session h (some verify) mode)
      (reached : ∀ t, CollectReached b.ordinary q initial c w.header t → live t →
        ∃ (refs : References live), config.Owns refs ∧ BatchCollectorRefusal live config p h verify mode
          (Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan) t f) :
      BatchLate b q live initial f
  | recovery {config : BatchSetup} (prior : LatePlan q c w)
      (delivered : Service live (Header.checkM b.ordinary.header q c.prepared.block) (.ok w.header))
      (backend : b = config.backend p session h (some verify) mode)
      (reached : ∀ t, CollectReached b.ordinary q initial c w.header t → live t →
        ∃ (refs : References live), config.Owns refs ∧ BatchRecoveryRefusal live (refs := refs) config p h verify mode
          (Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan) t i stop) :
      BatchLate b q live initial (noteFailure i stop)
  | payout (prior : LatePlan q c w)
      (delivered : Service live (Header.checkM b.ordinary.header q c.prepared.block) (.ok w.header))
      (collected : let p := Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan
        ∀ t, CollectReached b.ordinary q initial c w.header t → live t →
        At (b.collect p) t (fun out u => live u ∧ ∃ replies charged,
          out = .ok replies ∧ Transparent.check c.prepared b.ordinary.build replies.scripts replies.old = .ok charged ∧
          Batch.finish p replies.shielded = .ok () ∧ Economics.checkRecovery c.job replies.recovery = .ok ()))
      (unpaid : ¬ Economics.Payouts c.schedule.required c.prepared.proposal.rows) :
      BatchLate b q live initial (.rejected .payout)

private theorem LateStages.run {b checked q live f} (stage : LateStages b checked q live f)
    (send : b.send = Digest.send Digest.sha) (marks : ∀ step, Service live (b.milestone step) ()) :
    Service live (validateWithM b q checked) (.error f) := by
  cases stage with
  | effects prior invalid delivered => exact lateEffectsRefuse prior invalid send marks delivered
  | history prior invalid delivered authorized built => exact lateHistoryRefuses prior invalid send marks delivered authorized built
  | ledgerDisagreement prior delivered authorized built history compared different =>
    exact lateLedgerDisagreement prior send marks delivered authorized built history compared different

private theorem OrdinaryLate.run {b q live initial f} (stage : OrdinaryLate b q live initial f)
    (send : b.send = Digest.send Digest.sha) (marks : ∀ step, Service live (b.milestone step) ())
    (alive : live initial) :
    At (validateM b q) initial (fun out t => out = .error f ∧ live t) := by
  cases stage with
  | stages stop => exact stop.run send marks initial alive
  | collecting prior delivered backend supplies =>
    subst b
    apply lateOrdinaryCollectorAt prior send marks delivered _ alive
    intro t reached ht
    obtain ⟨refs, input, writes, stopped⟩ := supplies t reached ht
    exact stopped.realize refs writes ht
  | payout prior delivered collected transparent shielded recovered unpaid =>
    exact lateOrdinaryPayout prior send marks delivered collected transparent shielded recovered unpaid initial alive

private theorem BatchLate.run {b q live initial f} (stage : BatchLate b q live initial f)
    (send : b.ordinary.send = Digest.send Digest.sha) (marks : ∀ step, Service live (b.ordinary.milestone step) ())
    (alive : live initial) :
    At (validateBatchM b q) initial (fun out t => out = .error f ∧ live t) := by
  cases stage with
  | stages stop => exact stop.run send marks initial alive
  | script prior delivered backend supplies =>
    subst b
    apply lateBatchCollectorAt prior send marks delivered _ alive
    intro t reached ht
    obtain ⟨refs, owns, stopped⟩ := supplies t reached ht
    exact stopped.realize refs owns
  | wire prior delivered backend supplies =>
    subst b
    apply lateBatchCollectorAt prior send marks delivered _ alive
    intro t reached ht
    obtain ⟨refs, owns, stopped⟩ := supplies t reached ht
    exact stopped.realize refs owns
  | recovery prior delivered backend supplies =>
    subst b
    apply lateBatchCollectorAt prior send marks delivered _ alive
    intro t reached ht
    obtain ⟨refs, owns, stopped⟩ := supplies t reached ht
    exact stopped.realize prior.header.original owns
  | payout prior delivered collected unpaid =>
    exact lateBatchPayoutAt prior send marks delivered collected unpaid alive

/-- Exactly the reached lifetime hooks: empty before a token is issued,
    otherwise retire that same token, even in a failed/funded attempt. No
    claim, undo or refund is executed on this branch. -/
@[no_expose] def retireLate (config : BatchSetup) : IO Unit := do
  if let some hooks ← config.lifetime.get then hooks.retire

structure LateBatchMode (p : Providers) (check : ActionCheck) (q : Scope) (session : Nat)
    (live : World → Prop) (s : World) (h : NU8BatchOwner.Handle) (mode : Parallel.SpendBatch.Mode)
    (job : Nat) (why : Failure) : Prop where
  selected : BatchSelection p h mode live s
  rounds : ∀ t, NU8BatchOwner.mode h s = .ok (some mode) t → Nonempty (RoundSetup p live t job)
  stages : ∀ entry, NU8BatchOwner.mode h s = .ok (some mode) entry →
    ∀ (config : BatchSetup) u, config.Reached p live q entry job u →
    BatchLate (config.backend p session h (some check) mode) q live u why
  milestone : ∀ (config : BatchSetup) step,
    Service live ((config.backend p session h (some check) mode).ordinary.milestone step) ()
  retire : ∀ entry, NU8BatchOwner.mode h s = .ok (some mode) entry →
    ∀ (config : BatchSetup) u, config.Reached p live q entry job u → Live live (retireLate config)
  report : Live live (NU8BatchOwner.reportDocument h)

structure LateIndividualMode (p : Providers) (check : ActionCheck) (q : Scope) (session : Nat)
    (live : World → Prop) (s : World) (job : Nat) (why : Failure) : Prop where
  selected : Individual p live s
  rounds : ∀ t, Individual.Entered p s t → Nonempty (RoundSetup p live t job)
  stages : ∀ entry, Individual.Entered p s entry →
    ∀ (a : Setup) u, SetupReach p live q entry job a u →
    ∀ rows v, ObservationAt p (some check) u rows v → OrdinaryLate (a.backend p (some check) session rows) q live v why
  milestone : ∀ (a : Setup) rows step, Service live ((a.backend p (some check) session rows).milestone step) ()

structure LateWorkerServices (p : Providers) (check : ActionCheck) (q : Scope) (session : Nat)
    (live : World → Prop) (s : World) (why : Failure) : Prop where
  profile : Profile p q
  mode : (∃ job, LateIndividualMode p check q session live s job why) ∨
    (∃ h mode job, LateBatchMode p check q session live s h mode job why)
  close : Live live (closeRefused p)

set_option maxHeartbeats 1500000 in
private theorem batch_late_worker {p check q session live s h mode job why traces record}
    (profile : LocalProfile p check) (pedersenProfile : Profile p q)
    (effects : Effects p live) (io : LateBatchMode p check q session live s h mode job why)
    (close : Live live (closeRefused p)) (output : RecordOutput live traces record) :
    At (selectedWorker p (some check) session traces record q) s (fun r t => live t ∧ r = .error why) := by
  apply selected_batch profile.actionMode io.selected
  intro u modeRead _
  let round := Classical.choice (io.rounds u modeRead)
  unfold attemptWithAction
  dsimp only
  simp only [profile.noConflict,Bool.false_eq_true,↓reduceIte,id_eq]
  refine At.bind (p := fun j v => j = .ok job ∧ v = round.middle) ⟨_,_,round.sapling,rfl,rfl⟩ ?_
  rintro _ _ ⟨rfl,rfl⟩
  refine At.bind (p := fun j v => j = .ok job ∧ v = round.finish) ⟨_,_,round.action,rfl,rfl⟩ ?_
  rintro _ _ ⟨rfl,rfl⟩
  let s₂ := round.finish
  have l₂ := round.ready
  simp only [BEq.rfl,↓reduceIte]
  apply (At.capture (effects.refs.alloc (#[] : Array Json) s₂ l₂)).bind
  intro sapling s₃ ⟨rS,l₃⟩
  apply (At.capture (effects.refs.alloc (#[] : Array Json) s₃ l₃)).bind
  intro action s₄ ⟨rA,l₄⟩
  apply (At.capture (effects.refs.alloc (#[] : Array String) s₄ l₄)).bind
  intro stages s₅ ⟨rStages,l₅⟩
  apply (At.capture (log_alloc_owned effects.refs _ s₅ l₅)).bind
  intro log s₆ ⟨rLog,fieldsOwned,docsOwned,l₆⟩
  apply (At.capture (effects.refs.alloc (#[] : Array Json) s₆ l₆)).bind
  intro jubjub s₇ ⟨rJ,l₇⟩
  apply (At.capture (effects.refs.alloc (#[] : Array Json) s₇ l₇)).bind
  intro localSapling s₈ ⟨rLS,l₈⟩
  apply (At.capture (effects.refs.alloc (#[] : Array Json) s₈ l₈)).bind
  intro pallas s₉ ⟨rP,l₉⟩
  let a : Setup := ⟨job,sapling,action,stages,log,jubjub,localSapling,pallas⟩
  have allocated : Setup.allocate q job s₂ = .ok a s₉ := by
    unfold Setup.allocate initialLog
    rw [bind_at_ok rS,bind_at_ok rA,bind_at_ok rStages,bind_at_ok rLog,
      bind_at_ok rJ,bind_at_ok rLS,bind_at_ok rP]
    rfl
  have setup : SetupReach p live q u job a s₉ := ⟨⟨round,allocated⟩,rfl⟩
  have limitsLive : Live live (NU8Acceptance.planLimits p (p.workers.getD 1)) := by
    intro w hw
    unfold NU8Acceptance.planLimits
    io_ref effects.refs at w using hw; intro _ v hv
    io_ref effects.refs at v using hv; intro _ z hz
    exact At.pure hz
  apply (At.capture (limitsLive s₉ l₉)).bind
  intro limits s₁₀ ⟨limitsRead,l₁₀⟩
  apply (At.capture (effects.refs.alloc (none : Option NU8Acceptance.BatchLifetime) s₁₀ l₁₀)).bind
  intro lifetime s₁₁ ⟨lifetimeRead,l₁₁⟩
  let config : BatchSetup := ⟨a,limits,lifetime⟩
  have reached : config.Reached p live q u job s₁₁ := ⟨s₉,s₁₀,setup,limitsRead,lifetimeRead⟩
  have sha : (config.backend p session h (some check) mode).ordinary.send = Digest.send Digest.sha := by
    cases hs : p.localPedersen <;> cases ha : p.localSinsemilla <;>
      simp only [BatchSetup.backend,Setup.base,Setup.actionTree,hs,ha,Bool.false_eq_true,↓reduceIte] <;> rfl
  have validation := (io.stages u modeRead config s₁₁ reached).run sha (io.milestone config) l₁₁
  have modified : At (validateBatchM (config.backend p session h (some check) mode) q) s₁₁
      (fun r t => live t ∧ r = .error why) :=
    validation.weaken fun _ _ h => ⟨h.2,h.1⟩
  have run := checked_run pedersenProfile modified
  let result : Except Failure (Ready q) := .error why
  let wrapped : Except (Except Failure (Ready q)) (Except Failure (Ready q)) := .ok result
  apply At.bind (p := fun actual t => actual = wrapped ∧ live t)
  · refine at_finally (p := fun actual t => actual = wrapped ∧ live t) ?_ ?_
    · apply At.bind (p := fun r t => live t ∧ r = .error why)
      · simp only [BatchSetup.backend,config,Setup.base,Setup.actionTree,Setup.observers,
          Setup.pallasEnabled,Setup.workerCollector,Option.map_some] at run ⊢
        exact run
      · intro _ _ ⟨alive,refused⟩
        subst_vars
        exact At.pure ⟨rfl,alive⟩
    · intro v t ⟨same,alive⟩
      have later := io.retire u modeRead config s₁₁ reached t alive
      exact later.weaken fun _ _ h => ⟨same,h⟩
  · intro terminal w ⟨done,hw⟩
    subst terminal
    simp only [wrapped,result,EarlyReturn.runK,io_pure_bind]
    apply (io.report w hw).bind
    intro _ v hv
    io_ref effects.refs at v using hv; intro _ y hy
    io_ref effects.refs at y using hy; intro _ z hz
    io_ref effects.refs at z using hz; intro _ u hu
    io_ref effects.refs at u using hu; intro _ v hv
    have post : result = .error why := rfl
    have cleanup : ErrorCleanup effects.refs p result v := fun _ _ z _ hz => close z hz
    change At (finishAttempt p session p.localSinsemilla (some check) a q traces record result) v _
    exact finish_at effects output .here hv post cleanup

/-- Adjacent stages, refusal cleanup, diagnostic emission and mode selection
    run on the production worker with the original scope. The returned
    world remains available; this theorem does not reset the retained owner. -/
theorem late_worker {p check q session traces record live s why}
    (profile : LocalProfile p check) (effects : Effects p live)
    (services : LateWorkerServices p check q session live s why)
    (output : RecordOutput live traces record) (initial : live s) :
    At (selectedWorker p (some check) session traces record q) s (fun r t => live t ∧ r = .error why) := by
  rcases services.mode with ⟨job, io⟩ | ⟨h,mode,job,io⟩
  · apply selected_ordinary profile.actionMode io.selected initial
    intro entry entered _
    apply ordinary_run profile.noConflict profile.actionMode services.profile effects
      (Classical.choice (io.rounds entry entered)) _ output
    intro a u reached _ rows t observed _ alive
    have stop := (io.stages entry entered a u reached rows t observed).run
      (a.send_eq p (some check) session rows) (io.milestone a rows) alive
    exact stop.weaken fun _ _ ⟨returned,hl⟩ =>
      ⟨hl,returned,fun _ _ w _ hw => services.close w hw⟩
  · exact batch_late_worker profile services.profile effects io services.close output

theorem LateRefusal.worker {auth p check q session traces record live s why}
    (_source : LateRefusal auth q why) (profile : LocalProfile p check) (_authority : auth.Selected p check)
    (effects : Effects p live) (services : LateWorkerServices p check q session live s why)
    (output : RecordOutput live traces record) (initial : live s) :
    At (selectedWorker p (some check) session traces record q) s (fun r t => live t ∧ r = .error why) :=
  late_worker profile effects services output initial

structure LateServices (p : Providers) (check : ActionCheck) (q : Scope) (session : Nat)
    (attempts : Report.Attempts) (execution : Option ExecutionConfig) (s : World) (live : World → Prop)
    (why : Failure) : Prop where
  worker : ∀ record trace u, ObservedCells s record trace u → live u → LateWorkerServices p check q session live u why
  spool : ∀ row t, ObservedAt p (some check) session q s row t execution → live t →
    At (attempts.record row) t (fun accepted u => accepted = true ∧ live u)

/-- The spool entry comes from the actual selected attempt, including its
    reached diagnostic callback, and is written once. The result world is
    the end of that write, not the pre-attempt controller's world. -/
theorem late_refuses_recorded {auth p check q session attempts execution live s why}
    (profile : LocalProfile p check) (source : LateRefusal auth q why) (authority : auth.Selected p check)
    (effects : Effects p live)
    (services : LateServices p check q session attempts execution s live why) (initial : live s) :
    At (observedWorker p (some check) session attempts execution q) s (fun r t => live t ∧ r = .error why ∧
      ∃ row writtenAt, ObservedAt p (some check) session q s row writtenAt execution ∧
        attempts.record row writtenAt = .ok true t) := by
  unfold observedWorker NU8Acceptance.observedCheck
  apply (At.capture (effects.refs.allocOwned (none : Option Report.AttemptRecord) s initial)).bind
  intro record u ⟨created,owned,hu⟩
  apply (At.capture (effects.refs.alloc (#[] : Array Json) u hu)).bind
  intro trace v ⟨traceCreated,hv⟩
  have allocated : ObservedCells s record trace v := ⟨u,created,traceCreated⟩
  have write : RecordOutput live trace (some (record.set ∘ some)) :=
    fun row => effects.refs.write record (some row) owned
  have stopped := source.worker profile authority effects (services.worker record trace v allocated hv) write hv
  apply (At.capture stopped).bind
  intro result w ⟨ran,hl,hr⟩
  apply (At.capture (effects.refs.read record w hl)).bind
  intro seen t ⟨read,ht⟩
  have reached : ObservedAt p (some check) session q s
      (NU8Prefix.withAttemptFields execution (attemptedRow session q result seen)) t execution :=
    ⟨record,trace,v,w,result,seen,allocated,ran,read,rfl⟩
  apply (At.capture (services.spool _ t reached ht)).bind
  intro result finish ⟨written,accepted,available⟩
  subst result
  exact At.pure ⟨available,hr,_,t,reached,written⟩

theorem late_refuses {auth p check q session attempts execution live s why}
    (profile : LocalProfile p check) (source : LateRefusal auth q why) (authority : auth.Selected p check)
    (effects : Effects p live)
    (services : LateServices p check q session attempts execution s live why) (initial : live s) :
    At (observedWorker p (some check) session attempts execution q) s (fun r t => live t ∧ r = .error why) :=
  (late_refuses_recorded profile source authority effects services initial).weaken fun _ _ h => ⟨h.1,h.2.1⟩

end Zcash.Runtime.NU8AcceptanceSession
