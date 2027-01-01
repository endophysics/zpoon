module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8RedJubjubAttempt
import all Zcash.Experimental.NU8.Acceptance.BatchProofs
import Zcash.Runtime.NU8ProtocolPedersen
import all Zcash.Runtime.NU8RedJubjubCollector
import all Zcash.Runtime.NU8BatchWire
import Zcash.Runtime.NU8LocalSaplingProofs
public import Zcash.Experimental.NU8.Acceptance.SaplingLocal
import Zcash.Experimental.NU8.Acceptance.ProtocolEquihashProofs
public import Zcash.Experimental.NU8.Selection.BatchPublication
public import Zcash.Runtime.NU8BatchWireTrace
public import Zcash.Runtime.NU8Acceptance
public import Zcash.Runtime.NU8RedJubjubAttempt
public import Zcash.Experimental.NU8.Acceptance.ActionLocalSelection

public section
namespace Zcash.Runtime.NU8BatchPublication
open Lean Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch
open Zcash.Experimental.NU8.ShieldedState Zcash.Runtime.Historical
open Zcash.Transaction.V7.Shielded.Laws (bind_ok map_ok pure_ok)

abbrev HeaderLaw := NU8RedJubjub.HeaderLaw
abbrev World := ST.Internal.Void IO.RealWorld

/-- Per-attempt allocations recovered from the worker, not inputs to a
second validation. Only the worker readback constructs this configuration. -/
structure Configuration where private mk ::
  job : Nat
  private saplingLog : IO.Ref (Array Json)
  private actionLog : IO.Ref (Array Json)
  private stages : IO.Ref (Array String)
  log : NU8Acceptance.Log
  private saplingSignatures : IO.Ref (Array Json)
  private localSapling : NU8LocalSapling.Trace
  private actionSignatures : IO.Ref (Array Json)
  limits : Parallel.Limits
  private lifetime : IO.Ref (Option NU8Acceptance.BatchLifetime)

private def Configuration.observe (c : Configuration) (p : NU8Acceptance.Providers) :
    NU8RedJubjub.Observers :=
  ⟨fun rows => unless rows.isEmpty do c.saplingSignatures.modify (· ++ rows.toArray.map NU8RedJubjub.render),
   if p.localSinsemilla || p.redpallas.isSome then some (fun rows =>
     unless rows.isEmpty do c.actionSignatures.modify (· ++ rows.toArray.map NU8RedPallas.render)) else none⟩

/-- The selected Sapling gate uses this attempt's key material and trace. -/
def Configuration.saplingGate (c : Configuration) (p : NU8Acceptance.Providers) (plan : Parallel.Plan) :
    Option NU8LocalSapling.Gate :=
  p.localSapling.map fun keys => NU8LocalSapling.check keys plan.owner.session plan.mixed c.localSapling

/-- Bind the underlying backend, the validator's session, and the collector
to the actual attempt's providers, allocations, and live owner. The worker
decomposition below checks this definition against the entered call. -/
def Configuration.backend (c : Configuration) (p : NU8Acceptance.Providers) (session : Nat)
    (h : NU8BatchOwner.Handle) : BatchBackend IO :=
  let observe := c.observe p
  let collect := match p.localSapling with
    | some keys => match p.workers with
      | none => NU8Acceptance.collectWith {NU8Acceptance.ordinaryEngines with
          bundles := NU8LocalSapling.run session none observe keys c.localSapling} p session c.log
      | some workers => fun candidate plan =>
          NU8Acceptance.schedule p session workers c.log candidate plan none (some (keys,observe,c.localSapling))
    | none =>
      if p.localRedJubjub then
        match p.workers with
        | none => NU8Acceptance.collectComparison session observe p session c.log
        | some workers => fun candidate plan => NU8Acceptance.schedule p session workers c.log candidate plan (some observe)
      else
        match p.workers with
        | none => NU8Acceptance.collect p session c.log
        | some workers => fun candidate plan => NU8Acceptance.schedule p session workers c.log candidate plan
  let base : Backend IO := {
    send := Digest.send Digest.sha,
    header := NU8Acceptance.headerExchange p.headerMode p.headerCommand p.headerDeadline session c.log.fields,
    build := p.scripts.pq.identity,
    collect,
    sapling := SaplingTree.exchange p.sapling (some c.saplingLog),
    action := p.action.exchange (some c.actionLog), treeJob := c.job,
    milestone := fun step => c.stages.modify (·.push step),
    compare := fun value => do
      c.log.modify (("history",NU8Acceptance.mmrWire value) :: ·)
      return .ok none }
  let sapling := if p.localPedersen then
    ProtocolPedersen.withLocalTree base (NU8ProtocolPedersen.observe c.saplingLog) else base
  let selected := if p.localSinsemilla then
    ProtocolSinsemilla.withLocalTree sapling (NU8ProtocolSinsemilla.observe c.actionLog) else sapling
  ⟨selected,session,NU8Acceptance.realization p,c.limits,
    NU8Acceptance.collectBatch p h c.log observe c.localSapling c.lifetime⟩

def actionOrdinary (p : NU8Acceptance.Providers) (session job : Nat) (sapling action : IO.Ref (Array Json))
    (stages : IO.Ref (Array String)) (log : NU8Acceptance.Log) (observe : NU8RedJubjub.Observers)
    (trace : NU8LocalSapling.Trace) (check : NU8Acceptance.ActionCheck) : Backend IO :=
  let base : Backend IO := {
    send := Digest.send Digest.sha
    header := NU8Acceptance.headerExchange p.headerMode p.headerCommand p.headerDeadline session log.fields
    build := p.scripts.pq.identity
    collect := NU8Acceptance.collectLocalActions p session log observe trace check
    sapling := SaplingTree.exchange p.sapling (some sapling)
    action := p.action.exchange (some action)
    treeJob := job
    milestone := fun step => stages.modify (·.push step)
    compare := fun value => do
      log.modify (("history",NU8Acceptance.mmrWire value) :: ·)
      return .ok none }
  let withSapling := if p.localPedersen then
    ProtocolPedersen.withLocalTree base (NU8ProtocolPedersen.observe sapling) else base
  if p.localSinsemilla then ProtocolSinsemilla.withLocalTree withSapling (NU8ProtocolSinsemilla.observe action)
    else withSapling

abbrev ActionBatch := Option (NU8Acceptance.ActionCheck × Mode)

def Configuration.backendWith (c : Configuration) (p : NU8Acceptance.Providers) (session : Nat)
    (h : NU8BatchOwner.Handle) (action : ActionBatch) : BatchBackend IO :=
  match action with
  | none => c.backend p session h
  | some (check,mode) =>
    let observe := { c.observe p with action := none }
    ⟨actionOrdinary p session c.job c.saplingLog c.actionLog c.stages c.log observe c.localSapling check,
      session,NU8Acceptance.realization p,c.limits,
      NU8Acceptance.collectBatchWithAction p h c.log observe c.localSapling c.lifetime (some (check,mode))⟩

private def actionRoute (action : ActionBatch) :=
  action.map fun (check,mode) => (check,some mode)

/-- The selected validation result, its actual configured backend, and the
successful claim of the hooks read by the worker immediately afterwards. -/
structure BatchReadback (p : NU8Acceptance.Providers) (session : Nat) (h : NU8BatchOwner.Handle)
    (q : Scope) (out : Ready q) (action : ActionBatch := none) where private mk ::
  configuration : Configuration
  traceLog : IO.Ref (Array Json)
  record : Option (Report.AttemptRecord → IO Unit)
  workerAt : World
  workerDone : World
  entered : World
  validated : World
  claiming : World
  claimed : World
  private hooks : NU8Acceptance.BatchLifetime
  private attempted : NU8Acceptance.attemptWithAction p session traceLog id (some h) (actionRoute action)
    q record workerAt = .ok (.ok out) workerDone
  validation : validateBatchM (configuration.backendWith p session h action) q entered = .ok (.ok out) validated
  private loaded : (configuration.lifetime.get : IO _) validated = .ok (some hooks) claiming
  private claim : hooks.claim claiming = .ok true claimed

abbrev BatchReadback.backend {p session h q out action}
    (a : BatchReadback p session h q out action) : BatchBackend IO :=
  a.configuration.backendWith p session h action

theorem BatchReadback.returned {p session h q out action} (a : BatchReadback p session h q out action) :
    Returned (validateBatchM a.backend q) (.ok out) :=
  ⟨a.entered,a.validated,a.validation⟩

private def lifetimeHooks (h : NU8BatchOwner.Handle) (live : NU8BatchOwner.Token plan) :
    NU8Acceptance.BatchLifetime :=
  ⟨NU8BatchOwner.claim h live,NU8BatchOwner.retire h live⟩

/-- The collector writes these hooks for the token returned by the real
owner's `begin` call. -/
def Configuration.HooksWritten (c : Configuration) (h : NU8BatchOwner.Handle)
    (live : NU8BatchOwner.Token plan) (s t : World) : Prop :=
  (c.lifetime.set (some (lifetimeHooks h live)) : IO Unit) s = .ok () t

/-- The boundary for adequacy of the private lifetime reference: loading
the hooks yields those of this exact token and owner. -/
def Configuration.HooksRead (c : Configuration) (h : NU8BatchOwner.Handle)
    (live : NU8BatchOwner.Token plan) (s t : World) : Prop :=
  (c.lifetime.get : IO _) s = .ok (some (lifetimeHooks h live)) t

theorem BatchReadback.owner_claim {p session h q out plan action} (a : BatchReadback p session h q out action)
    (live : NU8BatchOwner.Token plan) (read : a.configuration.HooksRead h live a.validated a.claiming) :
    NU8BatchOwner.claim h live a.claiming = .ok true a.claimed := by
  unfold Configuration.HooksRead at read
  have same := Option.some.inj (EST.Out.ok.inj (read.symm.trans a.loaded)).1
  simpa only [← same,lifetimeHooks] using a.claim

/-- The actual claim action obtained from the worker's private lifetime cell. -/
def BatchReadback.claimAction {p session h q out} (a : BatchReadback p session h q out) : IO Bool :=
  a.hooks.claim

theorem BatchReadback.claim_returned {p session h q out} (a : BatchReadback p session h q out) :
    a.claimAction a.claiming = .ok true a.claimed :=
  a.claim

theorem BatchReadback.session_eq {p session h q out} (a : BatchReadback p session h q out) :
    a.backend.session = session := by
  rfl

theorem BatchReadback.header_eq {p session h q out} (a : BatchReadback p session h q out) :
    a.backend.ordinary.header =
      NU8Acceptance.headerExchange p.headerMode p.headerCommand p.headerDeadline session a.configuration.log.fields := by
  cases hp : p.localPedersen <;> cases ha : p.localSinsemilla <;>
    simp only [BatchReadback.backend,Configuration.backendWith,Configuration.backend,hp,ha,Bool.false_eq_true,↓reduceIte] <;> rfl

theorem BatchReadback.hash_eq {p session h q out} (a : BatchReadback p session h q out) :
    a.backend.ordinary.send = Digest.send Digest.sha := by
  cases hp : p.localPedersen <;> cases ha : p.localSinsemilla <;>
    simp only [BatchReadback.backend,Configuration.backendWith,Configuration.backend,hp,ha,Bool.false_eq_true,↓reduceIte] <;> rfl

theorem BatchReadback.build_eq {p session h q out} (a : BatchReadback p session h q out) :
    a.backend.ordinary.build = p.scripts.pq.identity := by
  cases hp : p.localPedersen <;> cases ha : p.localSinsemilla <;>
    simp only [BatchReadback.backend,Configuration.backendWith,Configuration.backend,hp,ha,Bool.false_eq_true,↓reduceIte] <;> rfl

set_option linter.auxLemma false in
private theorem finally_at {x : IO α} {cleanup : IO β} {s t : World}
    (ran : tryFinally x cleanup s = .ok a t) : ∃ w, x s = .ok a w := by
  obtain ⟨pair,_,ran,done⟩ := returned_bind
    (x := MonadFinally.tryFinally' x (fun _ => cleanup)) (f := fun p => pure p.1) ran
  have result : pair.1 = a := (EST.Out.ok.inj done).1
  simp only [MonadFinally.tryFinally',instMonadFinallyEIO._aux_1] at ran
  split at ran
  · rename_i value w got
    split at ran
    · have valueEq : value = pair.1 := congrArg Prod.fst (EST.Out.ok.inj ran).1
      exact ⟨w,(valueEq.trans result) ▸ got⟩
    · cases ran
  · split at ran <;> cases ran

set_option maxHeartbeats 800000 in
private theorem checked_attempt_with {p session traces h q out start finish action record}
    (returned : NU8Acceptance.attemptWithAction p session traces id (some h) (actionRoute action)
      q record start = .ok (.ok out) finish) :
    ∃ a : BatchReadback p session h q out action,
      a.traceLog = traces ∧ a.workerAt = start ∧ a.workerDone = finish ∧ a.record = record := by
  have ran := returned
  unfold NU8Acceptance.attemptWithAction at ran
  dsimp only at ran
  by_cases conflict : (p.localRedJubjub && p.localSapling.isSome) = true <;>
    simp only [conflict,↓reduceIte] at ran
  case' pos => cases ran
  obtain ⟨job,_,_,go⟩ := returned_bind ran
  cases job with
  | error e => obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go; cases done
  | ok job =>
    obtain ⟨paired,_,_,go⟩ := returned_bind go
    cases paired with
    | error e => obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go; cases done
    | ok paired =>
      by_cases pairedOk : (job == paired) = true
      · simp only [pairedOk,↓reduceIte] at go
        obtain ⟨sapling,_,_,go⟩ := returned_bind go
        obtain ⟨actionLog,_,_,go⟩ := returned_bind go
        obtain ⟨stages,_,_,go⟩ := returned_bind go
        obtain ⟨log,_,_,go⟩ := returned_bind go
        obtain ⟨saplingSignatures,_,_,go⟩ := returned_bind go
        obtain ⟨checkedSapling,_,_,go⟩ := returned_bind go
        obtain ⟨actionSignatures,_,_,go⟩ := returned_bind go
        obtain ⟨limits,_,_,go⟩ := returned_bind go
        obtain ⟨lifetime,validateAt,_,go⟩ := returned_bind go
        let config : Configuration := ⟨job,sapling,actionLog,stages,log,saplingSignatures,checkedSapling,
          actionSignatures,limits,lifetime⟩
        obtain ⟨terminal,w,claim,tail⟩ := returned_bind go
        have installed : EarlyReturn.runK terminal id id = .ok out := by
          cases terminal with
          | error returned => exact (EST.Out.ok.inj tail).1
          | ok checked =>
            simp only [EarlyReturn.runK] at tail
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- batch budget snapshot
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- batch budget document
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- Action signatures
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- Sapling signatures
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- write the observations
            obtain ⟨result,_,raw,tail⟩ := returned_bind tail
            have same : checked = result := (EST.Out.ok.inj raw).1
            subst result
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- attempt log
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- Sapling operations
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- Action operations
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- stages
            split at tail
            case' isTrue => obtain ⟨_,_,_,tail⟩ := returned_bind tail -- local Sapling diagnostics
            all_goals
              replace tail := NU8RedJubjub.skipPure tail
              cases checked
              case' error => obtain ⟨_,_,_,tail⟩ := returned_bind tail -- close after refusal
              all_goals
                replace tail := NU8RedJubjub.skipPure tail
                obtain ⟨_,_,_,tail⟩ := returned_bind tail -- document fields
                split at tail
                case' h_1 => obtain ⟨_,_,_,tail⟩ := returned_bind tail -- collect compatibility report
                all_goals
                  obtain ⟨_,_,_,last⟩ := returned_bind tail -- report sink
                  exact (EST.Out.ok.inj last).1
        obtain ⟨_,claim⟩ := finally_at claim
        obtain ⟨candidate,validatedWorld,ran,claim⟩ := returned_bind claim
        cases candidate with
        | error f =>
          rw [← (EST.Out.ok.inj claim).1] at installed
          cases installed
        | ok ready =>
          obtain ⟨hooks,u,loaded,claim⟩ := returned_bind claim
          cases hooks with
          | none =>
            rw [← (EST.Out.ok.inj claim).1] at installed
            cases installed
          | some owner =>
            obtain ⟨claimed,v,claimedCall,claim⟩ := returned_bind claim
            cases claimed with
            | false =>
              rw [← (EST.Out.ok.inj claim).1] at installed
              cases installed
            | true =>
              rw [← (EST.Out.ok.inj claim).1] at installed
              have identical : ready = out := Except.ok.inj installed
              subst ready
              have validated := NU8RedJubjub.catch_success ran
              have profile : (if p.localPedersen then ProtocolPedersen.withProfile q
                    (validateBatchM (config.backendWith p session h action) q)
                  else validateBatchM (config.backendWith p session h action) q)
                  validateAt = .ok (.ok out) validatedWorld := by
                cases action with
                | none => exact validated
                | some selected => cases selected; exact validated
              refine ⟨⟨config,traces,record,start,finish,validateAt,validatedWorld,u,v,owner,returned,?_,loaded,claimedCall⟩,
                rfl,rfl,rfl,rfl⟩
              split at profile
              · unfold ProtocolPedersen.withProfile at profile
                split at profile
                · exact profile
                · split at profile <;> cases profile
              · exact profile
      · simp only [pairedOk] at go
        obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go
        cases done

private theorem checked_attempt {p session traces h q out start finish}
    (returned : NU8Acceptance.attemptUsing p session traces id (some h) q start = .ok (.ok out) finish) :
    ∃ a : BatchReadback p session h q out, a.traceLog = traces ∧ a.workerAt = start ∧ a.workerDone = finish := by
  obtain ⟨a,log,start,finish,_⟩ := checked_attempt_with (action := none) (record := none) returned
  exact ⟨a,log,start,finish⟩

private theorem action_batch_record_returned_at {p session traces h q out start finish check mode record}
    (returned : NU8Acceptance.attemptWithAction p session traces id (some h) (some (check,some mode))
      q record start = .ok (.ok out) finish) :
    ∃ a : BatchReadback p session h q out (some (check,mode)),
      a.traceLog = traces ∧ a.workerAt = start ∧ a.workerDone = finish ∧ a.record = record :=
  checked_attempt_with (action := some (check,mode)) returned

private theorem action_batch_returned_at {p session traces h q out start finish check mode}
    (returned : NU8Acceptance.attemptWithAction p session traces id (some h) (some (check,some mode))
      q none start = .ok (.ok out) finish) :
    ∃ a : BatchReadback p session h q out (some (check,mode)),
      a.traceLog = traces ∧ a.workerAt = start ∧ a.workerDone = finish := by
  obtain ⟨a,log,start,finish,_⟩ := action_batch_record_returned_at (record := none) returned
  exact ⟨a,log,start,finish⟩

def selectedAttempt (p : NU8Acceptance.Providers) (session : Nat) (traces : IO.Ref (Array Json)) :
    Retained.Checker IO := NU8Acceptance.attemptSelected p session traces id

def ordinaryAttempt (p : NU8Acceptance.Providers) (session : Nat) (traces : IO.Ref (Array Json)) :
    Retained.Checker IO := NU8Acceptance.attempt p session traces id

def ordinaryAttemptWithRecord (p : NU8Acceptance.Providers) (session : Nat) (traces : IO.Ref (Array Json))
    (record : Option (Report.AttemptRecord → IO Unit)) : Retained.Checker IO :=
  fun q => NU8Acceptance.attemptWithAction p session traces id none none q record

/-- Dispatch with the observation sink used by the live acceptance and
selection workers. -/
def recordedAttempt (p : NU8Acceptance.Providers) (session : Nat) (traces : IO.Ref (Array Json))
    (emit : Report.AttemptRecord → IO Unit) (action : Option NU8Acceptance.ActionCheck) :
    Retained.Checker IO :=
  NU8Acceptance.attemptRecordAuthorized p action session traces emit id

def recordedAcceptanceCheck (p : NU8Acceptance.Providers) (action : Option NU8Acceptance.ActionCheck)
    (session : Nat) (attempts : Report.Attempts) : Retained.Checker IO :=
  NU8Acceptance.observedCheck p action session id attempts

/-- A successful live acceptance check comes from the same ready value
returned before recording the attempt; spool refusal cannot produce it. -/
theorem recorded_acceptance_returned {p action session attempts q out}
    (seen : Returned (recordedAcceptanceCheck p action session attempts q) (.ok out)) :
    ∃ (cell : IO.Ref (Option Report.AttemptRecord)) (traces : IO.Ref (Array Json)),
      Returned (recordedAttempt p session traces (cell.set ∘ some) action q) (.ok out) := by
  obtain ⟨s,t,ran⟩ := seen
  unfold recordedAcceptanceCheck NU8Acceptance.observedCheck at ran
  obtain ⟨cell,_,_,ran⟩ := returned_bind ran
  obtain ⟨traces,u,_,ran⟩ := returned_bind ran
  obtain ⟨checked,v,entered,ran⟩ := returned_bind ran
  obtain ⟨_,_,_,ran⟩ := returned_bind ran
  obtain ⟨spooled,_,_,ran⟩ := returned_bind ran
  cases spooled
  · obtain ⟨_,_,_,ran⟩ := returned_bind ran
    cases ran
  · cases ran
    exact ⟨cell,traces,u,v,entered⟩

/-- This is the entered opt-in arm of `selectedAttempt`, not a second
implementation or a worker available without a live owner. -/
def batchAttempt (p : NU8Acceptance.Providers) (session : Nat) (traces : IO.Ref (Array Json))
    (h : NU8BatchOwner.Handle) : Retained.Checker IO := NU8Acceptance.attemptUsing p session traces id (some h)

def batchAttemptWithRecord (p : NU8Acceptance.Providers) (session : Nat) (traces : IO.Ref (Array Json))
    (h : NU8BatchOwner.Handle) (record : Option (Report.AttemptRecord → IO Unit)) : Retained.Checker IO :=
  fun q => NU8Acceptance.attemptWithAction p session traces id (some h) none q record

theorem BatchReadback.attempt_returned {p session h q out} (a : BatchReadback p session h q out) :
    batchAttemptWithRecord p session a.traceLog h a.record q a.workerAt =
      .ok (.ok out) a.workerDone :=
  a.attempted

theorem batch_returned_at {p session traces h q out start finish}
    (ok : batchAttempt p session traces h q start = .ok (.ok out) finish) :
    ∃ a : BatchReadback p session h q out, a.traceLog = traces ∧ a.workerAt = start ∧ a.workerDone = finish :=
  checked_attempt ok

theorem batch_returned {p session traces h q out}
    (ok : Returned (batchAttempt p session traces h q) (.ok out)) :
    Nonempty (BatchReadback p session h q out) := by
  obtain ⟨_,_,ran⟩ := ok
  obtain ⟨a,_,_,_⟩ := batch_returned_at ran
  exact ⟨a⟩

/-- The plan, header, typed answers and state construction reached by the
configured backend that actually validated the child. -/
structure Reached {p session h q out action} (run : BatchReadback p session h q out action) where
  candidate : Economics.Candidate
  work : Work
  reply : Header.Reply
  authorized : Authorized
  trees : TreesAt
  history : MMR
  answers : Batch.Answers (Parallel.Plan.ofPrepared run.backend.session run.backend.realization
    run.backend.limits candidate work.plan)
  stages : ObservedStages run.backend.ordinary q out candidate work reply authorized trees history
  collected : Returned (run.backend.collect _) (.ok answers)
  authorization : authorizeBatch run.backend.ordinary.build _ answers = .ok authorized
  assurance : out.assurance = ⟨answers.entries,answers.audited,answers.entries_positive⟩

theorem BatchReadback.reached {p session h q out action} (a : BatchReadback p session h q out action) :
    Nonempty (Reached a) := by
  obtain ⟨c,w,reply,auth,trees,history,r,stages,collected,authorization,assurance⟩ :=
    validateBatchIO_steps a.returned
  exact ⟨⟨c,w,reply,auth,trees,history,r,stages,collected,authorization,assurance⟩⟩

private theorem withTransparent_returned {engine p session log candidate α}
    {next : NU8Transparent.Collected → IO (Except Failure α)} {value}
    (ran : Returned (NU8Acceptance.withTransparent engine p session log candidate next) (.ok value)) :
    ∃ t, Returned (next t) (.ok value) := by
  obtain ⟨s,t,ran⟩ := ran
  suffices all : NU8RedJubjub.Returns (NU8Acceptance.withTransparent engine p session log candidate next) s
      (fun result => result = .ok value → ∃ t, Returned (next t) (.ok value)) from all _ _ ran rfl
  unfold NU8Acceptance.withTransparent
  dsimp only
  split
  · refine NU8RedJubjub.bindIO ?_; intro _ _
    refine NU8RedJubjub.bindIO ?_; intro _ _
    refine NU8RedJubjub.bindIO ?_; intro a _
    cases a with
    | error e =>
      cases e
      case' oldResource => refine NU8RedJubjub.bindIO ?_; intro _ _
      all_goals exact NU8RedJubjub.ret (fun no => nomatch no)
    | ok observed =>
      dsimp only
      split
      case' isFalse => refine NU8RedJubjub.bindIO ?_; intro _ _
      all_goals
        refine NU8RedJubjub.bindIO ?_; intro _ _
        refine NU8RedJubjub.bindIO ?_; intro _ _
        split
        · exact NU8RedJubjub.ret (fun no => nomatch no)
        · intro result w returned rfl
          exact ⟨_,_,w,returned⟩
  · exact NU8RedJubjub.ret (fun no => nomatch no)

/-- The reached wire call returned the shielded answers used by authorization.
The owner token used by this call is the one the collector installed for
the worker's final claim. The world indices retain ordering of begin, hook
installation and collection without assuming an IO.Ref or mutex model. -/
structure WireReached (p : NU8Acceptance.Providers) (h : NU8BatchOwner.Handle) (config : Configuration)
    (plan : Parallel.Plan) (rows : List (Batch.Reply plan)) where
  live : NU8BatchOwner.Token plan
  limits : NU8MixedShieldedWire.Limits
  trace : IO.Ref (List Json)
  full : NU8BatchWire.ExtraCheck
  residual : NU8BatchWire.ExtraCheck
  beginAt : World
  installAt : World
  wireAt : World
  wireDone : World
  began : NU8BatchOwner.begin h plan beginAt = .ok live installAt
  installed : config.HooksWritten h live installAt wireAt
  answered : NU8BatchWire.run h live limits p.shielded trace full residual
    (config.saplingGate p plan) wireAt = .ok (.ok rows) wireDone

abbrev WireReached.saplingGate {p h config plan rows} (_ : WireReached p h config plan rows) :
    Option NU8LocalSapling.Gate := config.saplingGate p plan

private theorem collected_wire {p h config plan r}
    (ok : Returned (NU8Acceptance.collectBatch p h config.log (config.observe p) config.localSapling config.lifetime plan)
      (.ok r)) : Nonempty (WireReached p h config plan r.shielded) := by
  unfold NU8Acceptance.collectBatch NU8Acceptance.collectBatchWithAction at ok
  dsimp only at ok
  split at ok
  case' h_2 =>
    obtain ⟨s,_,ok⟩ := ok
    obtain ⟨_,u,_,afterPool⟩ := returned_bind ok
    obtain ⟨v,used⟩ := finally_at afterPool
    have ok : Returned _ (Except.ok r : Except Failure (Batch.Answers plan)) := ⟨u,v,used⟩
  all_goals
    obtain ⟨_,s,t,ok⟩ := withTransparent_returned ok
    obtain ⟨trace,_,_,ok⟩ := returned_bind ok
    obtain ⟨limits,beginAt,_,ok⟩ := returned_bind ok
    split at ok
    case' isFalse => obtain ⟨_,beginAt,_,ok⟩ := returned_bind ok
  all_goals
    obtain ⟨live,installAt,began,ok⟩ := returned_bind ok
    obtain ⟨⟨⟩,wireAt,installed,ok⟩ := returned_bind ok
    obtain ⟨result,wireDone,answered,ok⟩ := returned_bind ok
    obtain ⟨rows,_,_,ok⟩ := returned_bind ok
    cases result with
    | error f =>
      by_cases empty : rows.isEmpty = true <;> simp only [empty,↓reduceIte] at ok
      · cases ok
      · obtain ⟨⟨⟩,_,_,done⟩ := returned_bind ok
        cases done
    | ok shielded =>
      obtain ⟨⟨⟩,_,_,ok⟩ := returned_bind ok
      replace ok := NU8RedJubjub.skipPure ok
      obtain ⟨_,_,_,ok⟩ := returned_bind ok
      obtain ⟨recovery,_,_,ok⟩ := returned_bind ok
      obtain ⟨_,_,_,ok⟩ := returned_bind ok
      obtain ⟨_,_,_,ok⟩ := returned_bind ok
      cases recovery with
      | error e => cases ok
      | ok _ =>
        cases (EST.Out.ok.inj ok).1
        exact ⟨⟨live,limits,trace,_,_,beginAt,installAt,wireAt,wireDone,began,installed,answered⟩⟩

/-- The selected charged wire returned these very replies under the live
token whose claim was installed in this attempt's lifetime cell. -/
structure ActionWireReached (p : NU8Acceptance.Providers) (h : NU8BatchOwner.Handle) (config : Configuration)
    (check : NU8Acceptance.ActionCheck) (mode : Mode) (plan : Parallel.Plan)
    (rows : List (Batch.Reply plan)) where
  live : NU8BatchOwner.Token plan
  limits : NU8MixedShieldedWire.Limits
  trace : IO.Ref (List Json)
  full : NU8BatchWire.ExtraCheck
  residual : NU8BatchWire.ExtraCheck
  observe : NU8LocalAction.Observer
  beginAt : World
  installAt : World
  wireAt : World
  wireDone : World
  began : NU8BatchOwner.beginSelected h plan mode beginAt = .ok (.ok live) installAt
  installed : config.HooksWritten h live installAt wireAt
  answered : NU8BatchWire.runLocalAction h live limits p.shielded trace full residual
    (config.saplingGate p plan) check observe wireAt = .ok (.ok rows) wireDone
  selected : ActionLocalSelection.checkBatch mode plan rows = .ok ()

private theorem collected_action_wire {p h config plan r check mode}
    (ok : Returned (NU8Acceptance.collectBatchWithAction p h config.log { config.observe p with action := none }
      config.localSapling config.lifetime (some (check,mode)) plan) (.ok r)) :
    Nonempty (ActionWireReached p h config check mode plan r.shielded) := by
  unfold NU8Acceptance.collectBatchWithAction at ok
  dsimp only at ok
  split at ok
  case' h_2 =>
    obtain ⟨s,_,ok⟩ := ok
    obtain ⟨_,u,_,afterPool⟩ := returned_bind ok
    obtain ⟨v,used⟩ := finally_at afterPool
    have ok : Returned _ (Except.ok r : Except Failure (Batch.Answers plan)) := ⟨u,v,used⟩
  all_goals
    obtain ⟨_,s,t,ok⟩ := withTransparent_returned ok
    obtain ⟨trace,_,_,ok⟩ := returned_bind ok
    obtain ⟨limits,beginAt,_,ok⟩ := returned_bind ok
    split at ok
    case' isFalse => obtain ⟨_,beginAt,_,ok⟩ := returned_bind ok
  all_goals
    obtain ⟨begun,installAt,began,ok⟩ := returned_bind ok
    cases begun with
    | error => cases ok
    | ok live =>
      obtain ⟨⟨⟩,wireAt,installed,ok⟩ := returned_bind ok
      obtain ⟨raw,wireDone,answered,ok⟩ := returned_bind ok
      let joined := raw.bind fun rows => (ActionLocalSelection.checkBatch mode plan rows).map fun _ => rows
      change (((pure joined : IO (Except Failure (List (Batch.Reply plan)))) >>= _) :
        IO (Except Failure (Batch.Answers plan))) wireDone = .ok (.ok r) t at ok
      replace ok := NU8RedJubjub.skipPure ok
      obtain ⟨rows,_,_,ok⟩ := returned_bind ok
      cases decision : joined with
      | error f =>
        simp only [decision] at ok
        by_cases empty : rows.isEmpty = true <;> simp only [empty,↓reduceIte] at ok
        · cases ok
        · obtain ⟨⟨⟩,_,_,done⟩ := returned_bind ok
          cases done
      | ok shielded =>
        simp only [decision] at ok
        change (raw >>= fun rows => (fun _ => rows) <$> ActionLocalSelection.checkBatch mode plan rows) =
          .ok shielded at decision
        rw [bind_ok] at decision
        obtain ⟨used,usedEq,decided⟩ := decision
        have accepted : ActionLocalSelection.checkBatch mode plan used = .ok () ∧ used = shielded := by
          cases checked : ActionLocalSelection.checkBatch mode plan used with
          | error => simp [checked,Functor.map,Except.map] at decided
          | ok unit =>
            cases unit
            exact ⟨rfl,by simpa [checked,Functor.map,Except.map] using decided⟩
        obtain ⟨selected,rfl⟩ := accepted
        rw [usedEq] at answered
        obtain ⟨⟨⟩,_,_,ok⟩ := returned_bind ok
        replace ok := NU8RedJubjub.skipPure ok
        obtain ⟨_,_,_,ok⟩ := returned_bind ok
        obtain ⟨recovery,_,_,ok⟩ := returned_bind ok
        obtain ⟨_,_,_,ok⟩ := returned_bind ok
        obtain ⟨_,_,_,ok⟩ := returned_bind ok
        cases recovery with
        | error e => cases ok
        | ok _ =>
          cases (EST.Out.ok.inj ok).1
          exact ⟨⟨live,limits,trace,_,_,_,beginAt,installAt,wireAt,wireDone,began,installed,answered,selected⟩⟩

theorem Reached.action_wire {p session h q out check mode}
    {a : BatchReadback p session h q out (some (check,mode))} (r : Reached a) :
    Nonempty (ActionWireReached p h a.configuration check mode _ r.answers.shielded) :=
  collected_action_wire r.collected

theorem Reached.wire {p session h q out} {a : BatchReadback p session h q out} (r : Reached a) :
    Nonempty (WireReached p h a.configuration _ r.answers.shielded) :=
  collected_wire r.collected

private theorem WireReached.local_checked {p h config plan rows} (w : WireReached p h config plan rows)
    (selected : p.localSapling = some keys) {i j}
    (jobAt : plan.shielded[i]? = some j) (sapling : j.pool = .sapling) :
    ∃ e, rows[i]? = some (.individual (.localSapling e) false) ∧
      LocalSaplingCheck.run keys (LocalSaplingCheck.owner plan.owner.session plan.mixed.prepared i) j =
        .ok (some e) := by
  obtain ⟨_,reached⟩ := NU8BatchWire.wire_returned w.answered
  simp only [Configuration.saplingGate,selected,Option.map_some] at reached
  obtain ⟨_,row,_,_,ran⟩ := reached.local_at jobAt sapling
  obtain ⟨e,rfl,checked⟩ := NU8LocalSapling.checked ran sapling
  exact ⟨e,row,checked⟩

theorem Reached.locals {p session h q out} {a : BatchReadback p session h q out}
    (r : Reached a) :
    out.localSapling = r.answers.shielded.filterMap Batch.Reply.local? := by
  have authorized := r.authorization
  simp only [authorizeBatch,authorizeWith,bind_ok,map_ok,pure_ok] at authorized
  obtain ⟨_,_,⟨⟩,_,_,_,issued⟩ := authorized
  exact r.stages.locals.trans (congrArg Authorized.localSapling issued).symm

theorem Reached.actions {p session h q out action} {a : BatchReadback p session h q out action}
    (r : Reached a) : out.localActions = r.answers.shielded.filterMap Batch.Reply.action? :=
  r.stages.actions.trans (authorizeBatch_actions r.authorization)

theorem Reached.usedActions {p session h q out check mode}
    {a : BatchReadback p session h q out (some (check,mode))} (r : Reached a) :
    ActionLocalSelection.Used out session r.work.plan r.answers.counterfactual.shielded := by
  obtain ⟨wire⟩ := r.action_wire
  exact ActionLocalSelection.used_batch wire.selected r.actions

theorem Reached.action_checker {p session h q out check mode}
    {a : BatchReadback p session h q out (some (check,mode))} (r : Reached a)
    {row evidence} (hit : row ∈ r.answers.shielded) (checked : row.action? = some evidence) :
    evidence.residual.checker = check := by
  obtain ⟨wire⟩ := r.action_wire
  exact NU8BatchWire.runLocalAction_checker wire.answered hit checked

theorem Reached.audit_empty {p session h q out check}
    {a : BatchReadback p session h q out (some (check,.strict))} (r : Reached a) :
    out.batch = [] := by
  obtain ⟨wire⟩ := r.action_wire
  simp [Ready.batch,Assurance.batch,r.assurance,Batch.Answers.entries,
    ActionLocalSelection.audit_no_entries wire.selected]

/-- Strict checking discharges the new edge's SpendAuth, not authorization
already retained on the actual parent path. -/
theorem Reached.audit_keeps_ancestor {p session h} {parent : Selection.Image} {generation source out check}
    {a : BatchReadback p session h (scope parent.phase.view generation source) out (some (check,.strict))}
    (r : Reached a) :
    (Selection.extend parent generation source out).batchEntries = parent.batchEntries := by
  have empty : out.assurance.entries = [] := by
    have audit := r.audit_empty
    simpa [Ready.batch, Assurance.batch] using audit
  simp [Selection.extend, Selection.Image.batchEntries, empty]

/-- The locally checked row is included in the published evidence at its
actual candidate/position, after the owner's association gate in `Ready`. -/
theorem Reached.local_owner {p session h q out} {a : BatchReadback p session h q out}
    (r : Reached a) {i j reply e}
    (jobAt : (MixedShielded.jobs r.work.plan)[i]? = some j)
    (replyAt : r.answers.shielded[i]? = some reply) (localEvidence : reply.local? = some e) :
    e ∈ out.localSapling ∧
      e.owner = LocalSaplingCheck.owner e.owner.session r.work.plan.prepared i ∧
      LocalSaplingCheck.select j = .ok (some e.site) := by
  have checked := MixedShielded.owners_at (Batch.finish_owners (Batch.authorize_checked r.authorization))
    jobAt replyAt
  simp only [Nat.zero_add,localEvidence,MixedShielded.owned,Bool.and_eq_true,decide_eq_true_eq] at checked
  rw [r.locals]
  exact ⟨List.mem_filterMap.mpr ⟨reply,List.mem_of_getElem? replyAt,localEvidence⟩,
    checked.1,LocalSaplingCheck.Evidence.selected checked.2⟩

/-- For each scheduled Sapling position, publish exactly the owned evidence
produced by the selected gate, not evidence supplied by a native provider. -/
theorem Reached.localSapling {p session h q out} {a : BatchReadback p session h q out}
    (r : Reached a) (selected : p.localSapling = some keys) {i j}
    (jobAt : (MixedShielded.jobs r.work.plan)[i]? = some j) (sapling : j.pool = .sapling) :
    ∃ e, e ∈ out.localSapling ∧ r.answers.shielded[i]? = some (.individual (.localSapling e) false) ∧
      LocalSaplingCheck.run keys (LocalSaplingCheck.owner session r.work.plan.prepared i) j = .ok (some e) := by
  obtain ⟨wire⟩ := r.wire
  obtain ⟨e,row,checked⟩ := wire.local_checked selected jobAt sapling
  exact ⟨e,(r.local_owner jobAt row rfl).1,row,checked⟩

/-- Provider obligations for the local-only batch route. Sapling calls are
not in this interface; scripts, recovery, and Action primitives still are. -/
structure LocalBatchBoundary (m : Meaning) (build : Authorization.PQ.Build) (p : Parallel.Plan)
    (r : Batch.Answers p) : Prop where
  scripts : Transparent.Truthful m.transparent build r.scripts r.old
  recovery : Economics.truthful m.recovery r.recovery
  calls : ∀ (i : Nat) (j : MixedShielded.Job) (e : MixedShielded.Evidence),
    p.shielded[i]? = some j → (r.shielded.map Batch.Reply.observed)[i]? = some e →
    j.pool ≠ .sapling → ∀ receipt ∈ e.receipts, receipt.accepted = true → m.shielded.meaning j receipt.call
  folds : ∀ (i : Nat) (j : MixedShielded.Job) (e : MixedShielded.Evidence),
    p.shielded[i]? = some j → (r.shielded.map Batch.Reply.observed)[i]? = some e →
    j.pool ≠ .sapling → j.BindingFold m.group e
  encoding : ∀ (i : Nat) (j : MixedShielded.Job) (e : Batch.Reply p),
    p.shielded[i]? = some j → r.shielded[i]? = some e →
    j.pool ≠ .sapling → j.EphemeralMeaning
  spend : ∀ member : Member,
    Zcash.Primitives.RedPallas.Valid .spendAuth member.key.toWireBytes member.message.val member.signature →
      m.shielded.actionSignature .ironwood member.key member.message member.signature

private theorem sapling_no_residual {j : MixedShielded.Job} {group e} (pool : j.pool = .sapling) :
    j.BindingFold group e ∧ j.EphemeralMeaning := by
  cases j with
  | old r which =>
    cases which <;>
      simp only [MixedShielded.Job.pool,MixedShielded.Job.BindingFold,MixedShielded.Job.KeyFold,
        MixedShielded.Job.EphemeralMeaning] at pool ⊢
    all_goals first | exact ⟨trivial,trivial⟩ | cases pool
  | modern j =>
    cases bundle : j.bundle <;>
      simp only [MixedShielded.Job.pool,MixedShielded.Job.BindingFold,MixedShielded.Job.KeyFold,
        MixedShielded.Job.EphemeralMeaning,bundle] at pool ⊢
    · exact ⟨trivial,trivial⟩
    · rename_i b
      cases h : b.pool <;> rw [h] at pool <;> cases pool

private theorem LocalBatchBoundary.residual {m} {p : NU8Acceptance.Providers} {h} {config : Configuration}
    {plan answers}
    (laws : LocalBatchBoundary m p.scripts.pq.identity plan answers)
    (selected : p.localSapling = some keys)
    (collected : Returned (NU8Acceptance.collectBatch p h config.log (config.observe p) config.localSapling
      config.lifetime plan) (.ok answers)) :
    SaplingLocal.BatchResidual m p.scripts.pq.identity plan answers := by
  refine ⟨laws.scripts,laws.recovery,?_,?_,?_,laws.spend⟩
  · intro i j e jobAt evidenceAt native
    have pool : j.pool ≠ .sapling := by
      intro sapling
      obtain ⟨wire⟩ := collected_wire collected
      obtain ⟨a,row,_⟩ := wire.local_checked selected jobAt sapling
      rw [List.getElem?_map,row] at evidenceAt
      cases Option.some.inj evidenceAt
      cases native
    exact ⟨pool,laws.calls _ _ _ jobAt evidenceAt pool⟩
  · intro i j e jobAt atE
    by_cases pool : j.pool = .sapling
    · exact (sapling_no_residual pool).1
    · exact laws.folds i j e jobAt atE pool
  · intro i j e jobAt atE
    by_cases pool : j.pool = .sapling
    · exact (sapling_no_residual (group := m.group) (e := e.observed) pool).2
    · exact laws.encoding i j e jobAt atE pool

/-- Each used aggregate certificate came from an actual `run` on the same
owner/token, with the exact indexed positive returned by the wire loop. -/
theorem WireReached.owner_returned {p h config plan rows} (w : WireReached p h config plan rows)
    {group : Batch.Group plan} {residual : Batch.Residual} {cert : Positive group}
    (seen : .aggregate group residual cert ∈ rows) :
    Returned (NU8BatchOwner.run h w.live group) (.ok (.inr cert)) := by
  obtain ⟨_, reached⟩ := NU8BatchWire.wire_returned w.answered
  exact reached.owner_returned seen

/-- Every used row/request pair belongs to a positive returned by the live
owner on this candidate. This is the owner-call input to the ledger
adequacy theorem, not an assertion about an arbitrary actor snapshot. -/
theorem WireReached.entry_returned {p h config plan rows} (w : WireReached p h config plan rows)
    {entry : OwnedEntry} (found : entry ∈ rows.flatMap Batch.Reply.entries) :
    ∃ (group : Batch.Group plan) (cert : Positive group), entry ∈ cert.entries ∧
      Returned (NU8BatchOwner.run h w.live group) (.ok (.inr cert)) := by
  obtain ⟨answer,seen,member⟩ := List.mem_flatMap.mp found
  cases answer with
  | individual => simp [Batch.Reply.entries] at member
  | aggregate group residual cert => exact ⟨group,cert,member,w.owner_returned seen⟩
  | localAggregate =>
    obtain ⟨_,reached⟩ := NU8BatchWire.wire_returned w.answered
    exact (reached.no_localAggregate seen).elim

/-- Each observation in the retained conditional journal is associated with
the actual typed owner's successful aggregate, on the same invocation. -/
theorem ActionWireReached.entry_returned {p h config check mode plan rows}
    (w : ActionWireReached p h config check mode plan rows) {entry : OwnedEntry}
    (found : entry ∈ rows.flatMap Batch.Reply.entries) :
    ∃ (group : Batch.Group plan) (cert : Positive group), entry ∈ cert.entries ∧
      Returned (NU8BatchOwner.runChecked h w.live group) (.ok (.inr cert)) := by
  obtain ⟨answer,seen,member⟩ := List.mem_flatMap.mp found
  rcases ActionLocalSelection.checkBatch_reply w.selected seen with ⟨_,_,rfl,_⟩ | ⟨g,a,cert,_,rfl⟩
  · simp [Batch.Reply.entries] at member
  · exact ⟨g,cert,member,NU8BatchWire.runLocalAction_owner_returned w.answered seen⟩

theorem Reached.action_entries {p session h q out check mode}
    {a : BatchReadback p session h q out (some (check,mode))} (r : Reached a) :
    ∃ w : ActionWireReached p h a.configuration check mode _ r.answers.shielded,
      (a.configuration.HooksRead h w.live a.validated a.claiming →
        NU8BatchOwner.claim h w.live a.claiming = .ok true a.claimed) ∧
      ∀ entry ∈ out.assurance.entries,
        ∃ (group : Batch.Group _) (cert : Positive group), entry ∈ cert.entries ∧
          Returned (NU8BatchOwner.runChecked h w.live group) (.ok (.inr cert)) := by
  obtain ⟨w⟩ := r.action_wire
  refine ⟨w,a.owner_claim w.live,fun entry found => w.entry_returned ?_⟩
  simpa only [r.assurance,Batch.Answers.entries] using found

theorem Reached.owner_entries {p session h q out} {a : BatchReadback p session h q out}
    (r : Reached a) :
    ∃ w : WireReached p h a.configuration _ r.answers.shielded,
      ∀ entry ∈ out.assurance.entries,
        ∃ (group : Batch.Group _) (cert : Positive group), entry ∈ cert.entries ∧
          Returned (NU8BatchOwner.run h w.live group) (.ok (.inr cert)) := by
  obtain ⟨w⟩ := r.wire
  refine ⟨w,fun entry found => w.entry_returned ?_⟩
  simpa only [r.assurance,Batch.Answers.entries] using found

theorem Reached.header_returned {p session h q out} {a : BatchReadback p session h q out}
    (r : Reached a) :
    Returned (NU8Acceptance.headerExchange p.headerMode p.headerCommand p.headerDeadline session a.configuration.log.fields
      (Header.request q r.candidate.prepared.block)) r.reply :=
  a.header_eq ▸ r.stages.observedHeader

private theorem Reached.header_sound {m : Meaning} {p session h q out} {a : BatchReadback p session h q out}
    (r : Reached a) (law : HeaderLaw m.equihash p.headerMode p.headerCommand p.headerDeadline) :
    ∀ owner, r.reply = .result owner true → m.equihash owner := by
  intro owner positive
  have planned := r.stages.plan
  simp only [beginChecks,beginWithHeader,bind_ok,map_ok,pure_ok] at planned
  obtain ⟨record,checked,_⟩ := planned
  have same : owner = Header.request q r.candidate.prepared.block := by
    by_contra foreign
    change (match Header.prepare q r.candidate.prepared.block with
      | .error f => Except.error f
      | .ok header => Header.complete (Header.request q r.candidate.prepared.block) header r.reply) =
      .ok record at checked
    cases entered : Header.prepare q r.candidate.prepared.block with
    | error _ => rw [entered] at checked; cases checked
    | ok _ => simp [entered,positive,Header.complete,foreign] at checked
  subst owner
  exact law session a.configuration.log.fields _ (positive ▸ r.header_returned)

/-- Primitive meaning only for the selected header exchange and the reached
typed collection and tree construction. No law about a replacement backend
or a counterfactual individual IO response is needed. -/
structure Semantics (m : Meaning) {p session h q out} {a : BatchReadback p session h q out}
    (r : Reached a) : Prop where
  sha : m.sha = Digest.sha
  header : HeaderLaw m.equihash p.headerMode p.headerCommand p.headerDeadline
  observations : Batch.Boundary m p.scripts.pq.identity _ r.answers
  trees : Trees.construct m.pedersen m.sinsemilla r.work.effects.inputs = .ok r.trees

private theorem BatchReadback.hashes {m : Meaning} {p session h q out}
    (a : BatchReadback p session h q out) (sha : m.sha = Digest.sha) :
    Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job a.backend.ordinary.send) := by
  rw [sha,a.hash_eq]
  exact Digest.truth Digest.sha q.input.job

private theorem withTempFile_at {f : IO.FS.Handle → System.FilePath → IO α}
    (ran : IO.FS.withTempFile f s = .ok a t) :
    ∃ handle path u v, f handle path u = .ok a v := by
  unfold IO.FS.withTempFile at ran
  obtain ⟨⟨handle,path⟩,u,_,next⟩ := returned_bind ran
  obtain ⟨v,used⟩ := finally_at next
  exact ⟨handle,path,u,v,used⟩

private theorem native_header_owner {command deadline log demand owner}
    (returned : Returned (NU8Acceptance.equihash command deadline log demand) (.result owner true)) :
    owner = demand := by
  obtain ⟨s,t,ran⟩ := returned
  unfold NU8Acceptance.equihash at ran
  dsimp only at ran
  obtain ⟨_,_,_,ran⟩ := returned_bind ran
  obtain ⟨_,_,_,ran⟩ := returned_bind ran
  obtain ⟨_,_,caught,done⟩ := returned_bind ran
  change EST.tryCatch _ (fun _ => EST.pure (Except.error (Header.Reply.operational "Equihash spool")))
    _ = _ at caught
  simp only [EST.tryCatch] at caught
  split at caught
  case' h_2 => cases caught; cases done
  rename_i returned finish used
  cases caught
  obtain ⟨reply,_,used,tag⟩ := returned_bind used
  cases tag
  have same : reply = .result owner true := (EST.Out.ok.inj done).1
  obtain ⟨_,_,_,_,used⟩ := withTempFile_at (same ▸ used)
  obtain ⟨_,_,_,_,used⟩ := withTempFile_at used
  obtain ⟨_,_,_,used⟩ := returned_bind used -- request
  obtain ⟨_,_,_,used⟩ := returned_bind used -- flush
  obtain ⟨sent,_,_,used⟩ := returned_bind used
  cases sent with
  | error err =>
    by_cases capability : err = "capability"
    · subst err; cases used
    by_cases timeout : err = "timeout"
    · subst err; cases used
    by_cases limit : err = "limit"
    · subst err; cases used
    by_cases cancelled : err = "cancelled"
    · subst err; cases used
    by_cases retirement : err = "retirement"
    · subst err; cases used
    simp only [capability,timeout,limit,cancelled,retirement] at used
    cases used
  | ok unit =>
    cases unit
    obtain ⟨body,_,_,used⟩ := returned_bind used
    cases decoded : Json.parse body with
    | error err => simp only [decoded] at used; cases used
    | ok j =>
      simp only [decoded] at used
      obtain ⟨_,_,_,used⟩ := returned_bind used
      cases echoed : j.getObjVal? "request" with
      | error err => simp only [echoed] at used; cases used
      | ok echo =>
        simp only [echoed] at used
        cases valid : j.getObjValAs? Bool "valid" with
        | error err => simp only [valid] at used; cases used
        | ok bit =>
          simp only [valid] at used
          split at used
          · cases used
          · exact (Header.Reply.result.inj (EST.Out.ok.inj used).1).1.symm

private theorem header_owner {mode command deadline session log demand owner}
    (returned : Returned (NU8Acceptance.headerExchange mode command deadline session log demand) (.result owner true)) :
    owner = demand := by
  cases mode with
  | native => exact native_header_owner returned
  | lean => exact (ProtocolEquihash.exchange_io_sound returned).1
  | comparison =>
    unfold NU8Acceptance.headerExchange at returned
    exact (ProtocolEquihash.compare_io_sound returned).1

/-- Residual semantic laws on the actual worker's configured backend. -/
structure LocalSemantics (m : Meaning) {p session h q out} (a : BatchReadback p session h q out) : Prop where
  sha : m.sha = Digest.sha
  header : HeaderLaw m.equihash p.headerMode p.headerCommand p.headerDeadline
  trees : ∀ (c : Economics.Candidate) (w : Work) (x : TreesAt),
      Returned (Trees.run a.backend.ordinary.sapling a.backend.ordinary.action
        (saplingContext q a.backend.ordinary.treeJob c) (actionContext q a.backend.ordinary.treeJob c)
        w.effects.inputs) (.ok x) →
      Trees.construct m.pedersen m.sinsemilla w.effects.inputs = .ok x
  observations : ∀ plan answers, Returned (a.backend.collect plan) (.ok answers) →
    LocalBatchBoundary m p.scripts.pq.identity plan answers

/-- Interpret the actual opt-in validator with the selected local key pair.
The native interpretation ranges only over residual non-Sapling replies. -/
theorem BatchReadback.installedLocal {m p session h q out} (a : BatchReadback p session h q out)
    (selected : p.localSapling = some keys) (prior : Fidelity (SaplingLocal.meaning keys m) q.before)
    (laws : LocalSemantics m a) (outside : ¬ TranscriptBad out.batch) : SaplingLocal.Installed keys m q out := by
  apply SaplingLocal.installedBatchIO a.returned keys m prior (a.hashes laws.sha) _ laws.trees _ outside
  · intro request owner returned
    have ran : Returned (NU8Acceptance.headerExchange p.headerMode p.headerCommand p.headerDeadline
        session a.configuration.log.fields request) (.result owner true) := by simpa only [a.header_eq] using returned
    have same := header_owner ran
    subst owner
    exact laws.header session a.configuration.log.fields request ran
  · intro plan answers collected
    rw [a.build_eq]
    exact (laws.observations plan answers collected).residual selected collected

theorem batch_worker_installedLocal {m p session traces h q out}
    (returned : Returned (batchAttempt p session traces h q) (.ok out))
    (selected : p.localSapling = some keys) (prior : Fidelity (SaplingLocal.meaning keys m) q.before)
    (laws : ∀ a : BatchReadback p session h q out, LocalSemantics m a)
    (outside : ¬ TranscriptBad out.batch) : SaplingLocal.Installed keys m q out := by
  obtain ⟨a⟩ := batch_returned returned
  exact a.installedLocal selected prior (laws a) outside

theorem Reached.transition {m p session h q out} {a : BatchReadback p session h q out}
    (r : Reached a) (law : Semantics m r) (prior : Fidelity m q.before)
    (outside : ¬ TranscriptBad out.batch) :
    Transition m q out.after a.backend.ordinary.build r.candidate r.work r.answers.counterfactual
      r.authorized r.trees r.history := by
  have safe : ¬ TranscriptBad r.answers.observations := by
    simpa [Ready.batch,Assurance.batch,r.assurance,r.answers.entries_exact] using outside
  have executed : Execution m.sha m.pedersen m.sinsemilla a.backend.ordinary.build q
      r.reply r.answers.counterfactual out r.candidate r.work r.authorized r.trees r.history :=
    ⟨r.stages.domain,Economics.staged_sound (a.hashes law.sha) r.stages.prepared,r.stages.plan,
      Batch.authorize_counterfactual r.authorization safe,law.trees,r.stages.history,r.stages.same,
      r.stages.result,r.stages.charges⟩
  have boundary := a.build_eq.symm ▸ law.observations
  exact executed.sound prior (r.header_sound law.header)
    (boundary.interpreted (Batch.authorize_checked r.authorization))

theorem Reached.sound {m p session h q out} {a : BatchReadback p session h q out}
    (r : Reached a) (law : Semantics m r) (prior : Fidelity m q.before)
    (outside : ¬ TranscriptBad out.batch) : Source m q out.after :=
  ⟨_,_,_,_,_,_,_,r.transition law prior outside⟩

theorem Reached.step {m p session h q out} {a : BatchReadback p session h q out}
    (r : Reached a) (law : Semantics m r) (outside : ¬ TranscriptBad out.batch) :
    Selection.ModernStep m q out.after := by
  exact Selection.staged_step_exact r.stages.domain (Economics.staged_sound (a.hashes law.sha) r.stages.prepared)
    r.stages.plan (r.header_sound law.header) r.stages.result (fun prior => r.sound law prior outside)

/-- Interpret an actual configured opt-in worker return. Its live claim and
final validation are obtained by readback, not required as laws. -/
theorem batch_worker_sound {m p session traces h q out}
    (prior : Fidelity m q.before)
    (ok : Returned (batchAttempt p session traces h q) (.ok out))
    (honest : ∀ (a : BatchReadback p session h q out) (r : Reached a), Semantics m r)
    (outside : ¬ TranscriptBad out.batch) : Source m q out.after := by
  obtain ⟨a⟩ := batch_returned ok
  obtain ⟨r⟩ := a.reached
  exact r.sound (honest a r) prior outside

/-- The selected worker's actual opt-in/ordinary split. In the opt-in arm a
successful return necessarily passed its one-shot live owner claim *after*
the real indexed validator returned the exact same `Ready`. No report or
result readback can replace it between the claim and publication. -/
theorem worker_readback_at {p session traces q out s t}
    (ok : selectedAttempt p session traces q s = .ok (.ok out) t) :
    (∃ start, ordinaryAttempt p session traces q start = .ok (.ok out) t) ∨
      ∃ (h : NU8BatchOwner.Handle) (mode : Mode) (a : BatchReadback p session h q out),
        p.batch = some h ∧ NU8BatchOwner.mode h s = .ok (some mode) a.workerAt ∧
        a.traceLog = traces ∧ a.workerDone = t := by
  have ran := ok
  unfold selectedAttempt NU8Acceptance.attemptSelected at ran
  cases selected : p.batch with
  | none => exact Or.inl ⟨s,by simpa only [selected,ordinaryAttempt] using ran⟩
  | some h =>
    simp only [selected] at ran
    obtain ⟨mode,u,readMode,after⟩ := returned_bind ran
    cases mode with
    | none => exact Or.inl ⟨u,after⟩
    | some mode =>
      obtain ⟨a,logs,start,finish⟩ := checked_attempt after
      exact Or.inr ⟨h,mode,a,rfl,by rw [start]; exact readMode,logs,finish⟩

theorem recorded_worker_readback_at {p session traces emit q out s t}
    (ok : recordedAttempt p session traces emit none q s = .ok (.ok out) t) :
    (∃ start, ordinaryAttemptWithRecord p session traces (some emit) q start = .ok (.ok out) t) ∨
      ∃ (h : NU8BatchOwner.Handle) (mode : Mode) (a : BatchReadback p session h q out),
        p.batch = some h ∧ NU8BatchOwner.mode h s = .ok (some mode) a.workerAt ∧
        a.traceLog = traces ∧ a.workerDone = t ∧ a.record = some emit := by
  unfold recordedAttempt NU8Acceptance.attemptRecordAuthorized at ok
  cases selected : p.batch with
  | none =>
    simp only [selected,Option.isSome,Bool.false_and] at ok
    exact Or.inl ⟨s,NU8RedJubjub.skipPure ok⟩
  | some h =>
    simp only [selected,Option.isSome,Bool.false_and] at ok
    obtain ⟨mode,u,readMode,after⟩ := returned_bind ok
    cases mode with
    | none => exact Or.inl ⟨u,after⟩
    | some mode =>
      obtain ⟨a,logs,start,finish,sink⟩ :=
        checked_attempt_with (action := none) (record := some emit) after
      exact Or.inr ⟨h,mode,a,rfl,by rw [start]; exact readMode,logs,finish,sink⟩

theorem worker_readback {p session traces q out}
    (ok : Returned (selectedAttempt p session traces q) (.ok out)) :
    Returned (ordinaryAttempt p session traces q) (.ok out) ∨
      ∃ h, p.batch = some h ∧ (∃ mode, Returned (NU8BatchOwner.mode h) (some mode)) ∧
        Nonempty (BatchReadback p session h q out) := by
  obtain ⟨s,t,ran⟩ := ok
  rcases worker_readback_at ran with ⟨start,ordinary⟩ | ⟨h,mode,a,selected,modeCall,_,_⟩
  · exact Or.inl ⟨start,t,ordinary⟩
  · exact Or.inr ⟨h,selected,⟨mode,s,a.workerAt,modeCall⟩,⟨a⟩⟩

/-- An IO branch consumer supplies ordinary source preservation separately.
The branch proof uses the opt-in meaning only after observing that this
worker selected a live owner. -/
theorem worker_source {m p session traces q out}
    (ok : Returned (selectedAttempt p session traces q) (.ok out))
    (ordinary : Returned (ordinaryAttempt p session traces q) (.ok out) → Preserves m q out.after)
    (batch : ∀ h, p.batch = some h →
      ∀ (a : BatchReadback p session h q out) (r : Reached a), Semantics m r)
    (outside : ¬ TranscriptBad out.batch) : Preserves m q out.after := by
  rcases worker_readback ok with ordinaryReturn | ⟨h,selected,_,⟨a⟩⟩
  · exact ordinary ordinaryReturn
  · obtain ⟨r⟩ := a.reached
    exact fun prior => r.sound (batch h selected a r) prior outside

end Zcash.Runtime.NU8BatchPublication
