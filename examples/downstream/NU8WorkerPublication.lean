module

import Zcash.Runtime.NU8LocalActionExperiment

open Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch
open Zcash.Runtime.NU8BatchPublication
open Selection.LiveBook (PublishCall)

-- Consume a returned IO result. The winner and all the contenders come
-- from this book, not a separately supplied validator or candidate list.
example {d m root b xs key start s t result vs} (prior : Execution d m root (.selection b) xs start s vs)
    (i : Invocation) (ran : Selection.publishM (i.validators d b) b key s = .ok result t)
    (frame : Invocation.TraceFrame d i b)
    (laws : ∀ call u w (hit : PublishCall (i.validators d b) b key s t call u w),
      i.Laws d m b call u w hit.returns)
    (ok : result.status = .published)
    (safe : ¬ TranscriptBad (Publication.events (.selection b key result))) :
    Selection.LiveBook.Authorized m root b key result :=
  prior.authorized i frame ran laws ok safe

example {d m root c xs u t vs} (run : Execution d m root (.acceptance c) xs u t vs)
    (safe : ¬ TranscriptBad (LivePath.batch c.active)) :
    ∃ steps, Chain m (embed root.state) steps c.active.state.view ∧
      steps.map Acceptance.Occurrence.request = c.active.records.map (fun e => scope e.before.view e.issued e.source) :=
  run.accepted safe

-- An actual modern selection call: the backend can perform supervision
-- between the successful worker return and the return of the validator.
example {i : Invocation} {d : Deployment} {m : Meaning} {b session q out s t w mode}
    (ran : (Selection.LiveBook.Call.modern session q out).Returns (i.validators d b) s t)
    (worker : selectedAttempt d.providers session i.log q s = .ok (.ok out) w)
    (a : BatchReadback d.providers session d.handle q out)
    (active : Zcash.Runtime.NU8BatchOwner.mode d.handle s = .ok (some mode) a.workerAt)
    (log : a.traceLog = i.log) (done : a.workerDone = w)
    (r : Reached a) (wire : WireReached d.providers d.handle a.configuration _ r.answers.shielded)
    (sha : m.sha = Digest.sha)
    (header : HeaderLaw m.equihash d.providers.headerMode d.providers.headerCommand d.providers.headerDeadline)
    (observations : Batch.Boundary m d.providers.scripts.pq.identity _ r.answers)
    (trees : ShieldedState.Trees.construct m.pedersen m.sinsemilla r.work.effects.inputs = .ok r.trees)
    (owner : Framed d r wire) : i.Laws d m b (.modern session q out) s t ran := by
  apply Invocation.modern ran worker
  exact ⟨.opted a active log done r wire, ⟨sha, header, observations, trees⟩, owner⟩

-- A historical active image and the checked alternatives have an actual
-- published counterpart. Inject a wrong one into the bounded event.
example {d m root b xs key start s t result vs} {session : OwnedSession cap} {path : session.Coordinates}
    (prior : Execution d m root (.selection b) xs start s vs) (closed : Closed d path)
    (i : Invocation) (frame : Invocation.TraceFrame d i b)
    (ran : Selection.publishM (i.validators d b) b key s = .ok result t)
    (laws : ∀ call u w (hit : PublishCall (i.validators d b) b key s t call u w),
      i.Laws d m b call u w hit.returns)
    (ok : result.status = .published) (wrong : ¬ Selection.LiveBook.Authorized m root b key result) :
    Incorrect m path := by
  apply (prior.publish i frame ran laws).incorrect closed (x := .selection b key result)
  · simp [published,ok]
  · exact wrong

-- Late resolver rejection after two speculative successes, then a healthy
-- two-switch retry from the returned controller. The first command makes
-- no publication but its charges precede *both* retry commands' charges.
example {d m root c xs u s vs a b k stopped t w next mid gapEnd last final}
    {session : OwnedSession cap} {path : session.Coordinates}
    (prior : Execution d m root (.acceptance c) xs u s vs) (closed : Closed d path)
    (log l₁ l₂ : IO.Ref (Array Lean.Json))
    (detail : String)
    (ran : Retained.switchM (d.check log) c [] [a,b,k] s =
      .ok ⟨stopped,some (.rejected (.policy (.resolver detail))),2⟩ t)
    (before : VisitFrames (switchVisits d log c [] [a,b,k] s))
    (gap : (d.lock.state t).Continues (d.lock.state w))
    (first : Retained.switchM (d.check l₁) stopped [] [a] w = .ok ⟨next,none,1⟩ mid)
    (between : (d.lock.state mid).Continues (d.lock.state gapEnd))
    (second : Retained.switchM (d.check l₂) next [] [b] gapEnd = .ok ⟨final,none,1⟩ last)
    (after : VisitFrames (switchVisits d l₁ stopped [] [a] w ++ switchVisits d l₂ next [] [b] gapEnd))
    (rest : (d.lock.state last).Continues (d.lock.state d.last)) :
    stopped.active = c.active ∧
      Execution d m root (.acceptance stopped) xs u w (vs ++ switchVisits d log c [] [a,b,k] s) ∧
      ∃ old new, VisitCharges d (switchVisits d log c [] [a,b,k] s) old ∧
        VisitCharges d (switchVisits d l₁ stopped [] [a] w ++ switchVisits d l₂ next [] [b] gapEnd) new ∧
        (∀ x ∈ old, ∀ y ∈ new, x.ticket.sequence < y.ticket.sequence) ∧
        ∀ x ∈ old ++ new, ∃ e : OwnedEntry, path.entries[x.ticket.sequence]? = some e ∧ e.request = x.request := by
  obtain ⟨unchanged,history⟩ := prior.refusedSwitch log ran (by simp)
  have retry := (switch_timeline d (log := l₁) first).append
    ((switch_timeline d (log := l₂) second).prepend between)
  exact ⟨unchanged,history.gap gap,closed.retry_charges (switch_timeline d (log := log) ran) before gap
    retry after rest⟩

-- The session experiment includes rejected and abandoned work without
-- asking the consumer to assign tickets to the accepted publications.
example (m : Meaning) (s : OwnedSession cap) {δ μ : ℚ}
    (entropy : 0 ≤ δ) (transport : 0 ≤ μ) (coupling : s.Law δ μ) :
    s.pathProbability (Incorrect m) ≤ min 1 ((cap : ℚ) * (1 / (coefficientSpace : ℚ) + δ + μ)) :=
  worker_error_le m s entropy transport coupling

example (m : Meaning) (s : SequentialSessions limits) (law : s.Law) :
    s.probability (LifetimeError m) ≤ min 1 (limits.map SessionLimits.errorCap).sum :=
  worker_lifetime_error_le m s law

-- Derive the attempted command’s charge sequence from its failed IO
-- return. Its continuation starts *after* the command, not before a debit.
example {d : Deployment} {s : OwnedSession cap} {path : s.Coordinates}
    (closed : Closed d path) {logs : IO.Ref (Array Lean.Json)} {q : Scope} {failure : Failure}
    (frame : FailureFrame d workerSession logs q u)
    (ran : selectedAttempt d.providers workerSession logs q u = .ok (.error failure) v)
    (rest : (d.lock.state v).Continues (d.lock.state d.last)) :
    ∃ cs, CommandCharges d (reachedWorkerWire frame) cs ∧
      (d.lock.state u).Charges (d.lock.state v) cs ∧
      ∀ c ∈ cs, ∃ e : OwnedEntry, path.entries[c.ticket.sequence]? = some e ∧ e.request = c.request :=
  closed.worker_failure_charges frame ran rest

open Zcash.Runtime.NU8StrictVerdicts

-- Compare actual returns, including rejections and independent stops.
example {config : Zcash.Runtime.NU8BatchPublication.Configuration}
    {p h session mode log normal q past s o t u a b}
    (bounded : p.workers = none) (off : p.localRedJubjub = false)
    (nativeSapling : p.localSapling = none)
    (collector : normal.collect = OrdinaryMode.collect mode p session log)
    (shared : SharedIO (config.backend p session h).ordinary normal q past)
    (providers : PreparedPrimitives config p h session mode log normal q past s o)
    (frame : CollectorFrame (config.backend p session h) (OrdinaryMode.collect mode p session log) past)
    (start : past s o)
    (strictRun : validateBatchM (config.backend p session h) q s = .ok a t)
    (ordinaryRun : validateM normal q o = .ok b u) :
    ValidationVerdict (validateBatchM (config.backend p session h) q) (validateM normal q) s o t u a b :=
  validateIO_strict_serial bounded off nativeSapling collector shared providers frame start strictRun ordinaryRun

open Zcash.Runtime.NU8StrictAdapters

-- Use the configured collector, including scheduled or local signature
-- checking, without postulating the verdict of either collector.
example {audit normal : Zcash.Runtime.NU8BatchPublication.Configuration} {p h session ref q past s o t u strict ordinary}
    (nativeSapling : p.localSapling = none)
    (shared : SharedIO (audit.backend p session h).ordinary (selectedBackend normal p session h ref) q past)
    (primitives : PreparedSelected audit p h session normal.log (configuredObservers normal p)
      (selectedBackend normal p session h ref) q past s o)
    (frame : CollectorFrame (audit.backend p session h)
      (selectedCollect p session normal.log (configuredObservers normal p) (Zcash.Runtime.NU8RedPallas.observe ref)) past)
    (start : past s o)
    (strictRun : validateBatchM (audit.backend p session h) q s = .ok strict t)
    (ordinaryRun : validateM (selectedBackend normal p session h ref) q o = .ok ordinary u) :
    ValidationVerdict (validateBatchM (audit.backend p session h) q)
      (validateM (selectedBackend normal p session h ref) q) s o t u strict ordinary :=
  validateIO_strict_selected nativeSapling (configured_selected nativeSapling)
    shared primitives frame start strictRun ordinaryRun

section LocalAction

open Zcash.Runtime.NU8LocalAction

-- The local returned image and all eligible contenders retain their actual
-- Action inventory. Whether a check was ordinary or aggregate is decided
-- by the entered owner mode, not by the consumer.
example {d check m root old memo b xs u s t vs key result}
    (prior : LocalExecution d check m root old memo (.selection b) xs u s vs)
    (log : IO.Ref (Array Lean.Json)) (budget : Nat)
    (frame : Invocation.ActionTraceFrame d ⟨old,log,memo,budget⟩ check b)
    (ran : Selection.publishM (Invocation.actionValidators ⟨old,log,memo,budget⟩ d check b) b key s = .ok result t)
    (laws : PublicationLaws old d.providers check m memo)
    (frames : ∀ call a w
      (hit : PublishCall (Invocation.actionValidators ⟨old,log,memo,budget⟩ d check b) b key s t call a w),
      CallFrame d check ⟨old,log,memo,budget⟩ b call a w hit.returns)
    (ok : result.status = .published) (safe : ¬ TranscriptBad (Publication.events (.selection b key result))) :
    SelectionValid d check m b key result :=
  prior.authorized log budget frame ran laws frames ok safe

example {d check m root old memo c xs u t vs}
    (run : LocalExecution d check m root old memo (.acceptance c) xs u t vs)
    (safe : ¬ TranscriptBad (LivePath.batch c.active)) :
    AcceptanceValid d check m root c.active :=
  run.accepted safe

example {d : Deployment} {check m session log q out u v} {s : OwnedSession cap} {path : s.Coordinates}
    (closed : Closed d path)
    (ran : selectedActionAttempt d.providers check session log q u = .ok (.ok out) v)
    (frame : ActionInterpreted (d := d) ran) (laws : Exchanges d.providers check m)
    (before : Fidelity (selectedMeaning d.providers check m) q.before) (safe : ¬ TranscriptBad out.batch) :
    Installed d.providers check m session out ∧
      ∀ e ∈ out.assurance.entries, e.row.sequence < d.handle.cap ∧ e.observation ∈ path.observations :=
  ⟨(worker_installed ran frame laws before safe).2,closed.action_success_observations frame⟩

-- A later local proof or Binding failure can refuse the ready state but
-- cannot erase reservations already made by its actual checked owner call.
example {d : Deployment} {check} {s : OwnedSession cap} {path : s.Coordinates}
    (closed : Closed d path) {logs : IO.Ref (Array Lean.Json)} {q : Scope} {failure : Failure}
    (frame : ActionFailureFrame d check workerSession logs q u)
    (ran : selectedActionAttempt d.providers check workerSession logs q u = .ok (.error failure) v)
    (rest : OwnerContinues d v d.last) :
    ∃ cs, CommandCharges d (reachedActionWorkerWire frame) cs ∧
      (d.lock.state u).Charges (d.lock.state v) cs ∧
      ∀ c ∈ cs, ∃ e : OwnedEntry, path.entries[c.ticket.sequence]? = some e ∧ e.request = c.request :=
  closed.worker_action_failure_charges frame ran rest

-- Consume the same owner trace across actual accepted, refused and losing
-- visits; no ticket map or refund assumption is supplied by the client.
example {d check m root old memo state xs u t vs}
    {s : OwnedSession cap} {path : s.Coordinates}
    (run : LocalExecution d check m root old memo state xs u t vs) (closed : Closed d path)
    (frames : ActionVisitFrames vs) (rest : OwnerContinues d t d.last) :
    ∃ cs, ActionVisitCharges d check vs cs ∧ (d.lock.state u).Charges (d.lock.state t) cs ∧
      ∀ c ∈ cs, ∃ e : OwnedEntry, path.entries[c.ticket.sequence]? = some e ∧ e.request = c.request :=
  run.charges closed frames rest

example (m : Meaning) (s : SequentialSessions limits) (law : s.Law) :
    s.probability (LocalLifetimeError m) ≤ min 1 (limits.map SessionLimits.errorCap).sum :=
  local_worker_lifetime_error_le m s law

end LocalAction
