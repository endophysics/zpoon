module

import Zcash.Runtime.NU8PublicationExperiment

open Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch
open Zcash.Runtime.NU8BatchPublication
open Selection.LiveBook (PublishCall)

-- Consume a returned IO result. The winner and all the contenders come
-- from this book, not a separately supplied validator or candidate list.
example {d m root b xs key s t result} (prior : Execution d m root (.selection b) xs)
    (i : Invocation) (ran : Selection.publishM (i.validators d b) b key s = .ok result t)
    (span : Span d s t)
    (laws : ∀ call u w (hit : PublishCall (i.validators d b) b key s t call u w),
      i.Laws d m b call u w hit.returns)
    (ok : result.status = .published)
    (safe : ¬ TranscriptBad (Publication.events (.selection b key result))) :
    Selection.LiveBook.Authorized m root b key result :=
  prior.authorized i ran span laws ok safe

example {d m root c xs} (run : Execution d m root (.acceptance c) xs)
    (safe : ¬ TranscriptBad (LivePath.batch c.active)) :
    ∃ steps, Chain m (embed root.state) steps c.active.state.view ∧
      steps.map Acceptance.Occurrence.request = c.active.records.map (fun e => scope e.before.view e.issued e.source) :=
  run.accepted safe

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
    (closed : Closed d path) (frame : FailureFrame d) {logs : IO.Ref (Array Lean.Json)}
    {q : Scope} {failure : Failure}
    (ran : selectedAttempt d.providers workerSession logs q u = .ok (.error failure) v)
    (rest : (d.lock.state v).Continues (d.lock.state d.last)) :
    ∃ cs, CommandCharges d (reachedWorkerWire frame workerSession logs q u) cs ∧
      (d.lock.state u).Charges (d.lock.state v) cs ∧
      ∀ c ∈ cs, ∃ e : OwnedEntry, path.entries[c.ticket.sequence]? = some e ∧ e.request = c.request :=
  closed.worker_failure_charges frame ran rest

open Zcash.Runtime.NU8StrictVerdicts

-- Compare actual returns, including rejections and independent stops.
example {config : Zcash.Runtime.NU8BatchPublication.Configuration}
    {p h session mode log normal q past s o t u a b}
    (bounded : p.workers = none)
    (collector : normal.collect = OrdinaryMode.collect mode p session log)
    (shared : SharedIO (config.backend p session h).ordinary normal q past)
    (providers : PreparedPrimitives (config.backend p session h) p h q)
    (frame : CollectorFrame (config.backend p session h) (OrdinaryMode.collect mode p session log) past)
    (start : past s o)
    (strictRun : validateBatchM (config.backend p session h) q s = .ok a t)
    (ordinaryRun : validateM normal q o = .ok b u) : ValidationVerdict a b :=
  validateIO_strict_serial bounded collector shared providers frame start strictRun ordinaryRun
