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
