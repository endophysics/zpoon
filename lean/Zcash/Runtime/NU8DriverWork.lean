module

import all Init.Control.Except
import all Init.System.IO
import all Init.System.ST

import all Zcash.Runtime.NU8PolicyProviders
import all Zcash.Runtime.NU8Transparent
import all Zcash.Runtime.NU8Acceptance
public import Zcash.Runtime.NU8Acceptance
public import Zcash.Runtime.NU8CostIO
public import Zcash.Runtime.NU8LegacyWork
public import Zcash.Runtime.NU8PQWork
public import Zcash.Runtime.NU8LegacyRetention
public import Zcash.Runtime.NU8PQRetention
public import Zcash.Experimental.NU8.Resources.JobSlices
public import Zcash.Experimental.NU8.Resources.ReplayWork

public section

namespace Zcash.Runtime.NU8DriverWork
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Resources Zcash.Experimental.NU8.Acceptance
open Zcash.Pools.Transparent.Script NU8CostIO
open Lean (Json toJson)

abbrev Log := IO.Ref (List (String × Json))

def legacyLimit (o : Coins.Proposal) := inventory (visit .legacy
  (Collector.total Collector.legacyLimit (Authorization.Legacy.jobs o)) (JobSlices.budget false o))
  (Authorization.Legacy.jobs o).length

def pqLimit (o : Coins.Proposal) :=
  inventory (visit .pq (NU8PQWork.limit o) (JobSlices.budget true o)) (Authorization.PQ.jobs o).length

def oldLimit (p : Policy.Prepared) := inventory
  (visit .old (Collector.total Collector.oldLimit (Collector.oldJobs p)) 0) (Collector.oldJobs p).length

def driverLimit (p : Policy.Prepared) := add (add (legacyLimit p.proposal) (pqLimit p.proposal)) (oldLimit p)

def slices (p : Policy.Prepared) (build : Authorization.PQ.Build) (a : Policy.Answers) :=
  (if ReplayWork.legacyGate p a then ((Authorization.Legacy.jobs p.proposal).map (·.unlock.size)).sum else 0) +
  (if ReplayWork.pqGate p build a then ((Authorization.PQ.jobs p.proposal).map (·.script.size)).sum else 0)

def sliceLimit (p : Policy.Prepared) := JobSlices.budget false p.proposal + JobSlices.budget true p.proposal

theorem slices_bound (p build a) : slices p build a ≤ sliceLimit p := by
  apply Nat.add_le_add
  · split
    · exact JobSlices.legacy_bound _
    · exact Nat.zero_le _
  · split
    · exact JobSlices.pq_bound _
    · exact Nat.zero_le _

def checkLimit (p : Policy.Prepared) (site : Site) := visit site (Collector.allowance p) (sliceLimit p)

def limit (p : Policy.Prepared) := add (driverLimit p) (checkLimit p .check)

/-- The selected bound even distinguishes *invocations* from job or event
visits: no driver or pre-check can run twice, including on an empty list. -/
theorem entries (p : Policy.Prepared) (s : Site) :
    limit p (.entries s) = if s = .authorize then 0 else 1 := by
  cases s <;> rfl

variable (prim : VM.Primitives)

def legacy (b : NU8PolicyProviders.Backends) (id : String) (job : Nat) (o : Coins.Proposal) :
    Action (Option V7LegacyProbe.Attempt) (legacyLimit o) :=
  Action.collecting .legacy (V7LegacyProbe.collect b.legacy id job o)
    (fun _ => NU8LegacyWork.Associated b.legacy) (NU8LegacyWork.Legacy b.legacy id job o)
    (NU8LegacyRetention.Legacy b.legacy id job o) _ _ _ _ (JobSlices.legacy_bound o)
    (fun s a => NU8LegacyWork.legacy_bound prim b.legacy a id job o s) NU8LegacyRetention.legacy_bound

def pq (b : NU8PolicyProviders.Backends) (id : String) (s : Authorization.PQ.Session) (o : Coins.Proposal) :
    Action (Except String V7PQ.Attempt) (pqLimit o) :=
  Action.collecting .pq (V7PQ.collect b.pq id s o).run (fun _ => True) (NU8PQWork.Run b.pq id s o)
    (NU8PQRetention.Run b.pq id s o) _ _ _ _ (JobSlices.pq_bound o)
    (fun w _ => NU8PQWork.bound b.pq id s o w) NU8PQRetention.bound

def old (b : NU8PolicyProviders.Backends) (identity : Json) (p : Policy.Prepared) (cap : Nat) :
    Action (Except NU8OldScript.CollectFailure OldScript.Transcript) (oldLimit p) :=
  Action.collecting .old (NU8OldScript.collect b.legacy identity p cap)
    (fun _ => NU8LegacyWork.Associated b.legacy) (NU8LegacyWork.Old b.legacy identity p cap)
    (NU8LegacyRetention.Old b.legacy identity p cap) _ _ 0 0 (Nat.le_refl _)
    (fun s a => NU8LegacyWork.old_bound prim b.legacy a identity p cap s) NU8LegacyRetention.old_bound

def modern (b : NU8PolicyProviders.Backends) (id : String) (p : Policy.Prepared) :
    Action (Except NU8PolicyProviders.CollectFailure NU8PolicyProviders.Collected)
      (add (legacyLimit p.proposal) (pqLimit p.proposal)) :=
  let profile := p.flight.context.profile
  let q := p.request
  Action.before b.legacy.takeFailure fun _ =>
  Action.recover (Action.seq (legacy prim b id q.parameters.job p.proposal) fun
    | none => Action.other (pure (.error (.operational "script resource: legacy transcript limit")))
    | some l =>
      let s : Authorization.PQ.Session := ⟨Authorization.Legacy.binding profile q,b.pq.identity⟩
      Action.after (pq b id s p.proposal) fun result => do
        match result with
        | .error "limit" => return .error (.operational "script resource: PQ representation limit")
        | .error "timeout" => return .error (.operational "script timeout: PQ provider")
        | .error "capability" => return .error (.operational "script capability: PQ provider")
        | .error e => return .error (.provider e)
        | .ok r => return .ok ⟨⟨Authorization.Legacy.binding profile q,l.records⟩,⟨s,r.records⟩,l,r⟩)
    fun e => do
      if let some failure ← b.legacy.takeFailure then return .error (NU8PolicyProviders.scriptFailure failure)
      return .error (.provider s!"legacy-provider: {e}")

def drivers (b : NU8PolicyProviders.Backends) (id : String) (identity : Json) (p : Policy.Prepared) (cap : Nat) :
    Action (Except NU8Transparent.CollectFailure NU8Transparent.Collected) (driverLimit p) :=
  Action.seq (modern prim b id p) fun
    | .error (.operational e) => Action.other (pure (.error (.operational e)))
    | .error (.provider e) => Action.other (pure (.error (.provider e)))
    | .ok obs => Action.before b.legacy.takeFailure fun _ =>
      Action.recover (Action.after (old prim b identity p cap) fun r => do
        match r with
        | .error (.plan e) => return .error (.oldPlan e)
        | .error (.resource e) => return .error (.oldResource ("script resource: " ++ e))
        | .ok t => return .ok ⟨id,identity,b.pq.identity,⟨obs.legacy,obs.pq⟩,t,obs⟩)
        fun e => do
          if let some failure ← b.legacy.takeFailure then
            match NU8PolicyProviders.scriptFailure failure with
            | .operational detail => return .error (.operational detail)
            | .provider detail => return .error (.provider detail)
          return .error (.provider s!"old-script-provider: {e}")

/-- `return` inside `try` is compiled via an early-exit sum. Collapsing
that sum is pure, so it commutes with the exception classifier (an
arbitrary IO continuation would not). -/
private theorem collapse (x : IO (Except α α)) (f : IO.Error → IO (Except α α)) :
    (tryCatch x f >>= fun e => EarlyReturn.runK e (fun r => pure r) (fun r => pure r)) =
      (tryCatch (x >>= fun e => EarlyReturn.runK e (fun r => pure r) (fun r => pure r))
        (fun err => f err >>= fun e => EarlyReturn.runK e (fun r => pure r) (fun r => pure r)) : IO α) := by
  funext s
  change EST.bind (EST.tryCatch x f) _ s = EST.tryCatch (EST.bind x _) _ s
  cases h : x s with
  | error => simp only [EST.tryCatch,EST.bind,h]; rfl
  | ok r => cases r <;> simp only [EST.tryCatch,EST.bind,h] <;> rfl

private theorem reassociate (x : IO α) (f : α → IO β) (g : β → IO γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  funext s
  change EST.bind (EST.bind x f) g s = EST.bind x _ s
  cases h : x s <;> simp only [EST.bind,h]
  rfl

/-- The legacy driver, PQ driver and old driver run in the world left by
one another, including resetting the primitive fault slot and classifying
exceptions. A returned Script error is data, not an IO exception. -/
theorem modern_erases (b id p) :
    (modern prim b id p).code = NU8PolicyProviders.collect b id p.flight.context.profile p.request p.proposal := by
  simp only [modern,Action.before,Action.recover,Action.seq,legacy,Action.collecting,NU8PolicyProviders.collect]
  congr 1
  funext _
  rw [collapse]
  simp only [reassociate]
  congr 1
  · congr 1
    funext x
    cases x with
    | none => rfl
    | some l =>
      simp only [Action.after,pq,Action.collecting,reassociate]
      congr 1
      funext r
      split <;> try rfl
      split <;> rename_i eq <;> cases eq <;> first | rfl | contradiction
  · funext err
    congr 1
    funext failure
    cases failure <;> rfl

theorem drivers_erases (b id identity p cap) :
    (drivers prim b id identity p cap).code = NU8Transparent.collect b id identity p cap := by
  simp only [drivers,Action.seq,modern_erases,NU8Transparent.collect]
  congr 1
  funext x
  cases x with
  | error e => cases e <;> rfl
  | ok obs =>
    simp only [Action.before,Action.recover,Action.after,old,Action.collecting,collapse,reassociate]
    congr 1
    funext _
    congr 1
    · congr 1
      funext r
      split <;> rfl
    · funext err
      congr 1
      funext failure
      cases failure with
      | none => rfl
      | some x =>
        simp only
        cases NU8PolicyProviders.scriptFailure x <;> rfl

/-- The same pure owner is reached at two distinct sites. The sole reply
condition concerns replayability of the individual VM records; no pass,
number of jobs reached, successful verdict or resource inequality is given. -/
def check (site : Site) (p : Policy.Prepared) (build : Authorization.PQ.Build)
    (a : Policy.Answers) (old : OldScript.Transcript) :
    Action (Except Transparent.Failure Policy.PolicyChecked) (checkLimit p site) :=
  Action.call site (pure (ReplayWork.result p build a old)) (fun _ => ReplayWork.WellFormed p build a old)
    (fun _ => ReplayWork.Run p build a old) _ _ _ (slices_bound p build a)
    (fun _ => ReplayWork.bound prim p build a old)

theorem check_erases (site p build a old) :
    (check prim site p build a old).code = pure (Transparent.check p build a old) := by
  simp only [check,Action.call,ReplayWork.result_eq]

/-- The remainder of collection performs no transparent replay. Keep the
actual transport, status, traces and recovery rather than supplying a free
second backend result for successful transparent collection. -/
def remaining (p : NU8Acceptance.Providers) (log : Log) (c : Economics.Candidate) (plan : MixedShielded.Plan)
    (t : NU8Transparent.Collected) : IO (Except Failure Answers) := do
  let shieldedTrace ← IO.mkRef []
  let limits ← p.shieldedLimits.get
  unless (MixedShielded.jobs plan).isEmpty do p.shieldedLimits.set NU8MixedShieldedWire.productionLimits
  let shieldedResult ← NU8MixedShieldedWire.runWithTrace limits p.shielded plan shieldedTrace
  let rows ← shieldedTrace.get
  unless rows.isEmpty do log.modify (("shielded",toJson rows) :: ·)
  let (shielded,rows) ← match shieldedResult with
    | .error "limit" => return .error (.operational "shielded representation")
    | .error "timeout" => return .error (.operational "shielded timeout")
    | .error "capability" => return .error (.operational "shielded capability")
    | .error "unsupported" => return .error (.unsupported "shielded request")
    | .error "operational" => return .error (.operational "shielded provider")
    | .error "foreign" => return .error (.stale "shielded association")
    | .error "invalid" => return .error (.rejected "shielded input")
    | .error e => return .error (.provider ("shielded: " ++ e))
    | .ok pair => pure pair
  if rows.isEmpty then log.modify (("shielded",toJson rows) :: ·)
  match ← NU8Acceptance.checkBeforeRecovery p log plan shielded with
  | .error e => return .error e
  | .ok _ => pure ()
  let trace ← IO.mkRef []
  let recovery ← NU8Recovery.selected p.recoveryMode p.shielded c.job trace
  let exchanges ← trace.get
  log.modify (("recovery",toJson exchanges) :: ·)
  return recovery.map fun replies => ⟨t.answers,t.old,shielded,replies⟩

def checked (p : NU8Acceptance.Providers) (log : Log) (c : Economics.Candidate) (plan : MixedShielded.Plan)
    (t : NU8Transparent.Collected) : Action (Except Failure Answers) (checkLimit c.prepared .check) :=
  Action.before (log.modify ([("transparent",NU8PolicyProviders.report t.observations),
    ("old",.arr (t.old.records.toArray.map NU8Acceptance.oldRecord))] ++ ·)) fun _ =>
  Action.after (check prim .check c.prepared p.scripts.pq.identity t.answers t.old) fun result =>
    match (Transparent.guardResult p.scripts.legacy.script t.answers t.old result).mapError transparentError with
    | .error e => pure (.error e)
    | .ok _ => remaining p log c plan t

def collect (p : NU8Acceptance.Providers) (session : Nat) (log : Log) (c : Economics.Candidate)
    (plan : MixedShielded.Plan) : Action (Except Failure Answers) (limit c.prepared) :=
  let job := c.original.input.job
  let id := s!"{session}:{job}"
  let original := Json.mkObj [("session",toJson session),("generation",toJson job),
    ("block",.str c.prepared.block.headerId.displayHex),("fingerprint",.str c.prepared.block.fingerprint.displayHex)]
  match TypedCoinReport.report id c.prepared.request.parent c.prepared.proposal with
  | .error _ => Action.other (pure (.error (.operational "coin observation")))
  | .ok coins =>
    Action.before (log.modify ([("resolution",coins),("scope",original),("deferred",toJson c.schedule.deferred),
      ("fdldf",toJson c.schedule.fdldf),("revision",.str c.schedule.revision)] ++ ·)) fun _ =>
    Action.before p.oldTranscriptLimit.get fun cap =>
    Action.seq (drivers prim p.scripts id original c.prepared cap) fun collected =>
    Action.before (match collected with
      | .error (.oldResource _) => p.oldTranscriptLimit.set NU8OldScript.maxTranscriptBytes
      | .ok t => do unless t.old.records.isEmpty do p.oldTranscriptLimit.set NU8OldScript.maxTranscriptBytes
      | _ => pure ()) fun _ =>
    match collected with
    | .error (.oldResource e) | .error (.operational e) => Action.other (pure (.error (.operational e)))
    | .error (.provider e) => Action.other (pure (.error (.provider e)))
    | .error (.oldPlan _) => Action.other (pure (.error (.provider "old script collection")))
    | .ok t => checked prim p log c plan t

def production (p : NU8Acceptance.Providers) (session : Nat) (log : Log) (c : Economics.Candidate)
    (plan : MixedShielded.Plan) : IO (Except Failure Answers) := NU8Acceptance.collect p session log c plan

theorem collect_erases (p session log c plan) :
    (collect prim p session log c plan).code = production p session log c plan := by
  simp only [collect,production,NU8Acceptance.collect,NU8Acceptance.collectWith,NU8Acceptance.withTransparent]
  cases TypedCoinReport.report s!"{session}:{c.original.input.job}" c.prepared.request.parent c.prepared.proposal with
  | error => rfl
  | ok =>
    simp only [Action.before,Action.seq,drivers_erases]
    congr 1
    funext _
    congr 1
    funext _
    congr 1
    funext r
    cases r with
    | error e => cases e <;> simp only [Action.other] <;> rfl
    | ok t =>
      simp only [checked,Action.before,Action.after,check_erases,Transparent.checkLocal]
      split <;> rfl

/-- Pointwise in the actual initial IO token, preserving all statuses,
including a thrown exception and the ending token, not just successes. -/
theorem collect_bound (p session log c plan world)
    (replies : (collect prim p session log c plan).validAt world) :
    (collect prim p session log c plan).code world = production p session log c plan world ∧
    ∃ n, (collect prim p session log c plan).spent world n ∧ Below n (limit c.prepared) :=
  ⟨congrFun (collect_erases ..) _,(collect prim p session log c plan).bound world replies⟩

/-- Authorization is not another driver call. The same checker receives
the actual retained records exactly once more, only upon collection success. -/
def authorization (build : Authorization.PQ.Build) (c : Economics.Candidate) (w : Acceptance.Work) (r : Answers) :
    Action (Except Failure Authorized) (checkLimit c.prepared .authorize) :=
  Action.after (check prim .authorize c.prepared build r.scripts r.old) fun result => pure (do
    let charged ← result.mapError transparentError
    let _ ← (MixedShielded.finish w.plan r.shielded).mapError mixedError
    let x ← Economics.finish c r.recovery
    return ⟨charged,x⟩)

theorem authorization_erases (build c w r) :
    (authorization prim build c w r).code = pure (authorize build c w r) := by
  simp only [authorization,Action.after,check_erases,authorize]
  rfl

def total (p : Policy.Prepared) := add (limit p) (checkLimit p .authorize)

theorem total_entries (p : Policy.Prepared) (s : Site) : total p (.entries s) = 1 := by
  cases s <;> rfl

/-- Count the actual combination in `validateM` with a production
collector. Between these calls `milestone` is an outward-only observation. -/
def post (p : NU8Acceptance.Providers) (session : Nat) (log : Log) (c : Economics.Candidate)
    (w : Acceptance.Work) : Action (Except Failure Authorized) (total c.prepared) :=
  Action.seq (collect prim p session log c w.plan) fun
    | .error e => Action.other (pure (.error e))
    | .ok r => authorization prim p.scripts.pq.identity c w r

theorem post_erases (p session log c w) :
    (post prim p session log c w).code =
      (do match ← production p session log c w.plan with
          | .error e => return .error e
          | .ok r => return authorize p.scripts.pq.identity c w r) := by
  simp only [post,Action.seq,collect_erases]
  congr 1
  funext x
  cases x with
  | error => rfl
  | ok r => exact authorization_erases ..

end Zcash.Runtime.NU8DriverWork
