module

public import Zcash.Experimental.NU8.Economics.RecoveryProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.Recovery

open Zcash.Pools.Orchard
open Zcash.Experimental.NU8

/-- The twelve physical request sites of one Ironwood Action, in execution order.
Hash sites are local during replay; the others retain their native interpretation. -/
def sites : List String :=
  ["ock", "out", "pkd", "shared", "kdf", "note", "esk", "gd", "psi", "rcm", "commit", "epk"]

/-- The remaining program can only request a prefix of the listed sites. -/
def Fits : List String → Recovery.Plan α → Prop
  | ss, .done _ => ss = []
  | _, .failed _ => True
  | [], .request _ _ => False
  | s :: ss, .request op next => op.role = s ∧ ∀ b, Fits ss (next b)

/-- Every suspended or terminated execution, including a failed primitive or
malformed reply, observes a prefix of the plan's physical request sites. -/
inductive Observed : Recovery.Plan α → List String → Prop
  | stop (p) : Observed p []
  | request (op next b roles) (tail : Observed (next b) roles) :
      Observed (.request op next) (op.role :: roles)

private theorem fits_observed {p : Recovery.Plan α} {roles sites}
    (fit : Fits sites p) (run : Observed p roles) :
    ∃ rest, sites = roles ++ rest := by
  induction run generalizing sites with
  | stop => exact ⟨sites, rfl⟩
  | request op next b roles tail ih =>
    cases sites with
    | nil => simp [Fits] at fit
    | cons s ss =>
      obtain ⟨eq, more⟩ := fit
      obtain ⟨rest, same⟩ := ih (more b)
      exact ⟨rest, by simp [← eq, same]⟩

private theorem bind_if {p : Prop} [Decidable p] (x y : Recovery.Plan α)
    (f : α → Recovery.Plan β) :
    Recovery.Plan.bind (if p then x else y) f =
      if p then Recovery.Plan.bind x f else Recovery.Plan.bind y f := by
  split <;> rfl

private theorem fits_if {p : Prop} [Decidable p] (ss : List String)
    (x y : Recovery.Plan α) :
    Fits ss (if p then x else y) ↔ (p → Fits ss x) ∧ (¬p → Fits ss y) := by
  split <;> simp_all

set_option maxHeartbeats 1000000 in
private theorem plan_fits (input : Recovery.Input) : Fits sites (Recovery.plan input) := by
  simp [Recovery.plan, Recovery.Plan.require, Recovery.Plan.ask, Bind.bind,
    bind_if, Recovery.Plan.bind, sites, fits_if, Fits, Recovery.Operation.role,
    Pure.pure]

/-- No termination, success, provider availability, or reply-width premise is
needed. Each reached request contributes one event, even if it then fails. -/
theorem observed_sites {input roles} (run : Observed (Recovery.plan input) roles) :
    ∃ rest, sites = roles ++ rest := fits_observed (plan_fits input) run

theorem observed_count {input roles} (run : Observed (Recovery.plan input) roles) :
    roles.length ≤ 12 := by
  obtain ⟨rest, h⟩ := observed_sites run
  have := congrArg List.length h
  simp [sites] at this
  omega

/-- The locally checked BLAKE2b requests; the other roles have nonlocal
meanings. These count transcript sites, not calls made by replay to a native
provider, nor any hidden native operations. -/
def localRole (role : String) : Bool :=
  role == "ock" || role == "kdf" || role == "esk" || role == "psi" || role == "rcm"

def localEvents (roles : List String) : Nat := (roles.filter localRole).length
def nativeEvents (roles : List String) : Nat := (roles.filter (fun r => !localRole r)).length

private theorem prefix_filter_le (f : String → Bool) {roles all : List String}
    (h : ∃ rest, all = roles ++ rest) :
    (roles.filter f).length ≤ (all.filter f).length := by
  obtain ⟨rest, rfl⟩ := h
  simp only [List.filter_append, List.length_append]
  omega

/-- Prefix bounds include rejected calls; they do not count internal native work. -/
theorem observed_inventory {input roles} (run : Observed (Recovery.plan input) roles) :
    localEvents roles ≤ 5 ∧ nativeEvents roles ≤ 7 := by
  have h := observed_sites run
  constructor
  · simpa [localEvents, sites, localRole] using prefix_filter_le localRole h
  · simpa [nativeEvents, sites, localRole] using prefix_filter_le (fun r => !localRole r) h

/-- Requests actually inspected by the maintained replay, including the first
association, width, or local-answer rejection. Extra supplied calls after
termination or failure are not treated as executed. -/
def replayEvents : Recovery.Plan α → List Recovery.Call → List String
  | .request op next, c :: cs =>
    op.role :: if op.Valid ∧ c.role = op.role ∧ c.input = op.input ∧
        c.output.size = op.width ∧
        (Economics.localAnswer op).all (fun expected => expected == c.output) then
      replayEvents (next c.output) cs
    else []
  | _, _ => []

private theorem replay_observed (program : Recovery.Plan α) (calls : List Recovery.Call) :
    Observed program (replayEvents program calls) := by
  induction program generalizing calls with
  | done a => exact .stop _
  | failed e => exact .stop _
  | request op next ih =>
    cases calls with
    | nil => exact .stop _
    | cons c cs =>
      simp only [replayEvents]
      split
      · exact .request op next c.output _ (ih c.output cs)
      · exact .request op next c.output _ (.stop _)

/-- Counts for actual local replay, irrespective of its result or the length
of the untrusted supplied transcript. -/
theorem replay_work (input : Recovery.Input) (calls : List Recovery.Call) :
    (replayEvents (Recovery.plan input) calls).length ≤ 12 ∧
    localEvents (replayEvents (Recovery.plan input) calls) ≤ 5 ∧
    nativeEvents (replayEvents (Recovery.plan input) calls) ≤ 7 := by
  have h := replay_observed (Recovery.plan input) calls
  exact ⟨observed_count h, observed_inventory h⟩

private theorem fits_runs {p : Recovery.Primitives} {program : Recovery.Plan α}
    {calls : List Recovery.Call} {a : α} {ss}
    (fit : Fits ss program) (run : Economics.TraceRuns p program calls a) :
    ss = calls.map Recovery.Call.role := by
  induction run generalizing ss with
  | done a => simpa [Fits] using fit
  | request op next c cs a valid role input answer width tail ih =>
    cases ss with
    | nil => simp [Fits] at fit
    | cons s ss =>
      obtain ⟨eq, more⟩ := fit
      simp only [List.map_cons]
      rw [← eq, ← role, ih (more c.output)]

/-- Every complete successful recovery trace has all twelve sites exactly
once and in source order. This is derived from the program, not assumed as a
trace-length bound. -/
theorem successful_sites {p : Recovery.Primitives} {input calls note}
    (run : Economics.TraceRuns p (Recovery.plan input) calls note) :
    calls.map Recovery.Call.role = sites := (fits_runs (plan_fits input) run).symm

theorem successful_inventory {p : Recovery.Primitives} {input calls note}
    (run : Economics.TraceRuns p (Recovery.plan input) calls note) :
    calls.length = 12 ∧ localEvents (calls.map Recovery.Call.role) = 5 ∧
    nativeEvents (calls.map Recovery.Call.role) = 7 := by
  have h := successful_sites run
  have len := congrArg List.length h
  simp [sites] at len
  refine ⟨len, ?_, ?_⟩ <;> simp [h, localEvents, nativeEvents, sites, localRole]

/-- Message bytes passed to the five locally implemented hashes, excluding
their 16-byte personalizations. Nonlocal operations have no local message. -/
def localMessage : Recovery.Operation → Option ByteArray
  | .Ock cv cmx epk => some (Recovery.zeros 32 ++ cv ++ cmx ++ epk)
  | .Kdf shared epk => some (shared ++ epk)
  | .Esk seed rho => some (seed ++ ByteArray.empty.push 4 ++ rho)
  | .Psi seed rho => some (seed ++ ByteArray.empty.push 9 ++ rho)
  | .Rcm seed gd pkd value rho psi =>
      some (seed ++ ByteArray.empty.push 11 ++ gd ++ pkd ++ value ++ rho ++ psi)
  | _ => none

private theorem replay_roles {program : Recovery.Plan α} {ss calls result}
    (fit : Fits ss program) (ok : Economics.replayLocal program calls = .ok result) :
    ss = calls.map Recovery.Call.role := by
  induction program generalizing ss calls with
  | done a =>
    cases calls with
    | nil => simpa [Fits] using fit
    | cons c cs => simp [Economics.replayLocal] at ok
  | failed e => simp [Economics.replayLocal] at ok
  | request op next ih =>
    cases ss with
    | nil => simp [Fits] at fit
    | cons s ss =>
      cases calls with
      | nil => simp [Economics.replayLocal] at ok
      | cons c cs =>
        simp only [Economics.replayLocal] at ok
        split at ok
        · next associated =>
          obtain ⟨_, role, _, _, _⟩ := associated
          obtain ⟨eq, more⟩ := fit
          simp only [List.map_cons]
          rw [← eq, ← role, ih c.output (more c.output) ok]
        · contradiction

/-- An accepted local replay has exactly the physical site inventory even
without assuming a correct or available native implementation. -/
theorem replay_success_inventory {input calls note}
    (ok : Economics.replayLocal (Recovery.plan input) calls = .ok note) :
    calls.length = 12 ∧ localEvents (calls.map Recovery.Call.role) = 5 ∧
    nativeEvents (calls.map Recovery.Call.role) = 7 := by
  have roles := (replay_roles (plan_fits input) ok).symm
  have len := congrArg List.length roles
  simp [sites] at len
  refine ⟨len, ?_, ?_⟩ <;> simp [roles, localEvents, nativeEvents, sites, localRole]

/-- Fixed BLAKE2b message lengths, in bytes, excluding personalization. -/
def localMessageSize : Recovery.Operation → Nat
  | .Ock .. => 128
  | .Kdf .. => 64
  | .Esk .. | .Psi .. => 65
  | .Rcm .. => 169
  | _ => 0

theorem local_message_size {op message}
    (valid : op.Valid) (message_eq : localMessage op = some message) :
    message.size = localMessageSize op := by
  cases op <;> simp only [localMessage, Option.some.injEq, reduceCtorEq] at message_eq
  all_goals subst message
  all_goals simp_all [localMessageSize, Recovery.Operation.Valid, Recovery.zeros, Recovery.le,
    Zcash.Encoding.Fields.appendLE_size, ByteArray.size_append, ByteArray.size_push]

/-- Only valid domains reach local-answer computation in replay. The maximum
is per hash request and excludes personalization and hash padding. -/
theorem local_message_bound {op message}
    (valid : op.Valid) (message_eq : localMessage op = some message) :
    message.size ≤ 169 := by
  cases op <;> simp only [localMessage, Option.some.injEq, reduceCtorEq] at message_eq
  all_goals subst message
  all_goals simp_all [Recovery.Operation.Valid, Recovery.zeros, Recovery.le,
    Zcash.Encoding.Fields.appendLE_size, ByteArray.size_append, ByteArray.size_push]

/-- Local BLAKE2b message-byte charge attached to each physical site. -/
def siteHashBytes (role : String) : Nat :=
  if role == "ock" then 128 else if role == "kdf" then 64
  else if role == "esk" then 65 else if role == "psi" then 65
  else if role == "rcm" then 169 else 0

theorem local_message_site {op message}
    (valid : op.Valid) (message_eq : localMessage op = some message) :
    message.size = siteHashBytes op.role := by
  rw [local_message_size valid message_eq]
  cases op <;> rfl

/-- At most 491 unpadded message bytes are passed to local BLAKE2b sites
per Action. The bound is derived from the ordered site prefix and fixed
well-formed local message sizes; it excludes personalization and native work. -/
theorem observed_hash_bytes {input roles}
    (run : Observed (Recovery.plan input) roles) :
    (roles.map siteHashBytes).sum ≤ 491 := by
  obtain ⟨rest, same⟩ := observed_sites run
  have h := congrArg (fun rs => (rs.map siteHashBytes).sum) same
  simp [sites, siteHashBytes] at h
  omega

/-- Count every paired supplied Action and trace, even those which an earlier
failure would prevent the row checker from reaching. -/
def pairedReplayEvents (raw : ByteArray) (actions : List Zcash.Pools.Orchard.WireV5.Action.View)
    (traces : List Recovery.Trace) : List (List String) :=
  (actions.zip traces).map fun (a, t) => replayEvents (Recovery.plan (a.materialize raw)) t.calls

theorem paired_replay_work (raw : ByteArray) (actions : List Zcash.Pools.Orchard.WireV5.Action.View)
    (traces : List Recovery.Trace) :
    ((pairedReplayEvents raw actions traces).map List.length).sum ≤ 12 * actions.length ∧
    ((pairedReplayEvents raw actions traces).map localEvents).sum ≤ 5 * actions.length ∧
    ((pairedReplayEvents raw actions traces).map nativeEvents).sum ≤ 7 * actions.length := by
  induction actions generalizing traces with
  | nil => simp [pairedReplayEvents]
  | cons a actions ih =>
    cases traces with
    | nil => simp [pairedReplayEvents]
    | cons t traces =>
      have h := replay_work (a.materialize raw) t.calls
      have tail := ih traces
      simp only [pairedReplayEvents, List.zip_cons_cons, List.map_cons, List.sum_cons,
        List.length_cons, Nat.mul_succ] at tail ⊢
      omega

/-- Successful row checking consumes exactly one trace and output per
source Action, rather than silently dropping a suffix. -/
theorem checkRows_cardinality {raw digest branch i actions traces outputs}
    (ok : Economics.checkRows raw digest branch i actions traces outputs = .ok ()) :
    traces.length = actions.length ∧ outputs.length = actions.length := by
  induction actions generalizing i traces outputs with
  | nil => cases traces <;> cases outputs <;> simp [Economics.checkRows] at ok ⊢
  | cons a actions ih =>
    cases traces with
    | nil => cases outputs <;> simp [Economics.checkRows] at ok
    | cons t traces =>
      cases outputs with
      | nil => simp [Economics.checkRows] at ok
      | cons o outputs =>
        rw [Economics.checkRows] at ok
        split at ok
        · cases ran : Economics.replayLocal (Recovery.plan (a.materialize raw)) t.calls with
          | error e => simp [ran] at ok
          | ok n =>
            rw [ran] at ok
            simp only at ok
            split at ok
            · contradiction
            · split at ok
              · contradiction
              · have tail := ih ok
                simp [tail.1, tail.2]
        · contradiction

/-- The actual row checker accepts exactly one complete, twelve-call trace per
Action. No cryptographic correctness hypothesis is needed for this count.
This does not meter native work used to produce the trace. -/
theorem checkRows_work {raw digest branch i actions traces outputs}
    (ok : Economics.checkRows raw digest branch i actions traces outputs = .ok ()) :
    (traces.map (fun t => t.calls.length)).sum = 12 * actions.length ∧
    (traces.map (fun t => localEvents (t.calls.map Recovery.Call.role))).sum =
      5 * actions.length ∧
    (traces.map (fun t => nativeEvents (t.calls.map Recovery.Call.role))).sum =
      7 * actions.length := by
  induction actions generalizing i traces outputs with
  | nil => cases traces <;> cases outputs <;> simp [Economics.checkRows] at ok ⊢
  | cons a actions ih =>
    cases traces with
    | nil => cases outputs <;> simp [Economics.checkRows] at ok
    | cons t traces =>
      cases outputs with
      | nil => simp [Economics.checkRows] at ok
      | cons o outputs =>
        rw [Economics.checkRows] at ok
        split at ok
        · cases ran : Economics.replayLocal (Recovery.plan (a.materialize raw)) t.calls with
          | error e => simp [ran] at ok
          | ok n =>
            rw [ran] at ok
            simp only at ok
            split at ok
            · contradiction
            · split at ok
              · contradiction
              · have head := replay_success_inventory ran
                have tail := ih ok
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
                omega
        · contradiction

/-- The inventory applies to the actual accepted job, including the job's
source-derived ordered Action list. -/
theorem checkRecovery_work {job : Economics.RecoveryJob} {r : Economics.Replies}
    (ok : Economics.checkRecovery job r = .ok ()) :
    (r.ironwoodRecovery.map (fun t => t.calls.length)).sum = 12 * job.actions.length ∧
    (r.ironwoodRecovery.map (fun t => localEvents (t.calls.map Recovery.Call.role))).sum =
      5 * job.actions.length ∧
    (r.ironwoodRecovery.map (fun t => nativeEvents (t.calls.map Recovery.Call.role))).sum =
      7 * job.actions.length := by
  unfold Economics.checkRecovery at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · split at ok
      · contradiction
      · cases ran : Economics.checkRows job.source.bytes job.rawSha256 job.branchId 0
            job.actions r.ironwoodRecovery r.recoveredOutputs with
        | error e => simp [ran, Except.mapError] at ok
        | ok u =>
          cases u
          exact checkRows_work ran

/-- Successful complete rows have one full transcript per original Action.
The totals are request counts, not a bound on provider implementation work. -/
theorem completeRows_work {p raw digest branch i actions traces outputs}
    (rows : Economics.CompleteRows p raw digest branch i actions traces outputs) :
    (traces.map (fun t => t.calls.length)).sum = 12 * actions.length ∧
    (traces.map (fun t => localEvents (t.calls.map Recovery.Call.role))).sum =
      5 * actions.length ∧
    (traces.map (fun t => nativeEvents (t.calls.map Recovery.Call.role))).sum =
      7 * actions.length := by
  induction rows with
  | nil => simp
  | cons i a actions t traces o outputs n block epoch index original width execution sdk projected tail ih =>
    have h := successful_inventory execution
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

end Zcash.Experimental.NU8.Resources.Recovery
