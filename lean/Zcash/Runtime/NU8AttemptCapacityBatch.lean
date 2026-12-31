module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8BatchOwner
import all Zcash.Runtime.NU8BatchWire
import all Zcash.Runtime.NU8BatchPublication
import all Zcash.Runtime.NU8BatchOwnerProofs
public import Zcash.Runtime.NU8BatchOwnerProofs
public import Zcash.Runtime.NU8AttemptCapacity

public section
namespace Zcash.Runtime.NU8AttemptCapacity

open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity
open Parallel.SpendBatch

/-- The selected mode belongs to the same live owner the worker consults;
no external quota resets accompany an attempt. -/
structure BatchSelection (p : NU8Acceptance.Providers) (h : NU8BatchOwner.Handle)
    (mode : Mode) (live : World → Prop) (s : World) : Prop where
  handle : p.batch = some h
  snapshot : At (NU8BatchOwner.mode h) s (fun selected t => selected = some mode ∧ live t)
  report : Live live (NU8BatchOwner.reportDocument h)

/-- The issued groups are those of the selected wire request grammar, at
their original positions. Switching to local Action does not split a
SpendAuth group or change its elements. -/
def batchGroups (p : NU8Acceptance.Providers) (check : Action) (plan : Parallel.Plan)
    (limits : NU8MixedShieldedWire.Limits) : Except String (List (Parallel.SpendBatch.Group plan)) := do
  let row := match check with
    | none => NU8BatchWire.request plan limits p.localSapling.isSome
    | some _ => NU8BatchWire.requestLocalAction plan limits p.localSapling.isSome
  return (← plan.shielded.zipIdx.mapM row).filterMap (·.group)

/-- Sufficient declared quota at the batch collector's entrance. `width`
and `quota` are read from the handle that will issue and settle attempts.
The caller must cover the whole reached group inventory, including the
possible individual fallback path, without changing either configuration. -/
def Funded (h : NU8BatchOwner.Handle) (lock : NU8BatchOwner.LockModel h)
    (groups : List (Parallel.SpendBatch.Group plan)) (s : World) : Prop :=
  (lock.state s).owner.issued.size + (groups.map h.auditAttempts).sum ≤ h.cap ∧
  ∀ g ∈ groups, g.members.length ≤ h.config.quota.val

structure BatchSetup extends Setup where
  limits : Parallel.Limits
  private lifetime : IO.Ref (Option NU8Acceptance.BatchLifetime)

def BatchSetup.backend (config : BatchSetup) (p : NU8Acceptance.Providers) (session : Nat)
    (h : NU8BatchOwner.Handle) (check : Action) (mode : Mode) : BatchBackend IO :=
  ⟨config.toSetup.actionTree p (config.toSetup.base p check session),session,NU8Acceptance.realization p,config.limits,
    NU8Acceptance.collectBatchWithAction p h config.log (config.toSetup.observers p check) config.localSapling
      config.lifetime (check.map fun verify => (verify,mode))⟩

theorem BatchSetup.build_eq (config : BatchSetup) (p : NU8Acceptance.Providers) (session : Nat)
    (h : NU8BatchOwner.Handle) (check : Action) (mode : Mode) :
    (config.backend p session h check mode).ordinary.build = p.scripts.pq.identity := by
  cases hs : p.localPedersen <;> cases ha : p.localSinsemilla <;>
    simp only [BatchSetup.backend,Setup.base,Setup.actionTree,hs,ha,Bool.false_eq_true,↓reduceIte] <;> rfl

def BatchSetup.FreshLifetime (config : BatchSetup) (u v : World) : Prop :=
  (IO.mkRef none : IO _) u = .ok config.lifetime v

/-- The extra batch setup reads its actual plan limits, then allocates an
empty lifetime cell in the same attempt. -/
structure BatchSetup.Reached (config : BatchSetup) (p : NU8Acceptance.Providers) (live : World → Prop)
    (q : Scope) (entry : World) (job : Nat) (s : World) : Prop where
  formed : ∃ start middle, SetupReach p live q entry job config.toSetup start ∧
    readLimits p (p.workers.getD 1) start = .ok config.limits middle ∧
    config.FreshLifetime middle s

def BatchSetup.Loaded (config : BatchSetup) (h : NU8BatchOwner.Handle)
    (token : NU8BatchOwner.Token plan) (s t : World) : Prop :=
  (config.lifetime.get : IO _) s = .ok (some ⟨NU8BatchOwner.claim h token,NU8BatchOwner.retire h token⟩) t

/-- After a claim the original cell still contains the original hooks. The
finalizer calls `retire` once on the same token; that token may already be
consumed, in which case retirement is harmless. -/
structure BatchSetup.Retirement (config : BatchSetup) (live : World → Prop)
    (h : NU8BatchOwner.Handle) (token : NU8BatchOwner.Token plan) (s : World) where
  readAt : World
  finish : World
  loaded : config.Loaded h token s readAt
  retired : NU8BatchOwner.retire h token readAt = .ok () finish
  ready : live finish

private def BatchSetup.publicationConfig (config : BatchSetup) : NU8BatchPublication.Configuration :=
  ⟨config.job,config.sapling,config.action,config.stages,config.log,config.jubjub,config.localSapling,
    config.pallas,config.limits,config.lifetime⟩

/-- The selected collector really installed these hooks after beginning
the indicated token at the exact plan. -/
def BatchSetup.Installed (config : BatchSetup) (h : NU8BatchOwner.Handle)
    (token : NU8BatchOwner.Token plan) (u v : World) : Prop :=
  (config.lifetime.set (some ⟨NU8BatchOwner.claim h token,NU8BatchOwner.retire h token⟩) : IO Unit) u = .ok () v

/-- The live token recovered from the actual successful run of the
collector, not independently chosen at publication time. -/
structure CollectedOwner (config : BatchSetup) (h : NU8BatchOwner.Handle) (check : Action) (mode : Mode)
    (plan : Parallel.Plan) where private mk ::
  token : NU8BatchOwner.Token plan
  beginAt : World
  installAt : World
  wireAt : World
  began : match check with
    | none => NU8BatchOwner.begin h plan beginAt = .ok token installAt
    | some _ => NU8BatchOwner.beginSelected h plan mode beginAt = .ok (.ok token) installAt
  installed : config.Installed h token installAt wireAt

private theorem BatchSetup.existsOwner {p h check mode session config plan rows s t}
    (call : (config.backend p session h check mode).collect plan s = .ok (.ok rows) t) :
    Nonempty (CollectedOwner config h check mode plan) := by
  let c := config.publicationConfig
  cases hc : check with
  | none =>
    have ran : Returned (NU8Acceptance.collectBatch p h c.log (c.observe p) c.localSapling c.lifetime plan)
      (.ok rows) := ⟨s,t,by simpa only [BatchSetup.backend,hc,Option.map_none,NU8Acceptance.collectBatch,
        c,BatchSetup.publicationConfig,NU8BatchPublication.Configuration.observe,Setup.observers,
        Setup.pallasEnabled,Option.isNone_none,Bool.true_and] using call⟩
    obtain ⟨trace⟩ := NU8BatchPublication.collected_wire ran
    exact ⟨⟨trace.live,trace.beginAt,trace.installAt,trace.wireAt,trace.began,trace.installed⟩⟩
  | some verify =>
    have ran : Returned (NU8Acceptance.collectBatchWithAction p h c.log {c.observe p with action := none}
      c.localSapling c.lifetime (some (verify,mode)) plan) (.ok rows) :=
      ⟨s,t,by simpa only [BatchSetup.backend,hc,Option.map_some,c,BatchSetup.publicationConfig,
        NU8BatchPublication.Configuration.observe,Setup.observers,Setup.pallasEnabled,Option.isNone_some,
        Bool.false_and,Bool.false_eq_true,↓reduceIte] using call⟩
    obtain ⟨trace⟩ := NU8BatchPublication.collected_action_wire ran
    exact ⟨⟨trace.live,trace.beginAt,trace.installAt,trace.wireAt,trace.began,trace.installed⟩⟩

/-- Recover the token from this collector return, solely for proof readback.
Neither the runtime worker nor a caller allocates another token here. -/
noncomputable def BatchSetup.collectedOwner {p h check mode session config plan rows s t}
    (call : (config.backend p session h check mode).collect plan s = .ok (.ok rows) t) :
    CollectedOwner config h check mode plan :=
  Classical.choice (BatchSetup.existsOwner call)

/-- At the actual claim linearization point, the token must still be current
and all of its groups settled. Mere serializability does not imply this:
another invocation could have retired the token before the lock was taken. -/
def SettledClaim {h : NU8BatchOwner.Handle} (lock : NU8BatchOwner.LockModel h)
    (token : NU8BatchOwner.Token plan) (s : World) (result : Bool) (t : World) : Prop :=
  ∃ read written, (lock.state s).Continues read ∧
    NU8BatchOwner.LiveEffect read token false NU8BatchOwner.State.claim result written ∧
    written.Continues (lock.state t) ∧
    ∃ current, read.live = some current ∧ current.key = token.key ∧
      current.busy = false ∧ current.pending = none

private theorem SettledClaim.accepted {h : NU8BatchOwner.Handle} {lock : NU8BatchOwner.LockModel h}
    {plan} {token : NU8BatchOwner.Token plan} {s result t} (settled : SettledClaim lock token s result t) :
    result = true := by
  obtain ⟨_,_,_,effect,_,current,openAt,key,idle,complete⟩ := settled
  rcases effect with ⟨_,_,wrong⟩ | ⟨active,same,_,value,_⟩
  · exact (wrong current openAt key).elim
  · have eq := Option.some.inj (same.symm.trans openAt)
    subst active
    simpa [NU8BatchOwner.State.claim,idle,complete] using value.symm

/-- Availability at the claim boundary is tied to the exact private
lifetime write of the collector and to the one owner that made it. The
condition is at the core's exit, not at fresh allocation, and excludes
concurrent invalidation only during the still-live claim. -/
structure ClaimUse (live : World → Prop) (h : NU8BatchOwner.Handle) (lock : NU8BatchOwner.LockModel h)
    (config : BatchSetup) (token : NU8BatchOwner.Token plan) (entries : List OwnedEntry) (s : World) where
  readAt : World
  claimedAt : World
  loaded : config.Loaded h token s readAt
  readFrame : (lock.state s).Continues (lock.state readAt)
  result : Bool
  claimReturned : NU8BatchOwner.claim h token readAt = .ok result claimedAt
  settled : SettledClaim lock token readAt result claimedAt
  retirement : config.Retirement live h token claimedAt
  retirementFrame : (lock.state claimedAt).Continues (lock.state retirement.readAt)
  /-- All exported conditional observations belong to the same live
  journal, including after any earlier failed or abandoned attempt. -/
  trace : ∀ row ∈ entries, (lock.state s).HasEntry row

theorem ClaimUse.claim {h : NU8BatchOwner.Handle} {lock : NU8BatchOwner.LockModel h}
    {plan} {token : NU8BatchOwner.Token plan} {live config entries s}
    (use : ClaimUse live h lock config token entries s) :
    NU8BatchOwner.claim h token use.readAt = .ok true use.claimedAt :=
  use.settled.accepted ▸ use.claimReturned

theorem ClaimUse.entriesAfterClaim {h : NU8BatchOwner.Handle} {lock : NU8BatchOwner.LockModel h}
    {plan} {token : NU8BatchOwner.Token plan} {live config entries s}
    (use : ClaimUse live h lock config token entries s) :
    ∀ row ∈ entries, (lock.state use.claimedAt).HasEntry row :=
  fun row seen => (use.readFrame.trans (lock.claim_history use.claimReturned)).hasEntry (use.trace row seen)

theorem ClaimUse.entriesAfterRetire {h : NU8BatchOwner.Handle} {lock : NU8BatchOwner.LockModel h}
    {plan} {token : NU8BatchOwner.Token plan} {live config entries s}
    (use : ClaimUse live h lock config token entries s) :
    ∀ row ∈ entries, (lock.state use.retirement.finish).HasEntry row :=
  fun row seen => (use.retirementFrame.trans (lock.retire_history use.retirement.retired)).hasEntry
    (use.entriesAfterClaim row seen)

private def Claimed (live : World → Prop) (h : NU8BatchOwner.Handle) (lock : NU8BatchOwner.LockModel h)
    (config : BatchSetup) (q : Scope) (x : Prescription)
    (r : Except Failure (Ready q)) (s : World) : Prop :=
  live s ∧ ∃ out, r = .ok out ∧ out.after = x.after q.before ∧
    ∃ (plan : Parallel.Plan) (token : NU8BatchOwner.Token plan),
      Nonempty (ClaimUse live h lock config token out.assurance.entries s)

private theorem retire_at {live : World → Prop} {config : BatchSetup}
    {h : NU8BatchOwner.Handle} {token : NU8BatchOwner.Token plan} {s : World}
    (retire : config.Retirement live h token s) :
    At (do if let some issued ← config.lifetime.get then issued.retire) s (fun _ t => live t) := by
  have loaded := retire.loaded
  unfold BatchSetup.Loaded at loaded
  refine At.bind (p := fun hooks t =>
    hooks = some ⟨NU8BatchOwner.claim h token,NU8BatchOwner.retire h token⟩ ∧ t = retire.readAt)
    ⟨_,_,loaded,rfl,rfl⟩ ?_
  rintro _ _ ⟨rfl,rfl⟩
  exact ⟨_,_,retire.retired,retire.ready⟩

/-- The state and conditional observations are those of the same installed
candidate. The trace witness survives the actual claim and retirement;
a mode switch does not reconstruct or replace the issued rows. -/
def PrescribedOut {h : NU8BatchOwner.Handle} (lock : NU8BatchOwner.LockModel h)
    (q : Scope) (x : Prescription) (r : Except Failure (Ready q)) : Prop :=
  ∃ out, r = .ok out ∧ out.after = x.after q.before ∧
    ∃ retiredAt, ∀ entry ∈ out.assurance.entries, (lock.state retiredAt).HasEntry entry

/-- After legal owner steps, readback joins both the frozen request and the
terminal row at the original ticket. In particular a retry cannot replace
the observation of an earlier successful claim. -/
theorem ClaimUse.rows {h : NU8BatchOwner.Handle} {lock : NU8BatchOwner.LockModel h}
    {live config plan} {token : NU8BatchOwner.Token plan} {entries u s t rows}
    (claimed : ClaimUse live h lock config token entries u)
    (continued : (lock.state u).Continues (lock.state s))
    (trace : NU8BatchOwner.sessionTrace h s = .ok rows t) :
    ∀ entry ∈ entries, rows[entry.row.sequence]? = some (entry.request,entry.row) :=
  fun entry member => lock.entry_at_trace (claimed.trace entry member) continued trace

set_option maxHeartbeats 1500000 in
private theorem selected_batch {p : NU8Acceptance.Providers} {check : Action}
    {h mode session traces record q s live} {P : Except Failure (Ready q) → Prop} (noCompare : p.redpallas = none)
    (selected : BatchSelection p h mode live s)
    (body : ∀ t, NU8BatchOwner.mode h s = .ok (some mode) t → live t →
      At (NU8Acceptance.attemptWithAction p session traces id (some h)
      (check.map fun c => (c,some mode)) q record) t (fun r u => live u ∧ P r)) :
    At (selectedWorker p check session traces record q) s (fun r t => live t ∧ P r) := by
  cases record with
  | none =>
    cases check with
    | none =>
      simp only [selectedWorker,NU8Acceptance.attemptAuthorized,NU8Acceptance.attemptSelected,selected.handle]
      apply (At.capture selected.snapshot).bind
      intro chosen t ⟨read,same,ht⟩
      subst chosen
      exact body t read ht
    | some check =>
      simp only [selectedWorker,NU8Acceptance.attemptAuthorized,noCompare,Option.isSome,Bool.false_eq_true,↓reduceIte,
        selected.handle]
      apply (At.capture selected.snapshot).bind
      intro chosen t ⟨read,same,ht⟩
      subst chosen
      exact body t read ht
  | some emit =>
    simp only [selectedWorker,NU8Acceptance.attemptRecordAuthorized,noCompare,Option.isSome,Bool.and_false,
      Bool.false_eq_true,↓reduceIte,selected.handle]
    apply (At.capture selected.snapshot).bind
    intro chosen t ⟨read,same,ht⟩
    subst chosen
    exact body t read ht

set_option maxHeartbeats 1500000 in
/-- Adequacy on the real selected batch branch. The world-specific owner
trace hypothesis ties the reached collector and installed rows to the
private claim/retire actions of that same token, not another owner or
proof session. -/
theorem batch_authorized_complete {p : NU8Acceptance.Providers} {live h mode check session traces record q x plan r s m job}
    (noConflict : (p.localRedJubjub && p.localSapling.isSome) = false) (noCompare : p.redpallas = none)
    (profile : Profile p q) (e : Effects p live) (selection : BatchSelection p h mode live s)
    (rounds : ∀ t, NU8BatchOwner.mode h s = .ok (some mode) t → RoundSetup p live t job)
    (source : Acceptance.Admitted m q x plan p.scripts.pq.identity r) (prior : Fidelity m q.before)
    (initialS : Zcash.Validation.Historical.SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : Zcash.Validation.Historical.NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (time : Header.Eligible q x.block)
    (primitives : ∀ entry, NU8BatchOwner.mode h s = .ok (some mode) entry →
      ∀ (config : BatchSetup) u, config.Reached p live q entry job u →
      Services live m (config.backend p session h check mode).ordinary q x)
    (lock : NU8BatchOwner.LockModel h)
    (funding : ∀ entry, NU8BatchOwner.mode h s = .ok (some mode) entry →
      ∀ (config : BatchSetup) start, config.Reached p live q entry job start →
      ∀ c, Demanded q x c →
      let b := config.backend p session h check mode
      let bp := Parallel.Plan.ofPrepared b.session b.realization b.limits c plan
      ∀ u, live u → CollectReached b.ordinary q start c x.header u →
      ∃ limits groups, batchGroups p check bp limits = .ok groups ∧ Funded h lock groups u)
    (collect : ∀ entry, NU8BatchOwner.mode h s = .ok (some mode) entry →
      ∀ (config : BatchSetup) start, config.Reached p live q entry job start →
      ∀ c, Demanded q x c →
      let b := config.backend p session h check mode
      let bp := Parallel.Plan.ofPrepared b.session b.realization b.limits c plan
      ∀ u, live u → CollectReached b.ordinary q start c x.header u →
      ∀ limits groups, batchGroups p check bp limits = .ok groups →
      Funded h lock groups u → At (b.collect bp) u (fun result v =>
        live v ∧ ∃ observed, result = .ok observed ∧ BatchSource bp r observed))
    (uses : ∀ entry, NU8BatchOwner.mode h s = .ok (some mode) entry →
      ∀ (config : BatchSetup) start, config.Reached p live q entry job start →
      ∀ t c, live t → Demanded q x c →
      let b := config.backend p session h check mode
      let bp := Parallel.Plan.ofPrepared b.session b.realization b.limits c plan
      ∀ (observed : Batch.Answers bp) entered done,
      CollectReached b.ordinary q start c x.header entered →
      ∀ collected : b.collect bp entered = .ok (.ok observed) done,
      BatchSource bp r observed →
      Nonempty (ClaimUse live h lock config (BatchSetup.collectedOwner collected).token observed.entries t))
    (output : RecordOutput live record) :
    At (selectedWorker p check session traces record q) s
      (fun result t => live t ∧ PrescribedOut lock q x result) := by
  apply selected_batch noCompare selection
  intro u modeRead _
  let round := rounds u modeRead
  unfold NU8Acceptance.attemptWithAction
  dsimp only
  simp only [noConflict,Bool.false_eq_true,↓reduceIte,id_eq]
  refine At.bind (p := fun j v => j = .ok job ∧ v = round.middle)
    ⟨_,_,round.sapling,rfl,rfl⟩ ?_
  rintro _ _ ⟨rfl,rfl⟩
  refine At.bind (p := fun j v => j = .ok job ∧ v = round.finish)
    ⟨_,_,round.action,rfl,rfl⟩ ?_
  rintro _ _ ⟨rfl,rfl⟩
  let s₂ := round.finish
  have l₂ := round.ready
  simp only [BEq.rfl,↓reduceIte]
  apply (At.capture (e.refs.alloc (#[] : Array Json) s₂ l₂)).bind
  intro sapling s₃ ⟨rS,l₃⟩
  apply (At.capture (e.refs.alloc (#[] : Array Json) s₃ l₃)).bind
  intro action s₄ ⟨rA,l₄⟩
  apply (At.capture (e.refs.alloc (#[] : Array String) s₄ l₄)).bind
  intro stages s₅ ⟨rStages,l₅⟩
  apply (At.capture (log_alloc e.refs _ s₅ l₅)).bind
  intro log s₆ ⟨rLog,l₆⟩
  apply (At.capture (e.refs.alloc (#[] : Array Json) s₆ l₆)).bind
  intro jubjub s₇ ⟨rJ,l₇⟩
  apply (At.capture (e.refs.alloc (#[] : Array Json) s₇ l₇)).bind
  intro localSapling s₈ ⟨rLS,l₈⟩
  apply (At.capture (e.refs.alloc (#[] : Array Json) s₈ l₈)).bind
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
    io_ref e.refs at w using hw; intro _ v hv
    io_ref e.refs at v using hv; intro _ z hz
    exact At.pure hz
  apply (At.capture (limitsLive s₉ l₉)).bind
  intro limits s₁₀ ⟨limitsRead,l₁₀⟩
  apply (At.capture (e.refs.alloc (none : Option NU8Acceptance.BatchLifetime) s₁₀ l₁₀)).bind
  intro lifetime s₁₁ ⟨lifetimeRead,l₁₁⟩
  let config : BatchSetup := ⟨a,limits,lifetime⟩
  have reached : config.Reached p live q u job s₁₁ := ⟨s₉,s₁₀,setup,limitsRead,lifetimeRead⟩
  have validation := batch_complete_owned (primitives u modeRead config s₁₁ reached)
    ((config.build_eq p session h check mode).symm ▸ source)
    prior initialS initialM time (fun c demand w hw entered => by
      obtain ⟨limits,groups,requests,funded⟩ := funding u modeRead config s₁₁ reached c demand w hw entered
      exact collect u modeRead config s₁₁ reached c demand w hw entered limits groups requests funded) l₁₁
  have run := checked_run profile (s := s₁₁) (post := Claimed live h lock config q x) (by
    obtain ⟨_,t,result,hl,out,rfl,after,c,demand,observed,⟨entered,done,collectorAt,collected⟩,joined,entries,_⟩ :=
      validation
    exact ⟨_,t,result,hl,out,rfl,after,_,(BatchSetup.collectedOwner collected).token,entries.symm ▸
      uses u modeRead config s₁₁ reached t c hl demand observed entered done collectorAt collected joined⟩)
  -- A failed claim uses the existing early return. Here the primitive
  -- `claim` is available for the exact loaded token, so execution reaches
  -- retirement and then the original batch observation tail.
  let checked (v : Except (Except Failure (Ready q)) (Except Failure (Ready q))) (t : World) : Prop :=
    live t ∧ ∃ out : Ready q, v = .ok (.ok out) ∧ out.after = x.after q.before ∧
      ∃ u, ∀ entry ∈ out.assurance.entries, (lock.state u).HasEntry entry
  apply At.bind (p := checked)
  · let beforeCleanup (result : Except (Except Failure (Ready q)) (Except Failure (Ready q))) (t : World) : Prop :=
      ∃ (out : Ready q), result = .ok (.ok out) ∧ out.after = x.after q.before ∧
        ∃ (plan : Parallel.Plan) (token : NU8BatchOwner.Token plan) (u : World)
          (use : ClaimUse live h lock config token out.assurance.entries u), use.claimedAt = t
    refine at_finally (p := beforeCleanup) ?_ ?_
    swap
    · intro _ t ⟨out,done,after,_,_,_,use,world⟩
      subst t
      exact (retire_at use.retirement).weaken (fun _ _ stillLive =>
        ⟨stillLive,out,done,after,use.retirement.finish,use.entriesAfterRetire⟩)
    apply At.bind (p := Claimed live h lock config q x)
    · cases hc : check <;>
        simp only [hc,BatchSetup.backend,config,Setup.base,Setup.actionTree,Setup.observers,
          Setup.pallasEnabled,Setup.workerCollector,Option.map_none,Option.map_some] at run ⊢ <;>
        exact run
    · intro result w ⟨hw,out,issued,after,_,token,⟨use⟩⟩
      subst result
      have read := use.loaded
      unfold BatchSetup.Loaded at read
      refine At.bind (p := fun hooks t =>
        hooks = some ⟨NU8BatchOwner.claim h token,NU8BatchOwner.retire h token⟩ ∧ t = use.readAt)
        ⟨_,_,read,rfl,rfl⟩ ?_
      rintro _ _ ⟨rfl,rfl⟩
      refine At.bind (p := fun accepted z => accepted = true ∧ z = use.claimedAt)
        ⟨_,_,use.claim,rfl,rfl⟩ ?_
      rintro _ _ ⟨rfl,rfl⟩
      exact At.pure ⟨out,rfl,after,_,token,w,use,rfl⟩
  · intro terminal w ⟨hw,out,done,after,claimedAt,issued⟩
    subst terminal
    try simp only [EarlyReturn.runK,io_pure_bind]
    apply (selection.report w hw).bind
    intro _ v hv
    io_ref e.refs at v using hv; intro _ y hy
    io_ref e.refs at y using hy; intro _ z hz
    io_ref e.refs at z using hz; intro _ u hu
    io_ref e.refs at u using hu; intro _ v hv
    io_ref e.refs at v using hv; intro _ y hy
    io_ref e.refs at y using hy; intro _ z hz
    io_ref e.refs at z using hz; intro _ u hu
    io_ref e.refs at u using hu; intro _ w hw
    have result : PrescribedOut lock q x (.ok out) := ⟨out,rfl,after,claimedAt,issued⟩
    cases localSaplingMode : p.localSapling <;> cases record <;>
      (try simp only [localSaplingMode,Option.isSome_none,Option.isSome_some,Bool.false_eq_true,↓reduceIte,io_pure_bind]) <;>
      attempt_tail e recording output into traces at w with hw and result

end Zcash.Runtime.NU8AttemptCapacity
