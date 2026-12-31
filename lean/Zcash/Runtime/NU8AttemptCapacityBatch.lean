module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8BatchOwner
import all Zcash.Runtime.NU8BatchWire
public import Zcash.Runtime.NU8BatchOwnerProofs
public import Zcash.Runtime.NU8AttemptCapacity

public section
namespace Zcash.Runtime.NU8AttemptCapacity

open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity
open Parallel.SpendBatch

/-- The selected mode belongs to the same live owner the worker consults;
no external quota resets accompany an attempt. -/
structure BatchSelection (p : NU8Acceptance.Providers) (h : NU8BatchOwner.Handle)
    (mode : Mode) (live : World → Prop) : Prop where
  handle : p.batch = some h
  snapshot : Service live (NU8BatchOwner.mode h) (some mode)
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

def BatchSetup.Loaded (config : BatchSetup) (live : World → Prop) (h : NU8BatchOwner.Handle)
    (token : NU8BatchOwner.Token plan) (s : World) : Prop :=
  At (config.lifetime.get : IO _) s (fun hooks t =>
    live t ∧ hooks = some ⟨NU8BatchOwner.claim h token,NU8BatchOwner.retire h token⟩)

def BatchSetup.Retirement (config : BatchSetup) (live : World → Prop) : Prop :=
  ∀ s hooks t, live s → (config.lifetime.get : IO _) s = .ok (some hooks) t → Live live hooks.retire

/-- Availability at the claim boundary is tied to the exact private
lifetime write of the collector and to the one owner that made it. The
condition is at the core's exit, not at fresh allocation, and excludes
concurrent invalidation only during the still-live claim. -/
structure ClaimUse (live : World → Prop) (h : NU8BatchOwner.Handle) (lock : NU8BatchOwner.LockModel h)
    (config : BatchSetup) (plan : Parallel.Plan) (q : Scope) (out : Ready q) (s : World) where
  token : NU8BatchOwner.Token plan
  loaded : config.Loaded live h token s
  claim : Service live (NU8BatchOwner.claim h token) true
  /-- All exported conditional observations belong to the same live
  journal, including after any earlier failed or abandoned attempt. -/
  trace : ∀ row ∈ out.assurance.entries, (lock.state s).HasEntry row

private def Claimed (live : World → Prop) (h : NU8BatchOwner.Handle) (lock : NU8BatchOwner.LockModel h)
    (config : BatchSetup) (q : Scope) (x : Prescription)
    (r : Except Failure (Ready q)) (s : World) : Prop :=
  live s ∧ ∃ out, r = .ok out ∧ out.after = x.after q.before ∧
    ∃ plan, Nonempty (ClaimUse live h lock config plan q out s)

private theorem retire_at {live : World → Prop} {config : BatchSetup}
    (refs : References live)
    (retire : config.Retirement live) : Live live (do if let some issued ← config.lifetime.get then issued.retire) := by
  intro s hs
  obtain ⟨hooks,t,read,ht⟩ := refs.read config.lifetime s hs
  refine (At.bind (act := (config.lifetime.get : IO _))
    (p := fun h w => (config.lifetime.get : IO _) s = .ok h w ∧ live w) ⟨hooks,t,read,read,ht⟩ ?_)
  intro r w ⟨observed,hw⟩
  cases r with
  | none => exact At.pure hw
  | some h => exact (retire s h w hs observed) w hw

/-- The state and conditional observations are those of the same installed
candidate. The trace witness is taken at the validation/claim boundary,
not from rows reconstructed after a mode switch. -/
def PrescribedOut {h : NU8BatchOwner.Handle} (lock : NU8BatchOwner.LockModel h)
    (q : Scope) (x : Prescription) (r : Except Failure (Ready q)) : Prop :=
  ∃ out, r = .ok out ∧ out.after = x.after q.before ∧
    ∃ claimedAt, ∀ entry ∈ out.assurance.entries, (lock.state claimedAt).HasEntry entry

/-- After legal owner steps, readback joins both the frozen request and the
terminal row at the original ticket. In particular a retry cannot replace
the observation of an earlier successful claim. -/
theorem ClaimUse.rows {h : NU8BatchOwner.Handle} {lock : NU8BatchOwner.LockModel h}
    {live config plan q out u s t rows} (claimed : ClaimUse live h lock config plan q out u)
    (continued : (lock.state u).Continues (lock.state s))
    (trace : NU8BatchOwner.sessionTrace h s = .ok rows t) :
    ∀ entry ∈ out.assurance.entries, rows[entry.row.sequence]? = some (entry.request,entry.row) :=
  fun entry member => lock.entry_at_trace (claimed.trace entry member) continued trace

set_option maxHeartbeats 1500000 in
private theorem selected_batch {p : NU8Acceptance.Providers} {check : Action}
    {h mode session traces record q s live} {P : Except Failure (Ready q) → Prop} (noCompare : p.redpallas = none)
    (selected : BatchSelection p h mode live) (hs : live s)
    (body : ∀ t, live t → At (NU8Acceptance.attemptWithAction p session traces id (some h)
      (check.map fun c => (c,some mode)) q record) t (fun r u => live u ∧ P r)) :
    At (selectedWorker p check session traces record q) s (fun r t => live t ∧ P r) := by
  cases record with
  | none =>
    cases check with
    | none =>
      simp only [selectedWorker,NU8Acceptance.attemptAuthorized,NU8Acceptance.attemptSelected,selected.handle]
      apply (selected.snapshot s hs).bind
      intro chosen t ⟨same,ht⟩
      subst chosen
      exact body t ht
    | some check =>
      simp only [selectedWorker,NU8Acceptance.attemptAuthorized,noCompare,Option.isSome,Bool.false_eq_true,↓reduceIte,
        selected.handle]
      apply (selected.snapshot s hs).bind
      intro chosen t ⟨same,ht⟩
      subst chosen
      exact body t ht
  | some emit =>
    simp only [selectedWorker,NU8Acceptance.attemptRecordAuthorized,noCompare,Option.isSome,Bool.and_false,
      Bool.false_eq_true,↓reduceIte,selected.handle]
    apply (selected.snapshot s hs).bind
    intro chosen t ⟨same,ht⟩
    subst chosen
    exact body t ht

set_option maxHeartbeats 1500000 in
/-- Adequacy on the real selected batch branch. The world-specific owner
trace hypothesis ties the reached collector and installed rows to the
private claim/retire actions of that same token, not another owner or
proof session. -/
theorem batch_authorized_complete {p : NU8Acceptance.Providers} {live h mode check session traces record q x plan r s m}
    (noConflict : (p.localRedJubjub && p.localSapling.isSome) = false) (noCompare : p.redpallas = none)
    (profile : Profile p q) (e : Effects p live) (selection : BatchSelection p h mode live)
    (source : Acceptance.Admitted m q x plan p.scripts.pq.identity r) (prior : Fidelity m q.before)
    (initialS : Zcash.Validation.Historical.SaplingTreeValidation.InitialRootAgreement m.pedersen q.before.profile)
    (initialM : Zcash.Validation.Historical.NoteTreeValidation.InitialRootAgreement m.sinsemilla)
    (time : Header.Eligible q x.block)
    (primitives : ∀ config : BatchSetup, config.job = e.round →
      Services live m (config.backend p session h check mode).ordinary q x)
    (lock : NU8BatchOwner.LockModel h)
    (funding : ∀ (config : BatchSetup) c, Demanded q x c →
      let b := config.backend p session h check mode
      let bp := Parallel.Plan.ofPrepared b.session b.realization b.limits c plan
      ∀ u, live u → ∃ limits groups, batchGroups p check bp limits = .ok groups ∧
        Service live (p.shieldedLimits.get : IO NU8MixedShieldedWire.Limits) limits ∧ Funded h lock groups u)
    (collect : ∀ (config : BatchSetup) c, Demanded q x c →
      let b := config.backend p session h check mode
      let bp := Parallel.Plan.ofPrepared b.session b.realization b.limits c plan
      ∀ u, live u → ∀ limits groups, batchGroups p check bp limits = .ok groups →
      Service live (p.shieldedLimits.get : IO NU8MixedShieldedWire.Limits) limits →
      Funded h lock groups u → At (b.collect bp) u (fun result v =>
        live v ∧ ∃ observed, result = .ok observed ∧ BatchSource bp r observed))
    (uses : ∀ (config : BatchSetup) (out : Ready q) t c, live t → Demanded q x c →
      let b := config.backend p session h check mode
      let bp := Parallel.Plan.ofPrepared b.session b.realization b.limits c plan
      ∀ (observed : Batch.Answers bp), Returned (b.collect bp) (.ok observed) →
      BatchSource bp r observed → out.assurance.entries = observed.entries →
      Nonempty (ClaimUse live h lock config bp q out t))
    (retire : ∀ config : BatchSetup, config.Retirement live)
    (output : RecordOutput live record) (hs : live s) :
    At (selectedWorker p check session traces record q) s
      (fun result t => live t ∧ PrescribedOut lock q x result) := by
  apply selected_batch noCompare selection hs
  intro u hu
  unfold NU8Acceptance.attemptWithAction
  dsimp only
  simp only [noConflict,Bool.false_eq_true,↓reduceIte,id_eq]
  apply (e.saplingRound u hu).bind
  intro saplingJob s₁ ⟨hsapling,l₁⟩
  subst saplingJob
  apply (e.actionRound s₁ l₁).bind
  intro actionJob s₂ ⟨haction,l₂⟩
  subst actionJob
  simp only [BEq.rfl,↓reduceIte]
  io_ref e.refs at s₂ using l₂; intro sapling s₃ l₃
  io_ref e.refs at s₃ using l₃; intro action s₄ l₄
  io_ref e.refs at s₄ using l₄; intro stages s₅ l₅
  apply (log_alloc e.refs _ s₅ l₅).bind; intro log s₆ l₆
  io_ref e.refs at s₆ using l₆; intro jubjub s₇ l₇
  io_ref e.refs at s₇ using l₇; intro localSapling s₈ l₈
  io_ref e.refs at s₈ using l₈; intro pallas s₉ l₉
  have limitsLive : Live live (NU8Acceptance.planLimits p (p.workers.getD 1)) := by
    intro w hw
    unfold NU8Acceptance.planLimits
    io_ref e.refs at w using hw; intro _ v hv
    io_ref e.refs at v using hv; intro _ z hz
    exact At.pure hz
  apply (limitsLive s₉ l₉).bind
  intro limits s₁₀ l₁₀
  io_ref e.refs at s₁₀ using l₁₀; intro lifetime s₁₁ l₁₁
  let config : BatchSetup := ⟨⟨e.round,sapling,action,stages,log,jubjub,localSapling,pallas⟩,limits,lifetime⟩
  have validation := batch_complete_owned (primitives config rfl) ((config.build_eq p session h check mode).symm ▸ source)
    prior initialS initialM time (fun c demand w hw => by
      obtain ⟨limits,groups,requests,read,funded⟩ := funding config c demand w hw
      exact collect config c demand w hw limits groups requests read funded) l₁₁
  have run := checked_run profile (s := s₁₁) (post := Claimed live h lock config q x) (by
    obtain ⟨_,t,result,hl,out,rfl,after,c,demand,observed,collected,joined,entries,_⟩ := validation
    exact ⟨_,t,result,hl,out,rfl,after,_,uses config out t c hl demand observed collected joined entries⟩)
  -- A failed claim uses the existing early return. Here the primitive
  -- `claim` is available for the exact loaded token, so execution reaches
  -- retirement and then the original batch observation tail.
  let checked (v : Except (Except Failure (Ready q)) (Except Failure (Ready q))) (t : World) : Prop :=
    live t ∧ ∃ out : Ready q, v = .ok (.ok out) ∧ out.after = x.after q.before ∧
      ∃ u, ∀ entry ∈ out.assurance.entries, (lock.state u).HasEntry entry
  apply At.bind (p := checked)
  · refine at_finally (p := checked) ?_ ?_
    swap
    · intro _ t ⟨available,done⟩
      exact (retire_at (config := config) e.refs (retire config) t available).weaken
        (fun _ _ after => ⟨after,done⟩)
    apply At.bind (p := Claimed live h lock config q x)
    · cases hc : check <;>
        simp only [hc,BatchSetup.backend,config,Setup.base,Setup.actionTree,Setup.observers,
          Setup.pallasEnabled,Setup.workerCollector,Option.map_none,Option.map_some] at run ⊢ <;>
        exact run
    · intro result w ⟨hw,out,issued,after,_,⟨use⟩⟩
      subst result
      have read := use.loaded
      unfold BatchSetup.Loaded at read
      obtain ⟨hooks,v,loaded,hv,hookEq⟩ := read
      subst hooks
      apply At.bind (p := fun hooks t =>
        hooks = some ⟨NU8BatchOwner.claim h use.token,NU8BatchOwner.retire h use.token⟩ ∧ live t)
      · exact ⟨_,v,loaded,rfl,hv⟩
      · intro lease t ⟨same,ht⟩
        subst lease
        apply (use.claim t ht).bind
        intro accepted z ⟨yes,hz⟩
        subst accepted
        exact At.pure ⟨hz,out,rfl,after,w,use.trace⟩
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
