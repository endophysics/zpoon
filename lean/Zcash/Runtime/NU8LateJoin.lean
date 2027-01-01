module

public import Zcash.Runtime.NU8LateChecks
public import Zcash.Runtime.NU8BundleSupply
public import Zcash.Runtime.NU8LateActionFields
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8BundleSupply
import all Zcash.Runtime.NU8LocalSapling
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8AcceptanceSession
open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity NU8AttemptCapacity
open NU8MixedShieldedWire
open NU8Acceptance (Providers ActionCheck)

abbrev LocalJoinOutput := Except Failure (List MixedShielded.Evidence × List Json)
private abbrev Acc := Option LocalJoinOutput × Option (List NU8ParallelWire.DiskPacket) ×
  Nat × Array MixedShielded.Evidence × Diagnostics

/-- The selected local slots are consumed in original order. Prior slots
    supply successful local evidence, not a successful mixed-bundle result.
    A failure only requires the actual earlier prefix, never the suffix. -/
inductive LocalStops (live : World → Prop) (sapling : Option NU8LocalSapling.Gate)
    (action : Option ((MixedShielded.Job → Bool) × NU8LocalSapling.Gate)) :
    List NU8LocalSapling.Slot → Failure → Prop where
  | here (localOnly : head.packet = none)
      (selected : (if head.job.pool = .sapling then sapling else action.map Prod.snd) = some gate)
      (failed : Service live (gate head.position head.job) (.error why)) :
      LocalStops live sapling action (head :: tail) why
  | later {accepted : MixedShielded.Evidence} (localOnly : head.packet = none)
      (selected : (if head.job.pool = .sapling then sapling else action.map Prod.snd) = some gate)
      (valid : Service live (gate head.position head.job) (.ok accepted))
      (rest : LocalStops live sapling action tail why) : LocalStops live sapling action (head :: tail) why

private theorem LocalStops.loop {live sapling action slots why}
    (source : LocalStops live sapling action slots why) {step : NU8LocalSapling.Slot → Acc → IO (ForInStep Acc)}
    (failed : ∀ slot gate used pending old keep,
      slot.packet = none → (if slot.job.pool = .sapling then sapling else action.map Prod.snd) = some gate →
      Service live (gate slot.position slot.job) (.error why) →
      Service live (step slot (none,pending,used,old,keep)) (.done (some (.error why),pending,used,old,keep)))
    (success : ∀ slot gate evidence used pending old keep,
      slot.packet = none → (if slot.job.pool = .sapling then sapling else action.map Prod.snd) = some gate →
      Service live (gate slot.position slot.job) (.ok evidence) →
      Service live (step slot (none,pending,used,old,keep)) (.yield (none,pending,used,old.push evidence,keep)))
    (packets : Option (List NU8ParallelWire.DiskPacket)) (used : Nat)
    (old : Array MixedShielded.Evidence) (keep : Diagnostics) :
    ∀ s, live s → At (forIn slots (none,packets,used,old,keep) step) s
      (fun a t => a.1 = some (.error why) ∧ live t) := by
  induction source generalizing used old keep packets with
  | here localOnly selected refused =>
    intro s hs
    rw [List.forIn_cons]
    apply (failed _ _ _ _ _ _ localOnly selected refused s hs).bind
    intro advanced t ⟨eq,alive⟩
    subst advanced
    exact At.pure ⟨rfl,alive⟩
  | later localOnly selected valid _ ih =>
    intro s hs
    rw [List.forIn_cons]
    apply (success _ _ _ _ _ _ _ localOnly selected valid s hs).bind
    intro advanced t ⟨eq,alive⟩
    subst advanced
    apply ih <;> assumption

private theorem LocalStops.join {live sapling action slots why observe compare limits native trace packets}
    (source : LocalStops live sapling action slots why) :
    Service live (NU8LocalSapling.joinSelected observe sapling action compare limits native trace slots packets)
      (.error why) := by
  intro s alive
  unfold NU8LocalSapling.joinSelected
  refine (source.loop ?_ ?_ packets 0 #[] {} s alive).bind ?_
  · intro slot gate used pending old keep absent selected stopped
    simp only [absent]
    rw [show (if slot.job.pool == .sapling then sapling else action.map Prod.snd) = some gate by
      simpa [beq_iff_eq] using selected]
    intro s hs
    apply (stopped s hs).bind
    intro out t ⟨eq,liveAt⟩
    subst out
    exact At.pure ⟨rfl,liveAt⟩
  · intro slot gate evidence used pending old keep absent selected accepted
    simp only [absent]
    rw [show (if slot.job.pool == .sapling then sapling else action.map Prod.snd) = some gate by
      simpa [beq_iff_eq] using selected]
    intro s hs
    apply (accepted s hs).bind
    intro out t ⟨eq,liveAt⟩
    subst out
    exact At.pure ⟨rfl,liveAt⟩
  · intro a t ⟨stop,ht⟩
    simp only [stop]
    exact At.pure ⟨rfl,ht⟩

/-- Serial execution never constructs a native packet to reach a fully
    local failure. The cumulative request guard is required separately. -/
theorem LocalStops.serial {live session limits native obs sapling action compare trace plan slots why}
    (schedule : NU8LocalSapling.schedule session plan limits sapling.isSome
      ((action.map Prod.fst).getD (fun _ => false)) = .ok slots)
    (admission : NU8ParallelWire.admitFrom limits.requestBytes NU8LocalSapling.Slot.packet slots = true)
    (source : LocalStops live sapling action slots why) :
    Service live (NU8LocalSapling.runSelected session none obs sapling action compare limits native plan trace)
      (.error why) := by
  simpa only [NU8LocalSapling.runSelected,schedule,NU8ParallelWire.withAdmittedRequests,admission,↓reduceIte] using
    source.join (observe := obs) (compare := compare) (limits := limits) (native := native)
      (trace := trace) (packets := none)

/-- Pooled joins use the same local stop; the actually acquired spool and
    completed bounded dispatch are separate environmental facts. -/
theorem LocalStops.pooled {live session limits native obs sapling action compare trace plan slots why pool}
    (schedule : NU8LocalSapling.schedule session plan limits sapling.isSome
      ((action.map Prod.fst).getD (fun _ => false)) = .ok slots)
    (admission : NU8ParallelWire.admitFrom limits.requestBytes NU8LocalSapling.Slot.packet slots = true)
    (source : LocalStops live sapling action slots why)
    (opened : ∀ k : System.FilePath → IO LocalJoinOutput,
      (∀ dir, Service live (k dir) (.error why)) →
      Service live (NU8ParallelWire.withShieldedSpool k) (.error why))
    (mark : ∀ stage, Service live (pool.mark stage) ())
    (dispatch : ∀ dir s, live s → At (NU8ParallelWire.dispatch dir pool limits native
      (slots.filterMap fun slot => slot.emit.map fun emit => (slot.job,emit))) s
      (fun r t => live t ∧ ∃ replies, r = .ok replies)) :
    Service live (NU8LocalSapling.runSelected session (some pool) obs sapling action compare limits native plan trace)
      (.error why) := by
  simp only [NU8LocalSapling.runSelected,schedule,NU8ParallelWire.withAdmittedRequests,admission,↓reduceIte]
  apply opened
  intro dir
  apply (mark "transparent-checked").bind
  apply (mark "shielded-encoded").bind
  intro s hs
  apply (dispatch dir s hs).bind
  intro out t ⟨alive,replies,reply⟩
  subst out
  apply ((mark "shielded-joined") t alive).bind
  intro marked z ⟨markAt,hz⟩
  subst marked
  exact source.join z hz

/-- Everything before the selected failing slot was consumed in order.
    Operating supplies here carry only successful preceding local rows. -/
inductive LocalJoinPrefix (live : World → Prop) (sapling : Option NU8LocalSapling.Gate)
    (action : Option ((MixedShielded.Job → Bool) × NU8LocalSapling.Gate)) (target : NU8LocalSapling.Slot) :
    List NU8LocalSapling.Slot → List NU8LocalSapling.Slot → Prop where
  | target : LocalJoinPrefix live sapling action target (target :: rest) rest
  | later {head : NU8LocalSapling.Slot} {accepted : MixedShielded.Evidence} (localOnly : head.packet = none)
      (selected : (if head.job.pool = .sapling then sapling else action.map Prod.snd) = some gate)
      (valid : Service live (gate head.position head.job) (.ok accepted))
      (rest : LocalJoinPrefix live sapling action target tail remainder) :
      LocalJoinPrefix live sapling action target (head :: tail) remainder

theorem LocalJoinPrefix.stop {live sapling action target slots rest why}
    (earlier : LocalJoinPrefix live sapling action target slots rest) :
    LocalStops live sapling action (target :: rest) why → LocalStops live sapling action slots why := by
  induction earlier with
  | target => exact id
  | later localOnly selected accepted _ ih =>
    intro failed
    exact .later localOnly selected accepted (ih failed)

abbrev selectedSaplingGate (a : Setup) (p : Providers) (session : Nat) (plan : MixedShielded.Plan) :
    Option NU8LocalSapling.Gate :=
  p.localSapling.map fun keys => NU8LocalSapling.check keys session plan a.localSapling

@[no_expose] def selectedActionGate (a : Setup) (verify : ActionCheck) (session : Nat) (plan : MixedShielded.Plan) :
    Option ((MixedShielded.Job → Bool) × NU8LocalSapling.Gate) :=
  some (LocalActionCheck.covers, NU8LocalAction.check verify session plan (NU8Acceptance.actionObserver a.log))

structure LocalJoinLane (live : World → Prop) (pool : NU8ParallelPool.Pool) (limits : NU8MixedShieldedWire.Limits)
    (binary : String) (slots : List NU8LocalSapling.Slot) (why : Failure) : Prop where
  spool : ∀ k : System.FilePath → IO LocalJoinOutput,
    (∀ dir, Service live (k dir) (.error why)) →
    Service live (NU8ParallelWire.withShieldedSpool k) (.error why)
  mark : ∀ stage, Service live (pool.mark stage) ()
  dispatch : ∀ dir s, live s → At (NU8ParallelWire.dispatch dir pool limits binary
    (slots.filterMap fun slot => slot.emit.map fun emit => (slot.job,emit))) s
    (fun r t => live t ∧ ∃ replies, r = .ok replies)

/-- The selected concrete gate consumes a refusal on its original job, not
    an assumed negative gate return. `auth` is fixed at source and bound
    to the same Sapling key and verifier by `OrdinaryBundleRefusal`. -/
inductive OrdinaryLocalSource (auth : LateAuthority) (j : MixedShielded.Job) : Failure → Prop where
  | sapling (pool : j.pool = .sapling) (selected : LocalSaplingCheck.select j = .ok (some site))
      (bad : LocalSaplingCheck.Refuses auth.keys site.wire f) : OrdinaryLocalSource auth j (NU8LocalSapling.failure j f)
  | action (pool : j.pool ≠ .sapling) (selected : LocalActionCheck.select j = .ok (some site))
      (prepared : LocalActionCheck.prepare site = .ok p) (bad : LocalActionCheck.Refuses auth.accepts true p f) :
      OrdinaryLocalSource auth j (NU8LocalAction.failure j f)
  | fields (pool : j.pool ≠ .sapling) (selected : LocalActionCheck.select j = .ok (some site))
      (bad : LocalActionCheck.InvalidFields site) :
      OrdinaryLocalSource auth j (NU8LocalAction.failure j .fields)

structure OrdinaryBundleRefusal (live : World → Prop) (a : Setup) (p : Providers) (verify : ActionCheck)
    (session : Nat) (plan : MixedShielded.Plan) (pool : Option NU8ParallelPool.Pool)
    (limits : NU8MixedShieldedWire.Limits) (why : Failure) : Prop where
  selected : ∃ auth : LateAuthority, ∃ slots target rest,
    p.localSapling = some auth.keys ∧ auth.check = verify ∧ p.scripts.pq.identity = auth.build ∧
    NU8LocalSapling.schedule session plan limits (selectedSaplingGate a p session plan).isSome
      LocalActionCheck.covers = .ok slots ∧
    NU8ParallelWire.admitFrom limits.requestBytes NU8LocalSapling.Slot.packet slots = true ∧
    LocalJoinPrefix live (selectedSaplingGate a p session plan) (selectedActionGate a verify session plan) target
      slots rest ∧ target.packet = none ∧ (MixedShielded.jobs plan)[target.position]? = some target.job ∧
    OrdinaryLocalSource auth target.job why ∧
    (∀ workers, pool = some workers → LocalJoinLane live workers limits p.shielded slots why)
  saplingLog : ∀ f, Live live (a.localSapling.modify f)

theorem ordinaryBundlesRefuse {live a p verify session plan pool limits trace slots why}
    (scheduled : NU8LocalSapling.schedule session plan limits (selectedSaplingGate a p session plan).isSome
      LocalActionCheck.covers = .ok slots)
    (admission : NU8ParallelWire.admitFrom limits.requestBytes NU8LocalSapling.Slot.packet slots = true)
    (source : LocalStops live (selectedSaplingGate a p session plan) (selectedActionGate a verify session plan) slots why)
    (operating : ∀ workers, pool = some workers → LocalJoinLane live workers limits p.shielded slots why) :
    Service live (a.bundles p (some verify) session pool limits plan trace) (.error why) := by
  have schedule : NU8LocalSapling.schedule session plan limits (selectedSaplingGate a p session plan).isSome
      (((selectedActionGate a verify session plan).map Prod.fst).getD (fun _ => false)) = .ok slots := scheduled
  cases pool with
  | none => exact source.serial schedule admission
  | some workers =>
    have io := operating workers rfl
    exact source.pooled schedule admission io.spool io.mark io.dispatch

/-- Compose the original failed slot with the supplied successful prefix
    and actual selected serial or pooled join. -/
theorem OrdinaryBundleRefusal.deliver {live a p verify session plan pool limits why trace}
    (host : OrdinaryBundleRefusal live a p verify session plan pool limits why)
    (refs : References live) (writes : SetupWrites refs a) (start : World) (alive : live start) :
    At (a.bundles p (some verify) session pool limits plan trace) start
      (fun result next => result = .error why ∧ live next) := by
  obtain ⟨auth,slots,target,rest,keys,checker,_,scheduled,admitted,preceding,localSlot,_,source,operating⟩ :=
    host.selected
  refine ordinaryBundlesRefuse scheduled admitted (preceding.stop ?_) operating start alive
  cases source with
  | sapling pool selected bad =>
    refine .here localSlot ?_ (saplingGateRefuses (session := session) (plan := plan)
      (i := target.position) selected bad host.saplingLog)
    simp [pool,selectedSaplingGate,keys]
  | action pool selected prepared bad =>
    have observed : ∀ row, Live live (NU8Acceptance.actionObserver a.log row) :=
      fun row => refs.modify _ _ writes.fields
    have decision : LocalActionCheck.Decision verify auth.accepts := checker ▸ auth.decision
    refine .here localSlot ?_ (actionGateRefuses (session := session) (plan := plan) (i := target.position)
      selected prepared decision bad observed)
    simp [pool,selectedActionGate]
  | fields pool selected bad =>
    have observed : ∀ row s, live s → At (NU8Acceptance.actionObserver a.log row) s (fun _ z => live z) :=
      fun row s alive => refs.modify _ _ writes.fields s alive
    refine .here localSlot ?_ (NU8LocalAction.actionFieldsGateRefuses (verify := verify)
      (session := session) (plan := plan)
      (i := target.position) selected bad observed)
    simp [pool,selectedActionGate]

end Zcash.Runtime.NU8AcceptanceSession
