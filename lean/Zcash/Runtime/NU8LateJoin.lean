module

public import Zcash.Runtime.NU8LateChecks
public import Zcash.Runtime.NU8BundleSupply
import all Zcash.Runtime.NU8BundleSupply
import all Zcash.Runtime.NU8LocalSapling
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8AcceptanceSession
open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity NU8AttemptCapacity
open NU8MixedShieldedWire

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
  simpa only [NU8LocalSapling.runSelected,schedule,admission,↓reduceIte] using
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
      Service live (NU8ParallelWire.withSpool (.error (NU8LocalSapling.wireFailure "limit")) k) (.error why))
    (mark : ∀ stage, Service live (pool.mark stage) ())
    (dispatch : ∀ dir s, live s → At (NU8ParallelWire.dispatch dir pool limits native
      (slots.filterMap fun slot => slot.emit.map fun emit => (slot.job,emit))) s
      (fun r t => live t ∧ ∃ replies, r = .ok replies)) :
    Service live (NU8LocalSapling.runSelected session (some pool) obs sapling action compare limits native plan trace)
      (.error why) := by
  simp only [NU8LocalSapling.runSelected,schedule,admission,↓reduceIte]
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

end Zcash.Runtime.NU8AcceptanceSession
