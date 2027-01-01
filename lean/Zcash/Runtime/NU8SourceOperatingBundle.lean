module

public import Zcash.Runtime.NU8SourceSupply
import all Zcash.Runtime.NU8BundleSupply
import all Zcash.Runtime.NU8LocalSapling
import all Zcash.Runtime.NU8SelectedEvidence
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8SelectedMixedCapacity

@[expose] public section

namespace Zcash.Runtime.NU8SourceOperating
open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity NU8AttemptCapacity NU8BundleSupply
open NU8BundleSupply.ParallelSupply

private def localSlots (i : Nat) (js : List MixedShielded.Job) : List NU8LocalSapling.Slot :=
  (js.zipIdx i).map fun (j,n) => ⟨j,n,none⟩

private theorem schedule_local {p check session plan limits} (profile : NU8SourceSupply.LocalProfile p check) :
    NU8LocalSapling.schedule session plan limits p.localSapling.isSome LocalActionCheck.covers =
      .ok (localSlots 0 (MixedShielded.jobs plan)) := by
  have loop (js : List MixedShielded.Job) (i : Nat) :
      (js.zipIdx i).mapM (NU8LocalSapling.makeSlot session plan limits p.localSapling.isSome
        LocalActionCheck.covers) = .ok (localSlots i js) := by
    induction js generalizing i with
    | nil => rfl
    | cons j js ih =>
      have hit : (LocalActionCheck.covers j || (p.localSapling.isSome && j.pool == .sapling)) = true :=
        by simpa [Transport.localSlot, Transport.localCovers] using profile.localSlot j
      simp [localSlots, List.zipIdx_cons, NU8LocalSapling.makeSlot, hit, ih, bind, Except.bind, pure, Except.pure]
  exact loop _ _

private theorem localSources {p check m session plan i js originals selected live serial limits native observe}
    (profile : NU8SourceSupply.LocalProfile p check)
    (gates : LocalGates live session plan)
    {trace report} (sapling : gates.sapling = some (profile.keys,trace))
    (action : gates.action = some (check,report))
    (inventory : NU8SelectedEvidence.Inventory m p.localSapling (some check) session plan.prepared i js originals selected) :
    SelectedSources live serial limits native observe gates false (localSlots i js)
      (List.replicate js.length none) selected := by
  induction inventory with
  | nil => exact .nil
  | cons _ pick _ ih =>
    simp only [localSlots,List.zipIdx_cons,List.map_cons,List.length_cons,List.replicate_succ] at ih ⊢
    cases pick with
    | native miss uncovered =>
      have notSapling := miss _ profile.keys_eq
      have notCovered := uncovered _ rfl
      simp [LocalActionCheck.covers,notSapling] at notCovered
    | sapling pool keys _ _ ran =>
      have same := Option.some.inj (keys.symm.trans profile.keys_eq)
      cases same
      exact .sapling sapling pool ran ih
    | action pool chosen ran =>
      cases Option.some.inj chosen
      exact .action action (by simpa [LocalActionCheck.covers] using pool) ran ih

private theorem localGeometry (js : List MixedShielded.Job) (i : Nat) :
    (localSlots i js).map (·.emit) = List.replicate js.length none ∧
    (localSlots i js).filterMap (fun x => x.emit.map fun emit => (x.job,emit)) = [] ∧
    (List.replicate js.length (none : Option String)).filterMap id = [] ∧
    (∀ keep : NU8MixedShieldedWire.Diagnostics,
      NU8BundleSupply.selectedKeep keep (localSlots i js) (List.replicate js.length none) = keep) := by
  induction js generalizing i with
  | nil => simp [localSlots,NU8BundleSupply.selectedKeep]
  | cons j js ih =>
    obtain ⟨slots,requests,_,keep⟩ := ih (i+1)
    have head : localSlots i (j :: js) = ⟨j,i,none⟩ :: localSlots (i+1) js := rfl
    simp [head,slots,requests,keep,List.replicate_succ,NU8BundleSupply.selectedKeep,NU8LocalSapling.Slot.packet]

@[no_expose] def localObserver (a : Setup) : NU8LocalAction.Observer := NU8Acceptance.actionObserver a.log

/-- The selected observer writes have no result channel. The serial case
uses reached reference ownership; the parallel case keeps the private
spool directory invariant through these same writes. -/
structure BundleSinks (live : World → Prop) (a : Setup) (trace : IO.Ref (List Json)) where
  localSapling : ∀ f, Live live (a.localSapling.modify f : IO Unit)
  localAction : ∀ report, NU8AttemptCapacity.Live live (localObserver a report)
  jubjub : ∀ f, Live live (a.jubjub.modify f : IO Unit)
  traceWrite : ∀ rows, Live live (trace.set rows)

private def BundleSinks.gates {live a trace} (sinks : BundleSinks live a trace)
    (keys : Zcash.Validation.Historical.SaplingGroth16.Keys) (check : LocalActionCheck.Checker)
    (session : Nat) (plan : MixedShielded.Plan) : LocalGates live session plan where
  sapling := some (keys,a.localSapling)
  action := some (check,localObserver a)
  saplingWrite := fun _ _ h => by cases h; exact sinks.localSapling
  actionWrite := fun _ _ h => by cases h; exact sinks.localAction

private theorem BundleSinks.observations {live a trace p check} (sinks : BundleSinks live a trace) :
    Observations live (a.observers p (some check)) where
  sapling := fun rows s hs => by
    unfold Setup.observers
    cases empty : rows.isEmpty
    · simpa [empty] using sinks.jubjub _ s hs
    · simpa [empty] using (At.pure (a := ()) (s := s) (post := fun _ t => live t) hs)
  action := fun f h => by simp [Setup.observers,Setup.pallasEnabled] at h

private theorem waveOwnsCast {live pool limits native raw} (empty : raw = [])
    (wave : WaveFiles live pool limits native [] []) :
    ((empty.symm ▸ wave : WaveFiles live pool limits native [] raw)).owns = wave.owns := by
  cases empty
  rfl

private theorem emptyReads {live pool limits native raw} (empty : raw = [])
    (wave : WaveFiles live pool limits native [] raw) (dir : System.FilePath) :
    DiskReads (wave.owns dir) raw (raw.zipIdx.map fun (text,i) => written dir i text) := by
  cases empty
  exact .nil

/-- The local schedule is all typed rows. No native input byte, native reply,
or file reread is used, even if a pool is configured. -/
@[no_expose] noncomputable def bundleInputs {m q x plan original r p check session live a c entry coins scripts}
    (profile : NU8SourceSupply.LocalProfile p check)
    (selected : NU8SelectedEvidence.Selected m p.localSapling (some check) session q x plan
      p.scripts.pq.identity original r)
    (serialEffects : ∀ limits trace s,
      BundleAt a p (some check) session c plan entry none coins scripts limits trace s →
        BundleSinks live a trace)
    (poolEffects : ∀ pool limits trace s,
      BundleAt a p (some check) session c plan entry (some pool) coins scripts limits trace s →
      ∃ disk : WaveFiles live pool limits p.shielded [] [], ∀ dir, BundleSinks (disk.owns dir) a trace) :
    Inputs live a p (some check) session c plan r entry coins scripts [] := by
  let js := MixedShielded.jobs plan
  let slots := localSlots 0 js
  let raw : List (Option String) := List.replicate js.length none
  obtain ⟨emits,sends,blank,keep⟩ := localGeometry js 0
  have funding (limits : NU8MixedShieldedWire.Limits) :
      Transport.MixedAdmission limits
        (Transport.selectedMixedExtent (.selectedLocal true true) session plan r.shielded) (slots.map (·.emit)) := by
    rw [show slots.map (·.emit) = List.replicate js.length none from emits]
    exact (Transport.local_no_send (limits := limits) (session := session) (rows := r.shielded)
      (sapling := true) (action := true) (plan := plan) (fun j _ => by simpa [profile.keys_eq] using profile.localSlot j)).2.1
  have encoded (limits : NU8MixedShieldedWire.Limits) :
      NU8LocalSapling.schedule session plan limits true LocalActionCheck.covers = .ok slots := by
    simpa [profile.keys_eq] using (schedule_local (session := session) (plan := plan) (limits := limits) profile)
  have rows : [] = NU8BundleSupply.selectedRows slots raw := by
    unfold NU8BundleSupply.selectedRows
    rw [keep]
    rfl
  have cmp : comparesAt p (some check) = false := by simp [comparesAt, profile.jubjub]
  have sapling : selectsSapling a p = some (profile.keys,a.localSapling) := by simp [selectsSapling,profile.keys_eq]
  constructor
  · intro limits trace s here _
    rw [sapling,cmp]
    let io := serialEffects limits trace s here
    let gates := io.gates profile.keys check session plan
    exact .selected gates rfl (fun h => nomatch h) io.observations io.traceWrite (encoded limits) (funding limits)
      (localSources profile gates rfl rfl selected.inventory) rows
  · intro pool limits trace s here _
    rw [sapling,cmp]
    let pair := Classical.choose (show ∃ disk : WaveFiles live pool limits p.shielded [] [],
      ∀ dir, BundleSinks (disk.owns dir) a trace from poolEffects pool limits trace s here)
    let sinks := Classical.choose_spec (poolEffects pool limits trace s here)
    have noRequests : slots.filterMap (fun x => x.emit.map fun emit => (x.job,emit)) = [] := sends
    have noReplies : raw.filterMap id = [] := blank
    let wave : WaveFiles live pool limits p.shielded [] (raw.filterMap id) := noReplies.symm ▸ pair
    have exactSinks (dir) : BundleSinks (wave.owns dir) a trace := by
      change BundleSinks (((noReplies.symm ▸ pair : WaveFiles live pool limits p.shielded [] (raw.filterMap id))).owns dir) a trace
      rw [waveOwnsCast noReplies pair]
      exact sinks dir
    exact .selected wave (fun dir => (exactSinks dir).gates profile.keys check session plan)
      (fun _ => ⟨rfl,rfl⟩) rfl (fun h => nomatch h) (fun dir => (exactSinks dir).observations)
      (fun dir => (exactSinks dir).traceWrite) (by
        simpa [selectsAction, show Transport.localCovers true = LocalActionCheck.covers from funext fun _ => rfl]
          using encoded limits)
      noRequests.symm (funding limits)
      (fun dir => localSources profile ((exactSinks dir).gates profile.keys check session plan) rfl rfl selected.inventory)
      (emptyReads noReplies wave) rows

end Zcash.Runtime.NU8SourceOperating
