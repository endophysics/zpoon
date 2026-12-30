module

import all Init.System.IO
import all Init.System.ST
import all Std.Sync.Mutex
import all Zcash.Runtime.NU8BatchOwner
public import Zcash.Runtime.NU8BatchOwner
public import Zcash.Runtime.NU8SpendBatch
public import Zcash.Experimental.NU8.Acceptance.ReadyIO

public section
namespace Zcash.Runtime.NU8BatchOwner

open Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch

abbrev World := ST.Internal.Void IO.RealWorld

/-- Observation of the real start lock, not a way to invoke it separately. -/
def StartedIn (h : Handle) (live : Token p) (s : World) (mode : Mode) (ix : Nat) (t : World) : Prop :=
  startGroup h live s = .ok (.ok (mode,ix)) t

/-- The selected mode at the actual start-group lock. A stale/disabled/busy
start may still refuse. Reading `mode` before a larger IO call does not by
itself establish this no-mode-change condition. -/
@[expose] def StrictStart (h : Handle) (live : Token p) (s : World) : Prop :=
  ∀ mode ix t, StartedIn h live s mode ix t → mode = .strict

private theorem strict_collect {h : Handle} {live : Token p} {g : Batch.Group p}
    {ix s result t} (returned : collect h live g .strict ix s = .ok (.ok result) t) :
    result = .inl (serialReceipts Member.individual g.members) := by
  unfold collect collectWithResult at returned
  split at returned <;> try cases returned
  split at returned <;> try cases returned
  split at returned <;> try cases returned
  split at returned <;> try cases returned
  split at returned <;> try cases returned
  obtain ⟨out,_,_,tail⟩ := returned_bind returned
  cases out with
  | error => cases tail
  | ok rs =>
    have exact := Except.ok.inj (EST.Out.ok.inj tail).1
    change Sum.inl rs.val = result at exact
    rw [← exact,rs.property,Group.chunks,partition_exact]

private theorem entered_try {body : IO α} {handle : IO.Error → IO α} {s out t}
    (ran : (try body catch e => handle e) s = .ok out t)
    (noSuccess : ∀ e w, handle e w ≠ .ok out t) : body s = .ok out t := by
  change EST.tryCatch body handle s = .ok out t at ran
  cases first : body s with
  | ok x w => simpa [EST.tryCatch, first] using ran
  | error e w => exact (noSuccess e w (by simpa [EST.tryCatch, first] using ran)).elim

/-- A completed successful strict call to the actual live owner returns one
concrete individual receipt per original member, in source order. The
sampler's aggregate bit does not become an individual decision. A negative
receipt is included; a quota, screening, or transport failure is not. -/
theorem run_strict_receipts {h : Handle} {live : Token p} {g : Batch.Group p} {s result t}
    (strict : StrictStart h live s) (ran : run h live g s = .ok (.ok result) t) :
    result = .inl (serialReceipts Member.individual g.members) := by
  unfold run runWith at ran
  obtain ⟨start,u,started,ran⟩ := returned_bind ran
  cases start with
  | error => cases ran
  | ok selected =>
    obtain ⟨mode,ix⟩ := selected
    have selectedMode := strict mode ix u started
    subst mode
    obtain ⟨signal,_,observed,tail⟩ := returned_bind ran
    have body := entered_try (handle := fun e => do
      retire h live
      let no ← throw e
      ExceptT.run (pure no)) observed (by
        intro e w handler
        obtain ⟨⟨⟩,_,_,thrown⟩ := returned_bind handler
        cases thrown)
    obtain ⟨checked,v,collected,body⟩ := returned_bind body
    cases checked with
    | error =>
      obtain ⟨⟨⟩,_,_,rejected⟩ := returned_bind body
      cases rejected
      cases tail
    | ok answer =>
      obtain ⟨settled,_,_,gave⟩ := returned_bind body
      cases settled with
      | false => cases gave; cases tail
      | true =>
        cases gave
        have same : answer = result := Except.ok.inj (EST.Out.ok.inj tail).1
        exact same.symm.trans (strict_collect collected)

private theorem finally_body {x : IO α} {cleanup : IO Unit} {s out t}
    (h : tryFinally x cleanup s = .ok out t) : ∃ w, x s = .ok out w := by
  change EST.bind (tryFinally' x (fun _ => cleanup)) (EST.pure ∘ Prod.fst) s = _ at h
  simp only [EST.bind,tryFinally',Function.comp_apply,EST.pure] at h
  cases hx : x s with
  | error e w => cases hc : cleanup w <;> simp only [hx,hc] at h <;> cases h
  | ok a w =>
    cases hc : cleanup w
    case error => simp only [hx,hc] at h; cases h
    case ok u v =>
      cases u
      simp only [hx,hc] at h
      cases h
      exact ⟨w,rfl⟩

private theorem live_value {h : Handle} {live : Token p} {missing : α} {step : State h.session h.config.cap → Live → Update h.session h.config.cap α}
    (ran : withLive h live missing step s = .ok a t) :
    a = missing ∨ ∃ (state : State h.session h.config.cap) (l : Live), a = (step state l).1 := by
  unfold withLive Std.Mutex.atomically at ran
  obtain ⟨_,body⟩ := finally_body ran
  obtain ⟨_,_,_,body⟩ := returned_bind body
  obtain ⟨state,_,_,body⟩ := returned_bind body
  cases active : state.live with
  | none => simp only [active] at body; exact .inl (EST.Out.ok.inj body).1.symm
  | some l =>
    simp only [active] at body
    obtain ⟨yes,_,_,body⟩ := returned_bind body
    cases yes
    · exact .inl (EST.Out.ok.inj body).1.symm
    · cases stepAt : step state l with
      | mk res next =>
        simp only [stepAt] at body
        cases next
        · exact .inr ⟨_,_,(EST.Out.ok.inj body).1.symm.trans (congrArg Prod.fst stepAt).symm⟩
        · obtain ⟨_,_,_,body⟩ := returned_bind body
          exact .inr ⟨_,_,(EST.Out.ok.inj body).1.symm.trans (congrArg Prod.fst stepAt).symm⟩

private theorem start_not_rejected {h : Handle} {live : Token p}
    (ran : startGroup h live s = .ok (.error (.rejected reason)) t) : False := by
  rcases live_value ran with no | ⟨state,l,no⟩
  · cases no
  · simp only [State.startGroup,Id.run] at no
    repeat' split at no <;> try cases no

private theorem complete_not_rejected (r : ReservedChunk) (left n : Nat)
    (exact : r.opportunity.drawCount = n) (history : ByteArray) (allocation : Except Unit ByteArray)
    (row : TicketReadback) (strict : r.mode = .strict) :
    (complete r left n exact history allocation row).2 ≠ .error (.rejected reason) := by
  intro impossible
  have notConditional : r.mode ≠ .conditional := by rw [strict]; decide
  simp only [complete,Id.run,pure] at impossible
  repeat' split at impossible <;> try cases impossible
  all_goals try contradiction
  unfold samplerError at impossible
  split at impossible <;> cases impossible

private theorem chunk_not_rejected {h : Handle} {live : Token p} {r : ReservedChunk}
    (strict : r.mode = .strict)
    (ran : runChunk h live r left history s = .ok (.error (.rejected reason)) t) : False := by
  unfold runChunk at ran
  obtain ⟨slot,_,reserved,ran⟩ := returned_bind ran
  cases slot with
  | error f =>
    have eq := (EST.Out.ok.inj ran).1
    cases eq
    rcases live_value reserved with no | ⟨state,l,no⟩
    · cases no
    · simp only [State.reserve,Id.run] at no
      repeat' split at no <;> try cases no
  | ok ticket =>
    obtain ⟨ready,_,_,ran⟩ := returned_bind ran
    cases ready
    · cases ran
    · obtain ⟨allocation,_,_,ran⟩ := returned_bind ran
      rcases live_value ran with no | ⟨state,l,no⟩
      · cases no
      · unfold State.deliver at no
        simp only [Id.run] at no
        split at no
        · rename_i pending seen
          split at no
          · symm at no
            exact complete_not_rejected _ _ _ _ _ _ pending.row strict no
          · cases no
        · cases no

private theorem walk_not_rejected {h : Handle} {live : Token p} {g : Batch.Group p}
    {admitted invocation funded before chunks cover prior fits history left s t reason}
    (ran : walk h live g admitted .strict invocation funded before chunks cover prior fits history left s =
      .ok (.error (.rejected reason)) t) : False := by
  induction chunks generalizing before prior history left s t with
  | nil => cases ran
  | cons chunk chunks ih =>
    rw [walk] at ran
    obtain ⟨checked,_,called,ran⟩ := returned_bind ran
    cases checked with
    | error f =>
      cases (EST.Out.ok.inj ran).1
      exact chunk_not_rejected rfl called
    | ok done =>
      obtain ⟨tail,_,walked,ran⟩ := returned_bind ran
      cases tail with
      | ok x => cases ran
      | error f =>
        cases (EST.Out.ok.inj ran).1
        exact ih walked

private theorem strict_key_rejection {h : Handle} {live : Token p} {g : Batch.Group p}
    (ran : collect h live g .strict invocation s = .ok (.error (.rejected reason)) t) :
    g.members.all NU8SpendBatch.keyAdmitted = false := by
  unfold collect collectWithResult at ran
  split at ran <;> try cases ran
  split at ran <;> try cases ran
  split at ran
  · split at ran <;> try cases ran
    split at ran <;> try cases ran
    obtain ⟨checked,_,walked,ran⟩ := returned_bind ran
    cases checked with
    | ok x => cases ran
    | error f =>
      cases (EST.Out.ok.inj ran).1
      exact (walk_not_rejected walked).elim
  · rename_i no
    exact Bool.eq_false_iff.mpr no

/-- Only the source key-admission check can produce a semantic error from a
reached strict owner call. Negative signature decisions instead occur in the
ordered receipts of a successful call; none of the mutex or sampler refusal
paths can turn into a rejection. -/
theorem run_strict_key_rejection {h : Handle} {live : Token p} {g : Batch.Group p}
    (strict : StrictStart h live s) (ran : run h live g s = .ok (.error (.rejected reason)) t) :
    g.members.all NU8SpendBatch.keyAdmitted = false := by
  unfold run runWith at ran
  obtain ⟨start,u,started,ran⟩ := returned_bind ran
  cases start with
  | error =>
    cases (EST.Out.ok.inj ran).1
    exact (start_not_rejected started).elim
  | ok selected =>
    obtain ⟨mode,ix⟩ := selected
    have selectedMode := strict mode ix u started
    subst mode
    obtain ⟨signal,_,observed,tail⟩ := returned_bind ran
    have body := entered_try (handle := fun e => do
      retire h live
      let no ← throw e
      ExceptT.run (pure no)) observed (by
        intro e w handler
        obtain ⟨⟨⟩,_,_,thrown⟩ := returned_bind handler
        cases thrown)
    obtain ⟨checked,_,collected,body⟩ := returned_bind body
    cases checked with
    | error =>
      obtain ⟨⟨⟩,_,_,rejected⟩ := returned_bind body
      cases rejected
      cases tail
      exact strict_key_rejection collected
    | ok answer =>
      obtain ⟨settled,_,_,gave⟩ := returned_bind body
      cases settled <;> cases gave <;> cases tail

end Zcash.Runtime.NU8BatchOwner
