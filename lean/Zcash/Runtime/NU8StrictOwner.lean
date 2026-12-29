module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8BatchOwner
public import Zcash.Runtime.NU8BatchOwner
public import Zcash.Experimental.NU8.Acceptance.ReadyIO

public section
namespace Zcash.Runtime.NU8BatchOwner

open Zcash.Experimental.NU8 Acceptance Parallel.SpendBatch

abbrev World := ST.Internal.Void IO.RealWorld

/-- The selected mode at the actual start-group lock. A stale/disabled/busy
start may still refuse. Reading `mode` before a larger IO call does not by
itself establish this no-mode-change condition. -/
def StrictStart (h : Handle) (live : Token p) (s : World) : Prop :=
  ∀ mode ix t, startGroup h live s = .ok (.ok (mode,ix)) t → mode = .strict

private theorem strict_collect {h : Handle} {live : Token p} {g : Batch.Group p}
    {ix s result t} (returned : collect h live g .strict ix s = .ok (.ok result) t) :
    result = .inl (serialReceipts Member.individual g.members) := by
  unfold collect at returned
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
  unfold run at ran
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

end Zcash.Runtime.NU8BatchOwner
