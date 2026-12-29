module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8PedersenHistorical
import all Zcash.Runtime.NU8RedJubjubAttempt
public import Zcash.Experimental.NU8.Selection.BatchPublication
public import Zcash.Runtime.NU8Acceptance

public section
namespace Zcash.Runtime.NU8BatchPublication
open Lean Zcash.Experimental.NU8 Acceptance

private theorem checked_attempt {p session traces q out} {exchange : NU8Acceptance.ExchangeMap}
    {h : NU8BatchOwner.Handle}
    (ok : Returned (NU8Acceptance.attemptUsing p session traces exchange (some h) q) (.ok out)) :
    ∃ b : BatchBackend IO, b.session = session ∧ Returned (validateBatchM b q) (.ok out) := by
  obtain ⟨s,t,ran⟩ := ok
  unfold NU8Acceptance.attemptUsing at ran
  dsimp only at ran
  obtain ⟨job,_,_,go⟩ := returned_bind ran
  cases job with
  | error e => obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go; cases done
  | ok job =>
    obtain ⟨paired,_,_,go⟩ := returned_bind go
    cases paired with
    | error e => obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go; cases done
    | ok paired =>
      by_cases pairedOk : (job == paired) = true
      · simp only [pairedOk,↓reduceIte] at go
        obtain ⟨_,_,_,go⟩ := returned_bind go -- Sapling operations
        obtain ⟨_,_,_,go⟩ := returned_bind go -- Action operations
        obtain ⟨_,_,_,go⟩ := returned_bind go -- validation stages
        obtain ⟨_,_,_,go⟩ := returned_bind go -- attempt log
        obtain ⟨_,_,_,go⟩ := returned_bind go -- Sapling signatures
        obtain ⟨_,_,_,go⟩ := returned_bind go -- Action signatures
        obtain ⟨_,_,_,go⟩ := returned_bind go -- execution limits
        obtain ⟨_,u,_,go⟩ := returned_bind go -- live generation hooks
        obtain ⟨terminal,w,claim,tail⟩ := returned_bind go
        have installed : EarlyReturn.runK terminal id id = .ok out := by
          cases terminal with
          | error returned => exact (EST.Out.ok.inj tail).1
          | ok checked =>
            simp only [EarlyReturn.runK] at tail
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- batch budget
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- Action signatures
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- Sapling signatures
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- write the observations
            obtain ⟨result,_,raw,tail⟩ := returned_bind tail
            have same : checked = result := (EST.Out.ok.inj raw).1
            subst result
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- attempt log
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- Sapling operations
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- Action operations
            obtain ⟨_,_,_,tail⟩ := returned_bind tail -- stages
            cases checked with
            | error f =>
              obtain ⟨_,_,_,tail⟩ := returned_bind tail -- close after refusal
              obtain ⟨_,_,_,tail⟩ := returned_bind tail -- failure details
              obtain ⟨_,_,_,last⟩ := returned_bind tail -- report failure
              cases last
            | ok ready =>
              obtain ⟨_,_,_,tail⟩ := returned_bind tail -- success details
              obtain ⟨_,_,_,last⟩ := returned_bind tail -- report success
              exact (EST.Out.ok.inj last).1
        obtain ⟨s,t,claim⟩ := NU8PedersenHistorical.finallyReturn ⟨u,w,claim⟩
        obtain ⟨candidate,validatedWorld,ran,claim⟩ := returned_bind claim
        cases candidate with
        | error f =>
          rw [← (EST.Out.ok.inj claim).1] at installed
          cases installed
        | ok ready =>
          obtain ⟨lifetime,u,_,claim⟩ := returned_bind claim
          cases lifetime with
          | none =>
            rw [← (EST.Out.ok.inj claim).1] at installed
            cases installed
          | some owner =>
            obtain ⟨claimed,_,_,claim⟩ := returned_bind claim
            cases claimed with
            | false =>
              rw [← (EST.Out.ok.inj claim).1] at installed
              cases installed
            | true =>
              rw [← (EST.Out.ok.inj claim).1] at installed
              have identical : ready = out := Except.ok.inj installed
              subst ready
              have ran := NU8RedJubjub.catch_success ran
              split at ran
              · unfold ProtocolPedersen.withProfile at ran
                split at ran
                · exact ⟨_,rfl,s,validatedWorld,ran⟩
                · split at ran <;> cases ran
              · exact ⟨_,rfl,s,validatedWorld,ran⟩
      · simp only [pairedOk] at go
        obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go
        cases done

def selectedAttempt (p : NU8Acceptance.Providers) (session : Nat) (traces : IO.Ref (Array Json)) :
    Retained.Checker IO := NU8Acceptance.attemptSelected p session traces id

def ordinaryAttempt (p : NU8Acceptance.Providers) (session : Nat) (traces : IO.Ref (Array Json)) :
    Retained.Checker IO := NU8Acceptance.attempt p session traces id

/-- This is the entered opt-in arm of `selectedAttempt`, not a second
implementation or a worker available without a live owner. -/
def batchAttempt (p : NU8Acceptance.Providers) (session : Nat) (traces : IO.Ref (Array Json))
    (h : NU8BatchOwner.Handle) : Retained.Checker IO := NU8Acceptance.attemptUsing p session traces id (some h)

theorem batch_returned {p session traces h q out}
    (ok : Returned (batchAttempt p session traces h q) (.ok out)) :
    ∃ b : BatchBackend IO, b.session = session ∧ Returned (validateBatchM b q) (.ok out) :=
  checked_attempt ok

/-- Interpret the worker's reached primitive boundary at the exact backend
recovered from its actual attempt. The owner claim and final validation
are not caller-supplied success conditions. -/
theorem batch_worker_sound {m p session traces h q out}
    (prior : Fidelity m q.before)
    (ok : Returned (batchAttempt p session traces h q) (.ok out))
    (honest : ∀ b : BatchBackend IO, b.session = session → Returned (validateBatchM b q) (.ok out) →
      Batch.FaithfulIO m q b)
    (outside : ¬ Parallel.SpendBatch.TranscriptBad out.batch) : Source m q out.after := by
  obtain ⟨b,sessionEq,result⟩ := batch_returned ok
  exact Batch.validateIO_sound (honest b sessionEq result) prior result outside

/-- The selected worker's actual opt-in/ordinary split. In the opt-in arm a
successful return necessarily passed its one-shot live owner claim *after*
the real indexed validator returned the exact same `Ready`. No report or
result readback can replace it between the claim and publication. -/
theorem worker_readback {p session traces q out}
    (ok : Returned (selectedAttempt p session traces q) (.ok out)) :
    Returned (ordinaryAttempt p session traces q) (.ok out) ∨
      ∃ b : BatchBackend IO, b.session = session ∧ Returned (validateBatchM b q) (.ok out) := by
  obtain ⟨s,t,ran⟩ := ok
  unfold selectedAttempt NU8Acceptance.attemptSelected at ran
  cases selected : p.batch with
  | none => exact Or.inl ⟨s,t,by simpa only [selected,ordinaryAttempt] using ran⟩
  | some h =>
    simp only [selected] at ran
    obtain ⟨mode,u,_,after⟩ := returned_bind ran
    cases mode with
    | none => exact Or.inl ⟨u,t,after⟩
    | some mode => exact Or.inr (checked_attempt ⟨u,t,after⟩)

end Zcash.Runtime.NU8BatchPublication
