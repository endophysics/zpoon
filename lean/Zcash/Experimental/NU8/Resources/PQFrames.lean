module

public import Zcash.Experimental.NU8.Acceptance.AuthorizationPQSource
public import Zcash.Experimental.NU8.Authorization.PQ.RunProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.PQFrames

open Zcash.Experimental.NU8.Authorization.PQ
open Zcash.Experimental.NU8.Acceptance.AuthorizationProgress
open Zcash.Pools.Transparent.Script (instruction_progress instruction_readback)

/-- Byte fields in the request, independent of the provider's return. The
full source backing and the signing context are budgeted separately. -/
def Payload : VM.Event → Prop
  | .hash _ _ input output => input.size ≤ 520 ∧ output.size = 32
  | .verify _ key signature _ => key.size = 40 ∧ signature.size = 7812

def site : VM.Event → VM.Site
  | .hash site .. | .verify site .. => site

private theorem answer_shape (run : VM.Answer limit count ins key sig ok events next)
    (bound : count ≤ limit) : next ≤ limit ∧
    ∀ e ∈ events, Payload e ∧ (site e).pc = ins.start ∧
      (site e).opcode = ins.opcode ∧ (site e).ordinal = count := by
  cases run with
  | empty => exact ⟨bound, by simp⟩
  | signed available key sig =>
    refine ⟨by omega, ?_⟩
    intro e mem
    simp only [List.mem_singleton] at mem
    subst e
    exact ⟨⟨key,sig⟩, rfl,rfl,rfl⟩

private theorem effect_shape (run : VM.Effect ctx limit body s ins count events next t)
    (bound : count ≤ limit) : next ≤ limit ∧
    ∀ e ∈ events, Payload e ∧ (site e).pc = ins.start ∧
      (site e).opcode = ins.opcode ∧ (site e).ordinal = count := by
  cases run with
  | hash _ op args top width =>
    have limited := args.limited
    rw [top] at limited
    obtain code | code := op
    all_goals
      refine ⟨bound, ?_⟩
      intro e mem
      simp only [List.mem_singleton] at mem
      subst e
      exact ⟨⟨limited _ (by simp [VM.limitedItems, code]), width⟩, rfl,rfl,rfl⟩
  | check _ answer _ => exact answer_shape answer bound
  | _ => exact ⟨bound, by simp⟩

private theorem steps_shape (run : VM.Steps ctx limit body s count events last total)
    (bound : count ≤ limit) :
    ∀ e ∈ events, Payload e ∧ (site e).pc < body.size ∧ (site e).opcode < 256 ∧ (site e).ordinal ≤ limit := by
  induction run with
  | stop => simp
  | next frame _ step _ _ ih =>
    obtain ⟨nextBound, reached⟩ := effect_shape step bound
    intro e mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨payload, pc, opcode, ordinal⟩ := reached e mem
      have range := instruction_progress frame
      obtain ⟨start, code, _⟩ := instruction_readback frame
      exact ⟨payload, by omega, by rw [opcode, code]; exact UInt8.toNat_lt _, by omega⟩
    · exact ih nextBound e mem

/-- Each real PQ primitive in a successful run has at most one bounded
payload; the bound on the number of such requests is a different result. -/
theorem run_payload {job : Job} {opened : VM.Input} {events n}
    (run : VM.Runs (program job opened) events (.ok n)) {e : VM.Event} (hit : e ∈ events) :
    Payload e ∧ (site e).pc < 10000 ∧ (site e).opcode < 256 ∧ (site e).ordinal ≤ 20 := by
  obtain ⟨last, body⟩ := VM.execute_body run
  obtain ⟨payload, pc, opcode, ordinal⟩ := steps_shape body.steps (Nat.zero_le _) e hit
  exact ⟨payload, Nat.lt_of_lt_of_le pc body.size, opcode, Nat.le_trans ordinal (Nat.min_le_right ..)⟩

/-- Fields of one reached call. The binder additionally serializes the
original transaction and provider identity, not counted as VM payload. -/
def Fields (call : Receipt) : Prop :=
  Payload call.event ∧ (site call.event).pc < 10000 ∧ (site call.event).opcode < 256 ∧
  (site call.event).ordinal ≤ 20 ∧ call.header.body.size ≤ 10000 ∧ call.header.ctx.size = 6 ∧
  call.header.input.message.val.size = 32

/-- The selected collector serializes the original body and concrete six-byte
Bonsai context from the associated receipt, in addition to the event fields. -/
theorem receipt_payload {s : Session} {r : Record} (source : PQRecordSource s r)
    {call : Receipt} (member : call ∈ r.calls) :
    Fields call := by
  obtain ⟨opened, _, ⟨_, opening⟩, _, calls, run⟩ := source
  have event : call.event ∈ r.events := List.mem_map_of_mem member
  obtain ⟨payload, pc, opcode, ordinal⟩ := run_payload run event
  refine ⟨payload, pc, opcode, ordinal, ?_, ?_, call.header.input.message.property⟩
  · rw [calls _ member]
    exact opening.body
  · rw [calls _ member]
    rfl

end Zcash.Experimental.NU8.Resources.PQFrames
