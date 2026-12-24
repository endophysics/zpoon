module

public import Zcash.Experimental.NU8.Authorization.LegacyReplayProofs
public import Zcash.Pools.Transparent.Script.VM.DemandProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Resources.Legacy

open Zcash.Pools.Transparent.Script
open Zcash.Experimental.NU8.Authorization

/-- Two semantic events per inspected key: the attempt and, only if the
encoding and policy checks pass, the verification. This is independent of
whether that verification returns true. -/
def searchEventBudget (keyCount : Nat) : Nat := 2 * keyCount

/-- A single reached signature instruction has at most twenty keys. -/
def signingEventBudget : Nat := searchEventBudget 20

private theorem checked_length (h : VM.Checked ctx candidate events result) :
    events.length ≤ 2 := by
  cases h <;> simp

/-- Each iteration removes a key, including failed cryptographic trials. A
short search, invalid encoding, or failed verification cannot increase the
bound. -/
theorem search_length (h : VM.Search ctx site si ki sigs keys events result) :
    events.length ≤ searchEventBudget keys.length := by
  induction h with
  | complete => simp [searchEventBudget]
  | short _ _ => simp [searchEventBudget]
  | fail _ check =>
    have bound := checked_length check
    simp only [List.length_cons, searchEventBudget]
    omega
  | step _ check _ ih =>
    have bound := checked_length check
    simp only [List.length_append, List.length_cons, searchEventBudget] at *
    omega

private theorem layout_keys (h : VM.Layout site ops stack (.ok layout)) :
    layout.keys.length ≤ 20 := by
  cases h <;> simp_all [List.length_take] <;> omega

/-- This covers an instruction that itself fails, including one that fails
late in multisignature search. The key limit comes from the actual layout
rules, not from an assumed event count. -/
theorem signing_length (h : VM.Signing ctx site ops stack events result) :
    events.length ≤ signingEventBudget := by
  cases h with
  | bad _ | policy _ _ _ => simp [signingEventBudget, searchEventBudget]
  | failed layout _ search | done layout _ search =>
    have a := search_length search
    have b := layout_keys layout
    simp only [signingEventBudget, searchEventBudget] at *
    omega

/-- Conservative, source-driven limit for one actual job. The redeem phase
is allowed 10,000 bytes independently: its bytes come from the saved stack,
not directly from the locking script. Oversized phases stop without events. -/
def jobEventBudget (job : Legacy.Job) : Nat :=
  signingEventBudget * (job.unlock.size + job.lock.size + 10000)

private theorem effect_length
    (h : VM.InstructionEffect ctx phase program s ins events result) :
    events.length ≤ signingEventBudget := by
  cases h <;> simp_all [signingEventBudget, searchEventBudget]
  all_goals
    first
    | exact signing_length (by assumption)
    | have bound := signing_length (by assumption)
      simpa [signingEventBudget, searchEventBudget] using bound

private theorem instruction_length
    (h : VM.InstructionRun ctx phase program s ins events result) :
    events.length ≤ signingEventBudget := by
  cases h with
  | effect _ _ _ _ effect => exact effect_length effect
  | _ => simp [signingEventBudget, searchEventBudget]

private theorem instruction_pc_aux
    (h : VM.InstructionRun ctx phase program s ins events result) :
    ∀ next, result = .ok next → next.pc = ins.stop := by
  cases h with
  | effect _ _ _ _ effect =>
    intro next eq
    cases effect <;> simp_all [VM.stackBound, VM.charged] <;>
      repeat' first | split at eq | subst next | simp_all
  | _ => simp

private theorem instruction_pc
    (h : VM.InstructionRun ctx phase program s ins events (.ok next)) :
    next.pc = ins.stop :=
  instruction_pc_aux h next rfl

/-- Each framed instruction advances at least one original program byte.
This includes inactive instructions; events themselves are produced only by
reached hash and signing instructions. -/
theorem phase_length
    (h : VM.PhaseRun ctx phase program state events result) :
    events.length ≤ signingEventBudget * (program.size - state.pc) := by
  induction h with
  | done | unbalanced | malformed => simp
  | failure frame step =>
    have progress := instruction_progress frame
    have length := instruction_length step
    have positive := Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le progress.1 progress.2)
    calc
      _ ≤ signingEventBudget := length
      _ ≤ signingEventBudget * (program.size - _) := by
        simpa using Nat.mul_le_mul_left signingEventBudget positive
  | @next ins s first next rest result frame step tail ih =>
    have progress := instruction_progress frame
    have pc := instruction_pc step
    have length := instruction_length step
    simp only [List.length_append]
    calc
      _ ≤ signingEventBudget + signingEventBudget * (program.size - next.pc) :=
        Nat.add_le_add length ih
      _ = signingEventBudget * ((program.size - next.pc) + 1) := by simp [Nat.mul_add, Nat.add_comm]
      _ ≤ signingEventBudget * (program.size - s.pc) := by
        apply Nat.mul_le_mul_left
        omega

theorem program_length
    (h : VM.ProgramRun ctx phase program stack events result) :
    events.length ≤ signingEventBudget * program.size ∧
      events.length ≤ signingEventBudget * 10000 := by
  cases h with
  | oversized _ => simp
  | run size run =>
    have bound := phase_length run
    simp only [Nat.sub_zero] at bound
    exact ⟨bound, Nat.le_trans bound (Nat.mul_le_mul_left _ size)⟩

/-- Bound the complete actual VM evaluation, including every early or late
failure. The third phase, if selected, is bounded separately rather than
assumed to be a slice of the source. -/
theorem evaluation_length {job : Legacy.Job} {events result}
    (run : VM.Evaluation job.context job.unlock job.lock events result) :
    events.length ≤ jobEventBudget job := by
  cases run with
  | unlockFailure u =>
    have a := (program_length u).1
    simp [jobEventBudget, signingEventBudget, searchEventBudget] at *
    omega
  | lockFailure u l | outerFalse u l _ | ordinary u l _ _
  | pushOnlyFailure u l _ _ _ | savedEmpty u l _ _ _ =>
    have a := (program_length u).1
    have b := (program_length l).1
    simp [jobEventBudget, signingEventBudget, searchEventBudget] at *
    omega
  | redeemFailure u l _ _ _ r | redeemFalse u l _ _ _ r _
  | redeemSuccess u l _ _ _ r _ =>
    have a := (program_length u).1
    have b := (program_length l).1
    have c := (program_length r).2
    simp [jobEventBudget, signingEventBudget, searchEventBudget] at *
    omega

theorem execution_length {r : Legacy.Record} {result}
    (run : Legacy.Execution r result) :
    r.events.length ≤ jobEventBudget r.input :=
  evaluation_length run.1

/-- The same budget applies to the actual suspension plan, not just its
declarative big-step presentation. -/
theorem plan_length {job : Legacy.Job} {events result}
    (run : VM.Runs (Legacy.program job) events result) :
    events.length ≤ jobEventBudget job :=
  evaluation_length ((VM.execute_iff ..).mp run)

private theorem consumed_runs {plan rest : VM.Plan Unit} {pre suffix result}
    (cut : Legacy.Consumed plan pre rest) (tail : VM.Runs rest suffix result) :
    VM.Runs plan (pre ++ suffix) result := by
  induction cut generalizing suffix result with
  | nil => simpa using tail
  | attempt _ ih => simpa using VM.Runs.attempt (ih tail)
  | hash width _ ih => simpa using VM.Runs.hash width (ih tail)
  | verify width _ ih => simpa using VM.Runs.verify width (ih tail)

/-- Every actual suspended prefix fits the same independent job budget,
including a prefix ending between an attempt and its verification. -/
theorem prefix_length {job : Legacy.Job} {pre suffix rest result}
    (cut : Legacy.Consumed (Legacy.program job) pre rest)
    (tail : VM.Runs rest suffix result) :
    pre.length ≤ jobEventBudget job := by
  have bound := plan_length (consumed_runs cut tail)
  simp only [List.length_append] at bound
  omega

/-- Executable selector over the independently prepared source jobs. -/
def jobsEventBudget (jobs : List Legacy.Job) : Nat :=
  (jobs.map jobEventBudget).sum

/-- Pointwise realization is enough; the outcome of each record may differ.
The order/association to prepared jobs is stated explicitly. -/
theorem records_length (records : List Legacy.Record)
    (valid : ∀ r ∈ records, ∃ result, Legacy.Execution r result) :
    (records.map (fun r => r.events.length)).sum ≤
      jobsEventBudget (records.map Legacy.Record.input) := by
  induction records with
  | nil => simp [jobsEventBudget]
  | cons r rs ih =>
    obtain ⟨result, execution⟩ := valid r (by simp)
    have rest : ∀ x ∈ rs, ∃ result, Legacy.Execution x result := by
      intro x member
      exact valid x (by simp [member])
    have head := execution_length execution
    have tail := ih rest
    simp only [jobsEventBudget, List.map_cons, List.sum_cons, List.map_map] at *
    omega

/-- The successful scanner consumes exactly the prepared source inventory. -/
theorem scan_success_budget {jobs : List Legacy.Job} {records : List Legacy.Record}
    (scan : Legacy.scan jobs records = .ok ()) :
    (records.map (fun r => r.events.length)).sum ≤ jobsEventBudget jobs := by
  obtain ⟨order, execution⟩ := (Legacy.scan_success jobs records).mp scan
  have bound := records_length records (by
    intro r member
    exact ⟨.ok (), execution r member⟩)
  simpa [order] using bound

/-- On a Script rejection the scanner retains the successful prefix and the
failing record, and never executes the remaining source jobs. -/
theorem scan_failure_budget {jobs : List Legacy.Job} {records : List Legacy.Record}
    {occ idx reason}
    (scan : Legacy.scan jobs records = .error (.script occ idx reason)) :
    (records.map (fun r => r.events.length)).sum ≤ jobsEventBudget jobs := by
  obtain ⟨before, failed, remaining, rows, order, success, _, _, failure⟩ :=
    (Legacy.scan_script jobs records occ idx reason).mp scan
  have bound := records_length (before ++ [failed]) (by
    intro r member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · exact ⟨.ok (), success r member⟩
    · exact ⟨.error reason, failure⟩)
  subst records
  rw [order]
  simp [jobsEventBudget, List.map_append] at bound ⊢
  omega

/-- Every actual verification in a modern legacy record is associated with
that job's 32-byte message and uses the syntactically admitted key and DER
operand. This applies equally to failing executions. -/
theorem execution_verify_bounds {r : Legacy.Record} {result trial digest b}
    (run : Legacy.Execution r result) (required : r.input.context.requireAll = true)
    (member : VM.Event.verify trial digest b ∈ r.events) :
    digest = r.input.message.val ∧ digest.size = 32 ∧
      trial.candidate.operand.size ≤ 73 ∧ trial.candidate.key.size ≤ 65 := by
  have origin := VM.evaluation_verify_origin run.1 required _ member
  obtain ⟨candidate, same, der, key, _, _⟩ := origin trial digest b rfl
  subst trial
  have message := run.2 _ _ _ member
  refine ⟨message, ?_, ?_, ?_⟩
  · rw [message]; exact r.input.message.property
  · exact der.2.1
  · rcases key with ⟨size, _⟩ | ⟨size, _⟩ <;>
      simp only [VM.makeTrial] at * <;> omega

/-- A replayed record has the same verification-message and operand bounds;
no assumption of successful Script execution is required. -/
theorem replay_verify_bounds {r : Legacy.Record} {result trial digest b}
    (run : Legacy.replay r = .ok result) (required : r.input.context.requireAll = true)
    (member : VM.Event.verify trial digest b ∈ r.events) :
    digest = r.input.message.val ∧ digest.size = 32 ∧
      trial.candidate.operand.size ≤ 73 ∧ trial.candidate.key.size ≤ 65 :=
  execution_verify_bounds ((Legacy.replay_iff ..).mp run) required member

end Zcash.Experimental.NU8.Resources.Legacy
