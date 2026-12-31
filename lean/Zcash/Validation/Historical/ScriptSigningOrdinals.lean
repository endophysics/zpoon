module

public import Zcash.Pools.Transparent.Script.Proofs
public import Zcash.Pools.Transparent.Script.VM.DemandProofs

@[expose] public section

namespace Zcash.Validation.Historical.ScriptSigningOrdinals

open Zcash.Pools.Transparent.Script

private theorem checked_length (h : VM.Checked ctx candidate events result) : events.length ≤ 2 := by
  cases h <;> simp

private theorem search_length (h : VM.Search ctx site si ki sigs keys events result) :
    events.length ≤ 2 * keys.length := by
  induction h with
  | complete => simp
  | short _ _ => simp
  | fail _ check =>
    have bound := checked_length check
    simp only [List.length_cons]; omega
  | step _ check _ ih =>
    have bound := checked_length check
    simp only [List.length_append, List.length_cons] at *; omega

private theorem layout_keys (h : VM.Layout site ops stack (.ok layout)) : layout.keys.length ≤ 20 := by
  cases h <;> simp_all [List.length_take] <;> omega

private theorem signing_length (h : VM.Signing ctx site ops stack events result) : events.length ≤ 40 := by
  cases h with
  | bad _ | policy _ _ _ => simp
  | failed layout _ search | done layout _ search =>
    have a := search_length search
    have b := layout_keys layout
    omega

private theorem effect_length (h : VM.InstructionEffect ctx phase program s ins events result) :
    events.length ≤ 40 := by
  cases h <;> try simp_all
  all_goals exact signing_length (by assumption)

private theorem instruction_length (h : VM.InstructionRun ctx phase program s ins events result) :
    events.length ≤ 40 := by
  cases h with
  | effect _ _ _ _ effect => exact effect_length effect
  | _ => simp

private theorem instruction_pc_aux
    (h : VM.InstructionRun ctx phase program s ins events result) :
    ∀ next, result = .ok next → next.pc = ins.stop := by
  cases h with
  | effect _ _ _ _ effect =>
    intro next eq
    cases effect <;> simp_all [VM.stackBound, VM.charged] <;>
      repeat' first | split at eq | subst next | simp_all
  | _ => simp

private theorem phase_length (h : VM.PhaseRun ctx phase program state events result) :
    events.length ≤ 40 * (program.size - state.pc) := by
  induction h with
  | done | unbalanced | malformed => simp
  | failure frame step =>
    have progress := instruction_progress frame
    have length := instruction_length step
    omega
  | @next ins s first next rest result frame step tail ih =>
    have progress := instruction_progress frame
    have pc := instruction_pc_aux step next rfl
    have length := instruction_length step
    simp only [List.length_append]
    omega

private theorem program_count (h : VM.ProgramRun ctx phase program stack events result) :
    events.length ≤ 400000 := by
  cases h with
  | oversized _ => simp
  | run size run =>
    have bound := phase_length run
    simp only [Nat.sub_zero] at bound
    omega

/-- At most three 10,000-byte phases; each decoded instruction consumes at
least one original byte and yields at most twenty attempts and verifications.
Includes unsuccessful runs, and counts attempts even though they are local. -/
theorem event_count (run : VM.Evaluation ctx unlock lock events result) : events.length ≤ 1200000 := by
  cases run with
  | unlockFailure u => have := program_count u; omega
  | lockFailure u l | outerFalse u l _ | ordinary u l _ _
  | pushOnlyFailure u l _ _ _ | savedEmpty u l _ _ _ =>
    have a := program_count u
    have b := program_count l
    simp only [List.length_append]
    omega
  | redeemFailure u l _ _ _ r | redeemFalse u l _ _ _ r _ | redeemSuccess u l _ _ _ r _ =>
    have a := program_count u
    have b := program_count l
    have c := program_count r
    simp only [List.length_append]
    omega

theorem event_ordinal (run : VM.Evaluation ctx unlock lock events result)
    (site : events[i]? = some e) : i < 1200000 :=
  Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp site).1 (event_count run)

end Zcash.Validation.Historical.ScriptSigningOrdinals
