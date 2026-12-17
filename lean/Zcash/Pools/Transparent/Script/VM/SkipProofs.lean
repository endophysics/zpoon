module

public import Zcash.Pools.Transparent.Script.VM.CoreProofs

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

theorem instruction_skipped_sound (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (control : ins.opcode ≠ 99 ∧ ins.opcode ≠ 100 ∧ ins.opcode ≠ 103 ∧ ins.opcode ≠ 104)
    (inactive : ¬ Reached s) (run : InstructionRun ctx phase program s ins events result) :
    Runs (advance ctx phase program s ins) events result := by
  cases run with
  | element size => exact (advance_element_iff _ _ _ _ _ _ _ size).2 ⟨rfl, rfl⟩
  | cost size high => exact (advance_cost_iff _ _ _ _ _ _ _ size high).2 ⟨rfl, rfl⟩
  | disabled size cost disabled =>
    have de : VM.disabled ins.opcode = true := by
      simpa [VM.disabled, Disabled, Bool.or_eq_true, Bool.and_eq_true, or_assoc] using disabled
    exact (advance_disabled_iff _ _ _ _ _ _ _ size cost de).2 ⟨rfl, rfl⟩
  | invalidConditional size cost bad =>
    exact (advance_invalidConditional_iff _ _ _ _ _ _ _ size cost bad).2 ⟨rfl, rfl⟩
  | effect size cost enabled normal effect =>
    apply (advance_skipped_iff _ _ _ _ _ _ _ size cost enabled normal control inactive).2
    cases effect <;> simp_all [stackBound] <;> try omega

theorem instruction_skipped_complete (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (control : ins.opcode ≠ 99 ∧ ins.opcode ≠ 100 ∧ ins.opcode ≠ 103 ∧ ins.opcode ≠ 104)
    (inactive : ¬ Reached s) (run : Runs (advance ctx phase program s ins) events result) :
    InstructionRun ctx phase program s ins events result := by
  by_cases large : 520 < ins.payloadStop - ins.payloadStart
  · rcases (advance_element_iff _ _ _ _ _ _ _ large).1 run with ⟨rfl, rfl⟩
    exact .element large
  · have size : ins.payloadStop - ins.payloadStart ≤ 520 := by omega
    by_cases high : 201 < (charged s ins).ops
    · rcases (advance_cost_iff _ _ _ _ _ _ _ size high).1 run with ⟨rfl, rfl⟩
      exact .cost size high
    · have cost : (charged s ins).ops ≤ 201 := by omega
      by_cases disabled : Disabled ins.opcode
      · have de : VM.disabled ins.opcode = true := by
          simpa [VM.disabled, Disabled, Bool.or_eq_true, Bool.and_eq_true, or_assoc] using disabled
        rcases (advance_disabled_iff _ _ _ _ _ _ _ size cost de).1 run with ⟨rfl, rfl⟩
        exact .disabled size cost disabled
      · by_cases bad : ins.opcode = 101 ∨ ins.opcode = 102
        · rcases (advance_invalidConditional_iff _ _ _ _ _ _ _ size cost bad).1 run with ⟨rfl, rfl⟩
          exact .invalidConditional size cost bad
        · have normal : ins.opcode ≠ 101 ∧ ins.opcode ≠ 102 := by omega
          rcases (advance_skipped_iff _ _ _ _ _ _ _ size cost disabled normal control inactive).1 run with ⟨rfl, rfl⟩
          exact .effect size cost disabled normal (.skipped inactive control)

theorem instruction_skipped_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (control : ins.opcode ≠ 99 ∧ ins.opcode ≠ 100 ∧ ins.opcode ≠ 103 ∧ ins.opcode ≠ 104)
    (inactive : ¬ Reached s) :
    Runs (advance ctx phase program s ins) events result ↔
      InstructionRun ctx phase program s ins events result :=
  ⟨instruction_skipped_complete ctx phase program s ins events result control inactive,
    instruction_skipped_sound ctx phase program s ins events result control inactive⟩

end Zcash.Pools.Transparent.Script.VM
