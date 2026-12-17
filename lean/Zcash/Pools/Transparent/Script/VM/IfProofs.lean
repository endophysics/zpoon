module

public import Zcash.Pools.Transparent.Script.VM.CoreProofs

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

theorem instruction_if_sound (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (op : ins.opcode = 99 ∨ ins.opcode = 100)
    (run : InstructionRun ctx phase program s ins events result) :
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
    apply (advance_if_iff _ _ _ _ _ _ _ size cost op).2
    cases effect <;> simp_all [LocalOpcode, ifOutcome, stackBound] <;> try omega

theorem instruction_if_complete (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (op : ins.opcode = 99 ∨ ins.opcode = 100)
    (run : Runs (advance ctx phase program s ins) events result) :
    InstructionRun ctx phase program s ins events result := by
  by_cases large : 520 < ins.payloadStop - ins.payloadStart
  · rcases (advance_element_iff _ _ _ _ _ _ _ large).1 run with ⟨rfl, rfl⟩
    exact .element large
  · have size : ins.payloadStop - ins.payloadStart ≤ 520 := by omega
    by_cases high : 201 < (charged s ins).ops
    · rcases (advance_cost_iff _ _ _ _ _ _ _ size high).1 run with ⟨rfl, rfl⟩
      exact .cost size high
    · have cost : (charged s ins).ops ≤ 201 := by omega
      have enabled : ¬ Disabled ins.opcode := by unfold Disabled; omega
      have normal : ins.opcode ≠ 101 ∧ ins.opcode ≠ 102 := by omega
      rcases (advance_if_iff _ _ _ _ _ _ _ size cost op).1 run with ⟨rfl, rfl⟩
      by_cases active : Reached s
      · cases h : s.stack with
        | nil =>
          simp only [ifOutcome, active, h]
          exact .effect size cost enabled normal (.branchMissing active op h)
        | cons x rest =>
          simp only [ifOutcome, active, h]
          exact .effect size cost enabled normal (.branchActive active op h)
      · simp only [ifOutcome, active, ite_false]
        exact .effect size cost enabled normal (.branchSkipped active op)

theorem instruction_if_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (op : ins.opcode = 99 ∨ ins.opcode = 100) :
    Runs (advance ctx phase program s ins) events result ↔
      InstructionRun ctx phase program s ins events result :=
  ⟨instruction_if_complete ctx phase program s ins events result op,
    instruction_if_sound ctx phase program s ins events result op⟩

end Zcash.Pools.Transparent.Script.VM
