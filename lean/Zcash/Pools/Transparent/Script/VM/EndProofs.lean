module

public import Zcash.Pools.Transparent.Script.VM.CoreProofs

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

theorem instruction_end_sound (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (op : ins.opcode = 103 ∨ ins.opcode = 104)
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
    apply (advance_end_iff _ _ _ _ _ _ _ size cost op).2
    cases effect <;> simp_all [LocalOpcode, endOutcome, stackBound] <;> try omega

theorem instruction_end_complete (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (op : ins.opcode = 103 ∨ ins.opcode = 104)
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
      rcases (advance_end_iff _ _ _ _ _ _ _ size cost op).1 run with ⟨rfl, rfl⟩
      cases hs : s.branches with
      | nil =>
        simp only [endOutcome, hs]
        rcases op with h | h
        · exact .effect size cost enabled normal (.elseMissing h hs)
        · exact .effect size cost enabled normal (.endMissing h hs)
      | cons b rest =>
        rcases op with h | h
        · simp only [endOutcome, hs, h, ite_true]
          exact .effect size cost enabled normal (.elseBranch h hs)
        · have neq : ins.opcode ≠ 103 := by omega
          simp only [endOutcome, hs, neq, ite_false]
          exact .effect size cost enabled normal (.endBranch h hs)

theorem instruction_end_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (op : ins.opcode = 103 ∨ ins.opcode = 104) :
    Runs (advance ctx phase program s ins) events result ↔
      InstructionRun ctx phase program s ins events result :=
  ⟨instruction_end_complete ctx phase program s ins events result op,
    instruction_end_sound ctx phase program s ins events result op⟩

end Zcash.Pools.Transparent.Script.VM
