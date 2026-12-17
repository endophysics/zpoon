module

public import Zcash.Pools.Transparent.Script.VM.CoreProofs

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

theorem instruction_local_sound (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (op : LocalOpcode ins.opcode) (active : Reached s)
    (run : InstructionRun ctx phase program s ins events result) :
    Runs (advance ctx phase program s ins) events result := by
  cases run with
  | element size =>
    exact (advance_element_iff _ _ _ _ _ _ _ size).2 ⟨rfl, rfl⟩
  | cost size high =>
    exact (advance_cost_iff _ _ _ _ _ _ _ size high).2 ⟨rfl, rfl⟩
  | disabled size cost disabled =>
    have de : VM.disabled ins.opcode = true := by
      simpa [VM.disabled, Disabled, Bool.or_eq_true, Bool.and_eq_true, or_assoc] using disabled
    exact (advance_disabled_iff _ _ _ _ _ _ _ size cost de).2 ⟨rfl, rfl⟩
  | invalidConditional size cost bad =>
    exact (advance_invalidConditional_iff _ _ _ _ _ _ _ size cost bad).2 ⟨rfl, rfl⟩
  | effect size cost enabled normal effect =>
    apply (advance_local_iff _ _ _ _ _ _ _ size cost enabled op active).2
    cases effect <;> simp_all [LocalOpcode, stackBound, localOutcome] <;> try omega

theorem instruction_local_complete (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (op : LocalOpcode ins.opcode) (active : Reached s)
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
      by_cases disabled : Disabled ins.opcode
      · have de : VM.disabled ins.opcode = true := by
          simpa [VM.disabled, Disabled, Bool.or_eq_true, Bool.and_eq_true, or_assoc] using disabled
        rcases (advance_disabled_iff _ _ _ _ _ _ _ size cost de).1 run with ⟨rfl, rfl⟩
        exact .disabled size cost disabled
      · have normal : ins.opcode ≠ 101 ∧ ins.opcode ≠ 102 := by
          unfold LocalOpcode at op
          omega
        rcases (advance_local_iff _ _ _ _ _ _ _ size cost disabled op active).1 run with ⟨rfl, rfl⟩
        cases h : localOp ins.opcode s.stack s.alt with
        | error e =>
          simp only [localOutcome, h]
          exact .effect size cost disabled normal (.localFailure active op h)
        | ok pair =>
          cases pair with
          | mk stack alt =>
            simp only [localOutcome, h]
            exact .effect size cost disabled normal (.localSuccess active op h)

theorem instruction_local_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (op : LocalOpcode ins.opcode) (active : Reached s) :
    Runs (advance ctx phase program s ins) events result ↔
      InstructionRun ctx phase program s ins events result :=
  ⟨instruction_local_complete ctx phase program s ins events result op active,
    instruction_local_sound ctx phase program s ins events result op active⟩

end Zcash.Pools.Transparent.Script.VM
