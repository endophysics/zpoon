module

public import Zcash.Pools.Transparent.Script.VM.CoreProofs

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

theorem instruction_plain_sound (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (op : PlainOpcode ins.opcode) (active : Reached s)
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
    apply (advance_plain_iff _ _ _ _ _ _ _ size cost enabled op active).2
    cases effect <;> simp_all [PlainOpcode, LocalOpcode, plainOutcome, stackBound] <;> try omega
    all_goals split <;> try simp_all <;> try omega
    all_goals split <;> try simp_all <;> try omega
    all_goals split <;> try simp_all <;> try omega

theorem instruction_plain_complete (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (op : PlainOpcode ins.opcode) (active : Reached s)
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
      · have range := op
        unfold PlainOpcode at range
        have normal : ins.opcode ≠ 101 ∧ ins.opcode ≠ 102 := by omega
        rcases (advance_plain_iff _ _ _ _ _ _ _ size cost disabled op active).1 run with ⟨rfl, rfl⟩
        by_cases neg : ins.opcode = 79
        · simp only [plainOutcome, neg, ite_true]
          exact .effect size cost disabled normal (.minusOne active neg)
        · by_cases small : 81 ≤ ins.opcode ∧ ins.opcode ≤ 96
          · simp only [plainOutcome, neg, ite_false, small, ite_true]
            exact .effect size cost disabled normal (.integer active small.1 small.2)
          · by_cases nop : ins.opcode = 97 ∨ ins.opcode = 176 ∨ 178 ≤ ins.opcode ∧ ins.opcode ≤ 185
            · simp only [plainOutcome, neg, ite_false, small, nop, ite_true]
              exact .effect size cost disabled normal (.nop active nop)
            · have invalid : ins.opcode = 80 ∨ ins.opcode = 98 ∨ ins.opcode = 137 ∨
                  ins.opcode = 138 ∨ ins.opcode ≥ 186 := by omega
              simp only [plainOutcome, neg, ite_false, small, nop, stackBound]
              exact .effect size cost disabled normal (.invalid active invalid)

theorem instruction_plain_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (op : PlainOpcode ins.opcode) (active : Reached s) :
    Runs (advance ctx phase program s ins) events result ↔
      InstructionRun ctx phase program s ins events result :=
  ⟨instruction_plain_complete ctx phase program s ins events result op active,
    instruction_plain_sound ctx phase program s ins events result op active⟩

end Zcash.Pools.Transparent.Script.VM
