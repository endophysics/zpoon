module

public import Zcash.Pools.Transparent.Script.VM.CoreProofs
public import Zcash.Pools.Transparent.Script.VM.LocalProofs
public import Zcash.Pools.Transparent.Script.VM.PushProofs
public import Zcash.Pools.Transparent.Script.VM.SkipProofs
public import Zcash.Pools.Transparent.Script.VM.IfProofs
public import Zcash.Pools.Transparent.Script.VM.EndProofs
public import Zcash.Pools.Transparent.Script.VM.PlainProofs
public import Zcash.Pools.Transparent.Script.VM.TimeProofs
public import Zcash.Pools.Transparent.Script.VM.CryptoProofs

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

private theorem instruction_forbidden_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (forbidden : Disabled ins.opcode ∨ ins.opcode = 101 ∨ ins.opcode = 102) :
    Runs (advance ctx phase program s ins) events result ↔ InstructionRun ctx phase program s ins events result := by
  have disable : Disabled ins.opcode → disabled ins.opcode = true := by
    simp [disabled, Disabled, Bool.or_eq_true, Bool.and_eq_true, or_assoc]
  constructor
  · intro run
    by_cases large : 520 < ins.payloadStop - ins.payloadStart
    · obtain ⟨rfl, rfl⟩ := (advance_element_iff _ _ _ _ _ _ _ large).mp run
      exact .element large
    have size := Nat.le_of_not_gt large
    by_cases high : 201 < (charged s ins).ops
    · obtain ⟨rfl, rfl⟩ := (advance_cost_iff _ _ _ _ _ _ _ size high).mp run
      exact .cost size high
    have cost := Nat.le_of_not_gt high
    rcases forbidden with op | op
    · obtain ⟨rfl, rfl⟩ := (advance_disabled_iff _ _ _ _ _ _ _ size cost (disable op)).mp run
      exact .disabled size cost op
    · obtain ⟨rfl, rfl⟩ := (advance_invalidConditional_iff _ _ _ _ _ _ _ size cost op).mp run
      exact .invalidConditional size cost op
  · intro run
    cases run with
    | element large => exact (advance_element_iff _ _ _ _ _ _ _ large).mpr ⟨rfl, rfl⟩
    | cost size high => exact (advance_cost_iff _ _ _ _ _ _ _ size high).mpr ⟨rfl, rfl⟩
    | disabled size cost op => exact (advance_disabled_iff _ _ _ _ _ _ _ size cost (disable op)).mpr ⟨rfl, rfl⟩
    | invalidConditional size cost op =>
      exact (advance_invalidConditional_iff _ _ _ _ _ _ _ size cost op).mpr ⟨rfl, rfl⟩
    | effect _ _ enabled normal _ => rcases forbidden with op | op; exact (enabled op).elim; omega

/-- Exhaustive dispatch: control is live even in skipped branches. Disabled
and unconditionally invalid operations cannot reach the local transition. -/
theorem instruction_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State) :
    Runs (advance ctx phase program s ins) events result ↔ InstructionRun ctx phase program s ins events result := by
  by_cases branch : ins.opcode = 99 ∨ ins.opcode = 100
  · exact instruction_if_iff _ _ _ _ _ _ _ branch
  by_cases ending : ins.opcode = 103 ∨ ins.opcode = 104
  · exact instruction_end_iff _ _ _ _ _ _ _ ending
  by_cases active : Reached s
  case neg => exact instruction_skipped_iff _ _ _ _ _ _ _ (by omega) active
  by_cases forbidden : Disabled ins.opcode ∨ ins.opcode = 101 ∨ ins.opcode = 102
  · exact instruction_forbidden_iff _ _ _ _ _ _ _ forbidden
  by_cases push : ins.opcode ≤ 78
  · exact instruction_push_iff _ _ _ _ _ _ _ push active
  by_cases time : ins.opcode = 177
  · exact instruction_time_iff _ _ _ _ _ _ _ time active
  by_cases hash : 166 ≤ ins.opcode ∧ ins.opcode ≤ 170
  · exact instruction_hash_iff _ _ _ _ _ _ _ active hash.1 hash.2
  by_cases sign : 172 ≤ ins.opcode ∧ ins.opcode ≤ 175
  · exact instruction_signing_iff _ _ _ _ _ _ _ active sign.1 sign.2
  by_cases localCode : LocalOpcode ins.opcode
  · exact instruction_local_iff _ _ _ _ _ _ _ localCode active
  apply instruction_plain_iff _ _ _ _ _ _ _ _ active
  unfold LocalOpcode at localCode
  unfold Disabled at forbidden
  unfold PlainOpcode
  omega

/-- Both directions cover the entire trace and its result, not just
a successful final stack or the presence of a valid signature. -/
theorem execute_iff (ctx : Context) (unlock lock : ByteArray) (events : List Event)
    (result : Except Failure Unit) :
    Runs (execute ctx unlock lock) events result ↔ Evaluation ctx unlock lock events result :=
  execute_iff_of_instruction instruction_iff ctx unlock lock events result

end Zcash.Pools.Transparent.Script.VM
