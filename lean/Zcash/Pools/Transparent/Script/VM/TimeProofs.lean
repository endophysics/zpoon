module

public import Zcash.Pools.Transparent.Script.VM.CoreProofs

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

def TimeValid (ctx : Context) (x : ByteArray) : Prop :=
  0 ≤ number x ∧ (number x < 500000000 ↔ ctx.lockTime < 500000000) ∧
    number x ≤ Int.ofNat ctx.lockTime ∧ ctx.sequence ≠ 4294967295

instance (ctx : Context) (x : ByteArray) : Decidable (TimeValid ctx x) := by
  unfold TimeValid
  infer_instance

def timeOutcome (ctx : Context) (s : State) (ins : Instruction) : Except Failure State :=
  match s.stack with
  | [] => .error .underflow
  | x :: _ =>
    if x.size > 5 then .error .numeric
    else if TimeValid ctx x then stackBound (.ok (charged s ins))
    else .error .lockTime

private theorem time_check (ctx : Context) (x : ByteArray) :
    (decide (number x < 0) ||
      (decide (number x < 500000000) != decide (ctx.lockTime < 500000000)) ||
      decide (number x > Int.ofNat ctx.lockTime) || ctx.sequence == 4294967295) = false ↔
        TimeValid ctx x := by
  simp [TimeValid, and_assoc]

theorem advance_time_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (size : ins.payloadStop - ins.payloadStart ≤ 520) (cost : (charged s ins).ops ≤ 201)
    (op : ins.opcode = 177) (active : Reached s) :
    Runs (advance ctx phase program s ins) events result ↔
      events = [] ∧ result = timeOutcome ctx s ins := by
  have cost' : ¬ 201 < s.ops + 1 := by simp [charged, op] at cost; omega
  have running : s.branches.all id = true := (reached_iff s).2 active
  simp only [advance, Id.run, pure, ite_eq_right (Nat.not_lt_of_ge size), op]
  simp only [ite_eq_right cost', disabled, Nat.reduceLT, ite_true, Bool.false_eq_true,
    ite_false, running, Bool.not_true, timeOutcome]
  cases hs : s.stack with
  | nil => simp [cost', failed, runs_done_iff]
  | cons x rest =>
    by_cases wide : x.size > 5
    · simp [wide, cost', failed, runs_done_iff]
    · simp only [wide, ite_false]
      by_cases good : TimeValid ctx x
      · have cond := (time_check ctx x).2 good
        simp only [cond, Bool.false_eq_true, ite_false, good, ite_true]
        simpa [charged, op, hs, cost'] using checked_iff (charged s ins) events result
      · have cond : (decide (number x < 0) ||
          (decide (number x < 500000000) != decide (ctx.lockTime < 500000000)) ||
          decide (number x > Int.ofNat ctx.lockTime) || ctx.sequence == 4294967295) = true := by
          cases h : (decide (number x < 0) ||
            (decide (number x < 500000000) != decide (ctx.lockTime < 500000000)) ||
            decide (number x > Int.ofNat ctx.lockTime) || ctx.sequence == 4294967295) with
          | true => rfl
          | false => exact False.elim (good ((time_check ctx x).1 h))
        simp only [cond, ite_true, good, ite_false, failed]
        simp [cost', disabled, runs_done_iff]

theorem instruction_time_sound (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (op : ins.opcode = 177) (active : Reached s)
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
    apply (advance_time_iff _ _ _ _ _ _ _ size cost op active).2
    cases effect <;> simp_all [LocalOpcode, timeOutcome, TimeValid, stackBound] <;> try omega
    all_goals split <;> try simp_all <;> try omega
    all_goals split <;> try simp_all <;> try omega
    all_goals split <;> try simp_all <;> try omega

theorem instruction_time_complete (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (op : ins.opcode = 177) (active : Reached s)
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
      rcases (advance_time_iff _ _ _ _ _ _ _ size cost op active).1 run with ⟨rfl, rfl⟩
      cases h : s.stack with
      | nil =>
        simp only [timeOutcome, h, stackBound]
        exact .effect size cost enabled normal (.timeMissing active op h)
      | cons x rest =>
        by_cases wide : x.size > 5
        · simp only [timeOutcome, h, wide, ite_true, stackBound]
          exact .effect size cost enabled normal (.timeWide active op h wide)
        · have width : x.size ≤ 5 := by omega
          by_cases valid : TimeValid ctx x
          · simp only [timeOutcome, h, wide, ite_false, valid, ite_true]
            exact .effect size cost enabled normal
              (.timeSuccess active op h width valid.1 valid.2.1 valid.2.2.1 valid.2.2.2)
          · have bad : number x < 0 ∨
                ((number x < 500000000) ↔ ¬ ctx.lockTime < 500000000) ∨
                number x > Int.ofNat ctx.lockTime ∨ ctx.sequence = 4294967295 := by
              unfold TimeValid at valid
              by_cases a : number x < 0 <;>
              by_cases b : number x < 500000000 <;>
              by_cases c : ctx.lockTime < 500000000 <;>
              by_cases d : number x > Int.ofNat ctx.lockTime <;>
              by_cases e : ctx.sequence = 4294967295 <;>
              simp_all <;> try omega
            simp only [timeOutcome, h, wide, ite_false, valid, stackBound]
            exact .effect size cost enabled normal (.timeFailure active op h width bad)

theorem instruction_time_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (op : ins.opcode = 177) (active : Reached s) :
    Runs (advance ctx phase program s ins) events result ↔
      InstructionRun ctx phase program s ins events result :=
  ⟨instruction_time_complete ctx phase program s ins events result op active,
    instruction_time_sound ctx phase program s ins events result op active⟩

end Zcash.Pools.Transparent.Script.VM
