module

public import Zcash.Pools.Transparent.Script.Proofs
public import Zcash.Pools.Transparent.Script.VM.Spec
public import Zcash.Pools.Transparent.Script.VM.Exec
public import Zcash.Pools.Transparent.Script.VM.SigningProofs

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

theorem checked_iff (s : State) (events : List Event) (result : Except Failure State) :
    Runs (checked s) events result ↔ events = [] ∧ result = stackBound (.ok s) := by
  unfold checked stackBound failed done
  split <;> simp_all only [ite_true, ite_false] <;> constructor
  all_goals
    first
    | intro h; cases h; exact ⟨rfl, rfl⟩
    | rintro ⟨rfl, rfl⟩; exact .done

theorem runs_done_iff {α : Type} (r : Except Failure α) (events : List Event)
    (result : Except Failure α) :
    Runs (.done r) events result ↔ events = [] ∧ result = r := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .done

theorem advance_element_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (large : 520 < ins.payloadStop - ins.payloadStart) :
    Runs (advance ctx phase program s ins) events result ↔
      events = [] ∧ result = .error .elementSize := by
  simp [advance, large, failed, runs_done_iff]

theorem advance_cost_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (size : ins.payloadStop - ins.payloadStart ≤ 520) (high : 201 < (charged s ins).ops) :
    Runs (advance ctx phase program s ins) events result ↔
      events = [] ∧ result = .error .opCount := by
  have high' : 201 < s.ops + if ins.opcode > 96 then 1 else 0 := by simpa [charged] using high
  simp only [advance, Id.run, pure, ite_eq_right (Nat.not_lt_of_ge size), ite_eq_left high', failed,
    runs_done_iff]

theorem advance_disabled_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (size : ins.payloadStop - ins.payloadStart ≤ 520) (cost : (charged s ins).ops ≤ 201)
    (disabledOp : disabled ins.opcode = true) :
    Runs (advance ctx phase program s ins) events result ↔
      events = [] ∧ result = .error .disabled := by
  have cost' : s.ops + (if ins.opcode > 96 then 1 else 0) ≤ 201 := by simpa [charged] using cost
  simp only [advance, Id.run, pure, ite_eq_right (Nat.not_lt_of_ge size),
    ite_eq_right (Nat.not_lt_of_ge cost'), disabledOp, ite_true, failed, runs_done_iff]

theorem reached_iff (s : State) : s.branches.all id = true ↔ Reached s := by
  simp [Reached, List.all_eq_true]

theorem disabled_iff (op : Nat) : disabled op = true ↔ Disabled op := by
  simp [disabled, Disabled, Bool.or_eq_true, Bool.and_eq_true, or_assoc]

theorem local_opcode_iff (op : Nat) : validLocal op = true ↔ LocalOpcode op := by
  simp [validLocal, LocalOpcode, Bool.or_eq_true, Bool.and_eq_true, or_assoc]

theorem hash_algorithm_eq (op : Nat) : hashAlgorithm op = DigestAlgorithm op := by
  rfl

theorem advance_invalidConditional_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (size : ins.payloadStop - ins.payloadStart ≤ 520) (cost : (charged s ins).ops ≤ 201)
    (op : ins.opcode = 101 ∨ ins.opcode = 102) :
    Runs (advance ctx phase program s ins) events result ↔
      events = [] ∧ result = .error .invalid := by
  have cost' : s.ops + (if ins.opcode > 96 then 1 else 0) ≤ 201 := by simpa [charged] using cost
  have enabled : disabled ins.opcode = false := by
    cases h : disabled ins.opcode with
    | false => rfl
    | true =>
      have bad := (disabled_iff ins.opcode).1 h
      unfold Disabled at bad
      omega
  have cond : (ins.opcode == 101 || ins.opcode == 102) = true := by
    simpa only [Bool.or_eq_true, beq_iff_eq] using op
  simp only [advance, Id.run, pure, ite_eq_right (Nat.not_lt_of_ge size),
    ite_eq_right (Nat.not_lt_of_ge cost'), enabled, Bool.false_eq_true, ite_false, cond, ite_true,
    failed, runs_done_iff]

/-- Skipped non-control instructions have no events, but retain their operation charge. -/
theorem advance_skipped_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (size : ins.payloadStop - ins.payloadStart ≤ 520) (cost : (charged s ins).ops ≤ 201)
    (enabled : ¬ Disabled ins.opcode) (normal : ins.opcode ≠ 101 ∧ ins.opcode ≠ 102)
    (control : ins.opcode ≠ 99 ∧ ins.opcode ≠ 100 ∧ ins.opcode ≠ 103 ∧ ins.opcode ≠ 104)
    (skipped : ¬ Reached s) :
    Runs (advance ctx phase program s ins) events result ↔
      events = [] ∧ result = stackBound (.ok (charged s ins)) := by
  have cost' : s.ops + (if ins.opcode > 96 then 1 else 0) ≤ 201 := by simpa [charged] using cost
  have de : disabled ins.opcode = false := by cases h : disabled ins.opcode <;> simp_all [disabled_iff]
  have active : s.branches.all id = false := by
    cases h : s.branches.all id with
    | false => rfl
    | true => exact False.elim (skipped ((reached_iff s).1 h))
  simp only [advance, Id.run, pure, ite_eq_right (Nat.not_lt_of_ge size),
    ite_eq_right (Nat.not_lt_of_ge cost'), de, Bool.false_eq_true, ite_false,
    Bool.or_eq_true, beq_iff_eq, normal.1, normal.2, control.1, control.2.1, control.2.2.1,
    control.2.2.2, or_self, active, Bool.not_false, ite_true]
  simpa only [charged] using checked_iff (charged s ins) events result

theorem advance_push_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (size : ins.payloadStop - ins.payloadStart ≤ 520) (cost : (charged s ins).ops ≤ 201)
    (op : ins.opcode ≤ 78) (active : Reached s) :
    Runs (advance ctx phase program s ins) events result ↔
      events = [] ∧ result = stackBound (.ok { charged s ins with
        stack := program.extract ins.payloadStart ins.payloadStop :: s.stack }) := by
  have cost' : s.ops + (if ins.opcode > 96 then 1 else 0) ≤ 201 := by simpa [charged] using cost
  have enabled : disabled ins.opcode = false := by
    cases h : disabled ins.opcode with
    | false => rfl
    | true =>
      have bad := (disabled_iff ins.opcode).1 h
      unfold Disabled at bad
      omega
  have running : s.branches.all id = true := (reached_iff s).2 active
  have n99 : ins.opcode ≠ 99 := by omega
  have n100 : ins.opcode ≠ 100 := by omega
  have n101 : ins.opcode ≠ 101 := by omega
  have n102 : ins.opcode ≠ 102 := by omega
  have n103 : ins.opcode ≠ 103 := by omega
  have n104 : ins.opcode ≠ 104 := by omega
  simp only [advance, Id.run, pure, ite_eq_right (Nat.not_lt_of_ge size),
    ite_eq_right (Nat.not_lt_of_ge cost'), enabled, Bool.false_eq_true, ite_false,
    Bool.or_eq_true, beq_iff_eq, n99, n100, n101, n102, n103, n104,
    or_self, running, Bool.not_true, op, ite_true]
  simpa only [charged] using checked_iff
    { charged s ins with stack := program.extract ins.payloadStart ins.payloadStop :: s.stack } events result

def localOutcome (s : State) (ins : Instruction) : Except Failure State :=
  match localOp ins.opcode s.stack s.alt with
  | .error e => .error e
  | .ok (stack, alt) => stackBound (.ok { charged s ins with stack := stack, alt := alt })

theorem advance_local_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (size : ins.payloadStop - ins.payloadStart ≤ 520) (cost : (charged s ins).ops ≤ 201)
    (enabled : ¬ Disabled ins.opcode) (op : LocalOpcode ins.opcode) (active : Reached s) :
    Runs (advance ctx phase program s ins) events result ↔
      events = [] ∧ result = localOutcome s ins := by
  have cost' : s.ops + (if ins.opcode > 96 then 1 else 0) ≤ 201 := by simpa [charged] using cost
  have de : disabled ins.opcode = false := by cases h : disabled ins.opcode <;> simp_all [disabled_iff]
  have running : s.branches.all id = true := (reached_iff s).2 active
  have localOpCode : validLocal ins.opcode = true := (local_opcode_iff _).2 op
  have range := op
  unfold LocalOpcode at range
  have n99 : ins.opcode ≠ 99 := by omega
  have n100 : ins.opcode ≠ 100 := by omega
  have n101 : ins.opcode ≠ 101 := by omega
  have n102 : ins.opcode ≠ 102 := by omega
  have n103 : ins.opcode ≠ 103 := by omega
  have n104 : ins.opcode ≠ 104 := by omega
  have n78 : ¬ ins.opcode ≤ 78 := by omega
  have n79 : ins.opcode ≠ 79 := by omega
  have small : ¬ (81 ≤ ins.opcode ∧ ins.opcode ≤ 96) := by omega
  have nop : ¬ ((ins.opcode = 97 ∨ ins.opcode = 176) ∨ 178 ≤ ins.opcode ∧ ins.opcode ≤ 185) := by omega
  have n177 : ins.opcode ≠ 177 := by omega
  have hash : ¬ (166 ≤ ins.opcode ∧ ins.opcode ≤ 170) := by omega
  have sign : ¬ (172 ≤ ins.opcode ∧ ins.opcode ≤ 175) := by omega
  simp only [advance, Id.run, pure, ite_eq_right (Nat.not_lt_of_ge size),
    ite_eq_right (Nat.not_lt_of_ge cost'), de, Bool.false_eq_true, ite_false,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    n99, n100, n101, n102, n103, n104, or_self, running, Bool.not_true, n78, n79,
    small, nop, n177, hash, sign, localOpCode, ite_true]
  cases h : localOp ins.opcode s.stack s.alt with
  | error e => simp [h, localOutcome, failed, runs_done_iff]
  | ok pair =>
    cases pair with
    | mk stack alt =>
      simpa only [h, localOutcome, charged] using
        checked_iff { charged s ins with stack := stack, alt := alt } events result

def ifOutcome (s : State) (ins : Instruction) : Except Failure State :=
  if Reached s then
    match s.stack with
    | [] => .error .conditional
    | x :: rest => stackBound (.ok { charged s ins with stack := rest, branches := (if ins.opcode = 100 then !truth x else truth x) :: s.branches })
  else stackBound (.ok { charged s ins with branches := false :: s.branches })

theorem advance_if_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (size : ins.payloadStop - ins.payloadStart ≤ 520) (cost : (charged s ins).ops ≤ 201)
    (op : ins.opcode = 99 ∨ ins.opcode = 100) :
    Runs (advance ctx phase program s ins) events result ↔
      events = [] ∧ result = ifOutcome s ins := by
  have cost' : s.ops + (if ins.opcode > 96 then 1 else 0) ≤ 201 := by simpa [charged] using cost
  have enabled : disabled ins.opcode = false := by
    cases h : disabled ins.opcode with
    | false => rfl
    | true =>
      have bad := (disabled_iff ins.opcode).1 h
      unfold Disabled at bad
      omega
  have invalid : (ins.opcode == 101 || ins.opcode == 102) = false := by
    have a : ins.opcode ≠ 101 := by omega
    have b : ins.opcode ≠ 102 := by omega
    simp [a, b]
  have branch : (ins.opcode == 99 || ins.opcode == 100) = true := by
    simpa only [Bool.or_eq_true, beq_iff_eq] using op
  simp only [advance, Id.run, pure, ite_eq_right (Nat.not_lt_of_ge size),
    ite_eq_right (Nat.not_lt_of_ge cost'), enabled, Bool.false_eq_true, ite_false, invalid,
    branch, ite_true]
  by_cases active : Reached s
  · have running : s.branches.all id = true := (reached_iff s).2 active
    simp only [running, ite_true, ifOutcome, active]
    cases hs : s.stack with
    | nil => simp [hs, failed, runs_done_iff]
    | cons x rest =>
      simp only [hs]
      simpa only [charged, beq_iff_eq] using checked_iff
        { charged s ins with stack := rest, branches := (if ins.opcode = 100 then !truth x else truth x) :: s.branches } events result
  · have running : s.branches.all id = false := by
      cases h : s.branches.all id with
      | false => rfl
      | true => exact False.elim (active ((reached_iff s).1 h))
    simp only [running, Bool.false_eq_true, ite_false, ifOutcome, active]
    simpa only [charged] using checked_iff { charged s ins with branches := false :: s.branches } events result

def endOutcome (s : State) (ins : Instruction) : Except Failure State :=
  match s.branches with
  | [] => .error .conditional
  | b :: rest => stackBound (.ok { charged s ins with
      branches := (if ins.opcode = 103 then (!b) :: rest else rest) })

theorem advance_end_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (size : ins.payloadStop - ins.payloadStart ≤ 520) (cost : (charged s ins).ops ≤ 201)
    (op : ins.opcode = 103 ∨ ins.opcode = 104) :
    Runs (advance ctx phase program s ins) events result ↔
      events = [] ∧ result = endOutcome s ins := by
  have cost' : s.ops + (if ins.opcode > 96 then 1 else 0) ≤ 201 := by simpa [charged] using cost
  have enabled : disabled ins.opcode = false := by
    cases h : disabled ins.opcode with
    | false => rfl
    | true =>
      have bad := (disabled_iff ins.opcode).1 h
      unfold Disabled at bad
      omega
  have n99 : ins.opcode ≠ 99 := by omega
  have n100 : ins.opcode ≠ 100 := by omega
  have n101 : ins.opcode ≠ 101 := by omega
  have n102 : ins.opcode ≠ 102 := by omega
  simp only [advance, Id.run, pure, ite_eq_right (Nat.not_lt_of_ge size),
    ite_eq_right (Nat.not_lt_of_ge cost'), enabled, Bool.false_eq_true, ite_false,
    Bool.or_eq_true, beq_iff_eq, n99, n100, n101, n102, or_self]
  cases hs : s.branches with
  | nil =>
    rcases op with h | h <;> simp [h, hs, endOutcome, failed, runs_done_iff]
  | cons b rest =>
    rcases op with h | h
    · simpa [h, hs, endOutcome, charged] using
        checked_iff { charged s ins with branches := (!b) :: rest } events result
    · simpa [h, hs, endOutcome, charged] using
        checked_iff { charged s ins with branches := rest } events result

def PlainOpcode (op : Nat) : Prop :=
  op = 79 ∨ 81 ≤ op ∧ op ≤ 96 ∨ op = 97 ∨ op = 176 ∨
    178 ≤ op ∧ op ≤ 185 ∨ op = 80 ∨ op = 98 ∨ op = 137 ∨ op = 138 ∨ 186 ≤ op

def plainOutcome (s : State) (ins : Instruction) : Except Failure State :=
  if ins.opcode = 79 then
    stackBound (.ok { charged s ins with stack := encodeNumber (-1) :: s.stack })
  else if 81 ≤ ins.opcode ∧ ins.opcode ≤ 96 then
    stackBound (.ok { charged s ins with stack := encodeNumber (Int.ofNat (ins.opcode - 80)) :: s.stack })
  else if ins.opcode = 97 ∨ ins.opcode = 176 ∨ 178 ≤ ins.opcode ∧ ins.opcode ≤ 185 then
    stackBound (.ok (charged s ins))
  else .error .invalid

theorem advance_plain_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (size : ins.payloadStop - ins.payloadStart ≤ 520) (cost : (charged s ins).ops ≤ 201)
    (enabled : ¬ Disabled ins.opcode) (op : PlainOpcode ins.opcode) (active : Reached s) :
    Runs (advance ctx phase program s ins) events result ↔
      events = [] ∧ result = plainOutcome s ins := by
  have cost' : s.ops + (if ins.opcode > 96 then 1 else 0) ≤ 201 := by simpa [charged] using cost
  have de : disabled ins.opcode = false := by cases h : disabled ins.opcode <;> simp_all [disabled_iff]
  have running : s.branches.all id = true := (reached_iff s).2 active
  have range := op
  unfold PlainOpcode at range
  have n99 : ins.opcode ≠ 99 := by omega
  have n100 : ins.opcode ≠ 100 := by omega
  have n101 : ins.opcode ≠ 101 := by omega
  have n102 : ins.opcode ≠ 102 := by omega
  have n103 : ins.opcode ≠ 103 := by omega
  have n104 : ins.opcode ≠ 104 := by omega
  have n78 : ¬ ins.opcode ≤ 78 := by omega
  have n177 : ins.opcode ≠ 177 := by omega
  have hash : ¬ (166 ≤ ins.opcode ∧ ins.opcode ≤ 170) := by omega
  have sign : ¬ (172 ≤ ins.opcode ∧ ins.opcode ≤ 175) := by omega
  have nlocal : validLocal ins.opcode = false := by
    cases h : validLocal ins.opcode with
    | false => rfl
    | true =>
      have bad := (local_opcode_iff _).1 h
      unfold LocalOpcode at bad
      omega
  simp only [advance, Id.run, pure, ite_eq_right (Nat.not_lt_of_ge size),
    ite_eq_right (Nat.not_lt_of_ge cost'), de, Bool.false_eq_true, ite_false,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    n99, n100, n101, n102, n103, n104, or_self, running, Bool.not_true, n78,
    n177, hash, sign, nlocal]
  by_cases negative : ins.opcode = 79
  · simp only [negative, ite_true, plainOutcome]
    simpa [charged, negative] using checked_iff
      { charged s ins with stack := encodeNumber (-1) :: s.stack } events result
  · simp only [negative, ite_false, plainOutcome]
    by_cases small : 81 ≤ ins.opcode ∧ ins.opcode ≤ 96
    · simp only [small, and_self, ite_true]
      simpa only [charged] using checked_iff
        { charged s ins with stack := encodeNumber (Int.ofNat (ins.opcode - 80)) :: s.stack } events result
    · simp only [small, ite_false]
      by_cases nop : ins.opcode = 97 ∨ ins.opcode = 176 ∨ 178 ≤ ins.opcode ∧ ins.opcode ≤ 185
      · have nop' : (ins.opcode = 97 ∨ ins.opcode = 176) ∨ 178 ≤ ins.opcode ∧ ins.opcode ≤ 185 := by
          simpa [or_assoc] using nop
        simp only [nop, nop', ite_true]
        simpa only [charged] using checked_iff (charged s ins) events result
      · have nop' : ¬ ((ins.opcode = 97 ∨ ins.opcode = 176) ∨ 178 ≤ ins.opcode ∧ ins.opcode ≤ 185) := by
          simpa [or_assoc] using nop
        simp only [nop, nop', ite_false, failed, runs_done_iff]

theorem pushOnly_iff (program : ByteArray) : pushOnly program = true ↔ PushOnly program := by
  constructor
  · intro h
    unfold pushOnly at h
    cases hs : Script.scanExact program with
    | none => simp [hs] at h
    | some items =>
      simp only [hs, List.all_eq_true] at h
      have actual := Script.scan_spec program
      unfold Script.ScanSpec at actual
      unfold Script.scanExact at hs
      dsimp only at hs
      split at hs
      · rename_i complete
        have same : (Script.scan program).instructions = items := by
          simpa using hs
        have stop := Script.ScanFrom.complete_stop actual complete
        exact ⟨items, by simpa [same, stop, complete] using actual, by simpa using h⟩
      · contradiction
  · rintro ⟨items, trace, all⟩
    have hs := Script.scanExact_complete program items trace
    simpa [pushOnly, hs, List.all_eq_true] using all

theorem instructionRun_pc {ctx : Context} {phase : Phase} {program : ByteArray}
    {s : State} {ins : Instruction} {events : List Event} {next : State}
    (step : InstructionRun ctx phase program s ins events (.ok next)) : next.pc = ins.stop := by
  generalize eq : (Except.ok next : Except Failure State) = outcome at step
  cases step with
  | element | cost | disabled | invalidConditional => simp_all
  | effect _ _ _ _ effect =>
    rename_i r _ _ _ _
    cases r with
    | error e => simp [stackBound] at eq
    | ok state =>
      simp only [stackBound] at eq
      split at eq <;> simp_all
      cases effect <;> simp_all [charged]

/-- Phase soundness reduces to soundness of one independently framed instruction. -/
theorem phaseLoop_sound_of_instruction
    (instructionSound : ∀ ctx phase program s ins events result,
      Runs (advance ctx phase program s ins) events result →
        InstructionRun ctx phase program s ins events result)
    (ctx : Context) (phase : Phase) (program : ByteArray) (fuel : Nat)
    (s : State) (events : List Event) (result : Except Failure Stack)
    (position : s.pc ≤ program.size) (enough : program.size ≤ s.pc + fuel)
    (run : Runs (phaseLoop ctx phase program fuel s) events result) :
    PhaseRun ctx phase program s events result := by
  induction fuel generalizing s events result with
  | zero =>
    have atEnd : s.pc = program.size := by omega
    simp only [phaseLoop, atEnd, beq_self_eq_true, ite_true] at run
    by_cases balanced : s.branches = []
    · simp [balanced, done] at run
      cases run
      exact .done atEnd balanced
    · have nonempty : s.branches.isEmpty = false := by simpa using balanced
      simp only [nonempty, Bool.false_eq_true, ite_false, failed] at run
      cases run
      exact .unbalanced atEnd balanced
  | succ fuel ih =>
    by_cases atEnd : s.pc = program.size
    · simp only [phaseLoop, atEnd, beq_self_eq_true, ite_true] at run
      by_cases balanced : s.branches = []
      · simp [balanced, done] at run
        cases run
        exact .done atEnd balanced
      · have nonempty : s.branches.isEmpty = false := by simpa using balanced
        simp only [nonempty, Bool.false_eq_true, ite_false, failed] at run
        cases run
        exact .unbalanced atEnd balanced
    · have notEnd : (s.pc == program.size) = false := by simp [atEnd]
      simp only [phaseLoop, notEnd, Bool.false_eq_true, ite_false] at run
      cases hframe : Script.step program s.pc with
      | none =>
        simp only [hframe, failed] at run
        cases run
        exact .malformed atEnd (by
          rintro ⟨ins, frame⟩
          have := (Script.step_spec program s.pc ins).2 frame
          simp [hframe] at this)
      | some ins =>
        simp only [hframe] at run
        have frame : InstructionSpec program s.pc ins := (Script.step_spec _ _ _).1 hframe
        have progress := Script.instruction_progress frame
        rcases (Runs_bind_iff _ _ _ _).1 run with ⟨e, step, rfl⟩ |
            ⟨next, first, rest, rfl, step, tail⟩
        · exact .failure frame (instructionSound _ _ _ _ _ _ _ step)
        · have stepSpec := instructionSound _ _ _ _ _ _ _ step
          have pcNext := instructionRun_pc stepSpec
          apply PhaseRun.next frame stepSpec
          apply ih next rest result (by omega) (by omega) tail

/-- The same byte-progress bound suffices to realize every relational phase. -/
theorem phaseLoop_complete_of_instruction
    (instructionComplete : ∀ ctx phase program s ins events result,
      InstructionRun ctx phase program s ins events result →
        Runs (advance ctx phase program s ins) events result)
    {ctx : Context} {phase : Phase} {program : ByteArray} {s : State}
    {events : List Event} {result : Except Failure Stack}
    (evaluation : PhaseRun ctx phase program s events result) :
    ∀ fuel, s.pc ≤ program.size → program.size ≤ s.pc + fuel →
      Runs (phaseLoop ctx phase program fuel s) events result := by
  induction evaluation with
  | done atEnd balanced =>
    intro fuel _ _
    cases fuel <;> simp [phaseLoop, atEnd, balanced, done, Runs.done]
  | @unbalanced current atEnd unbalanced =>
    intro fuel _ _
    have nonempty : current.branches.isEmpty = false := by simpa using unbalanced
    cases fuel <;> simp [phaseLoop, atEnd, nonempty, failed, Runs.done]
  | @malformed current notEnd noFrame =>
    intro fuel pos enough
    have nonzero : fuel ≠ 0 := by omega
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      have missing : Script.step program current.pc = none := by
        cases h : Script.step program current.pc with
        | none => rfl
        | some ins => exact False.elim (noFrame ⟨ins, (Script.step_spec _ _ _).1 h⟩)
      simp [phaseLoop, notEnd, missing, failed, Runs.done]
  | @failure ins current events e frame step =>
    intro fuel pos enough
    have progress := Script.instruction_progress frame
    have notEnd : current.pc ≠ program.size := by omega
    have nonzero : fuel ≠ 0 := by omega
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      have hframe := (Script.step_spec _ _ _).2 frame
      simp only [phaseLoop, notEnd, beq_iff_eq, ite_false, hframe]
      apply (Runs_bind_iff _ _ _ _).2
      exact Or.inl ⟨_, instructionComplete _ _ _ _ _ _ _ step, rfl⟩
  | @next ins current first next rest result frame step tail ih =>
    intro fuel pos enough
    have progress := Script.instruction_progress frame
    have pcNext := instructionRun_pc step
    have notEnd : current.pc ≠ program.size := by omega
    have nonzero : fuel ≠ 0 := by omega
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      have hframe := (Script.step_spec _ _ _).2 frame
      simp only [phaseLoop, notEnd, beq_iff_eq, ite_false, hframe]
      apply (Runs_bind_iff _ _ _ _).2
      exact Or.inr ⟨_, _, _, rfl, instructionComplete _ _ _ _ _ _ _ step,
        ih fuel (by omega) (by omega)⟩

theorem runPhase_iff_of_instruction
    (instructionIff : ∀ ctx phase program s ins events result,
      Runs (advance ctx phase program s ins) events result ↔
        InstructionRun ctx phase program s ins events result)
    (ctx : Context) (phase : Phase) (program : ByteArray) (stack : Stack)
    (events : List Event) (result : Except Failure Stack) :
    Runs (runPhase ctx phase program stack) events result ↔
      ProgramRun ctx phase program stack events result := by
  unfold runPhase
  by_cases large : program.size > 10000
  · simp only [large, ite_true, failed]
    constructor
    · intro h
      cases h
      exact .oversized large
    · intro h
      cases h with
      | oversized => exact .done
      | run size _ => omega
  · have size : program.size ≤ 10000 := by omega
    simp only [large, ite_false]
    constructor
    · intro h
      apply ProgramRun.run size
      exact phaseLoop_sound_of_instruction
        (fun ctx phase program s ins events result => (instructionIff ctx phase program s ins events result).1)
        ctx phase program program.size { stack := stack } events result (by simp) (by simp) h
    · intro h
      cases h with
      | oversized => omega
      | run _ eval =>
        exact phaseLoop_complete_of_instruction
          (fun ctx phase program s ins events result => (instructionIff ctx phase program s ins events result).2)
          eval program.size (by simp) (by simp)

private theorem topTrue_iff (stack : Stack) : topTrue stack = true ↔ StackTrue stack := by
  cases stack <;> simp [topTrue, StackTrue]

private theorem topFalse_iff (stack : Stack) : topTrue stack = false ↔ ¬ StackTrue stack := by
  rw [← topTrue_iff]
  cases topTrue stack <;> simp

/-- Phase composition, conditional only on the remaining instruction refinement. -/
theorem execute_sound_of_instruction
    (instructionIff : ∀ ctx phase program s ins events result,
      Runs (advance ctx phase program s ins) events result ↔
        InstructionRun ctx phase program s ins events result)
    (ctx : Context) (unlock lock : ByteArray) (events : List Event)
    (result : Except Failure Unit) (run : Runs (execute ctx unlock lock) events result) :
    Evaluation ctx unlock lock events result := by
  unfold execute at run
  rcases (Runs_bind_iff _ _ _ _).1 run with ⟨e, unlocking, rfl⟩ |
    ⟨saved, first, rest, rfl, unlocking, continuation⟩
  · exact .unlockFailure ((runPhase_iff_of_instruction instructionIff _ _ _ _ _ _).1 unlocking)
  · have unlocking := (runPhase_iff_of_instruction instructionIff _ _ _ _ _ _).1 unlocking
    rcases (Runs_bind_iff _ _ _ _).1 continuation with ⟨e, locking, rfl⟩ |
      ⟨outer, second, third, rfl, locking, after⟩
    · exact .lockFailure unlocking ((runPhase_iff_of_instruction instructionIff _ _ _ _ _ _).1 locking)
    · have locking := (runPhase_iff_of_instruction instructionIff _ _ _ _ _ _).1 locking
      by_cases good : StackTrue outer
      · have top : topTrue outer = true := (topTrue_iff outer).2 good
        by_cases p2sh : IsP2SH lock
        · by_cases pushes : PushOnly unlock
          · have hp : pushOnly unlock = true := (pushOnly_iff unlock).2 pushes
            simp only [top, Bool.not_true, Bool.false_eq_true, ite_false, p2sh, ite_true,
              hp] at after
            cases saved with
            | nil =>
              simp only [failed] at after
              cases after
              simpa [List.append_assoc] using (Evaluation.savedEmpty unlocking locking good p2sh pushes)
            | cons redeem saved =>
              rcases (Runs_bind_iff _ _ _ _).1 after with ⟨e, redeeming, rfl⟩ |
                ⟨final, before, last, rfl, redeeming, finish⟩
              · have redeeming := (runPhase_iff_of_instruction instructionIff _ _ _ _ _ _).1 redeeming
                simpa [List.append_assoc] using (Evaluation.redeemFailure unlocking locking good p2sh pushes redeeming)
              · have redeeming := (runPhase_iff_of_instruction instructionIff _ _ _ _ _ _).1 redeeming
                by_cases finalGood : StackTrue final
                · have hf := (topTrue_iff final).2 finalGood
                  simp only [hf, ite_true, done] at finish
                  cases finish
                  simpa [List.append_assoc] using (Evaluation.redeemSuccess unlocking locking good p2sh pushes redeeming finalGood)
                · have hf : topTrue final = false := by
                    cases h : topTrue final <;> simp_all [topTrue_iff]
                  simp only [hf, Bool.false_eq_true, ite_false, failed] at finish
                  cases finish
                  simpa [List.append_assoc] using (Evaluation.redeemFalse unlocking locking good p2sh pushes redeeming finalGood)
          · have hp : pushOnly unlock = false := by
              cases h : pushOnly unlock <;> simp_all [pushOnly_iff]
            simp only [top, Bool.not_true, Bool.false_eq_true, ite_false, p2sh, ite_true, hp,
              Bool.not_false, failed] at after
            cases after
            simpa [List.append_assoc] using (Evaluation.pushOnlyFailure unlocking locking good p2sh pushes)
        · simp only [top, Bool.not_true, Bool.false_eq_true, ite_false, p2sh, done] at after
          cases after
          simpa [List.append_assoc] using (Evaluation.ordinary unlocking locking good p2sh)
      · have top : topTrue outer = false := by
          cases h : topTrue outer <;> simp_all [topTrue_iff]
        simp only [top, Bool.not_false, ite_true, failed] at after
        cases after
        simpa [List.append_assoc] using (Evaluation.outerFalse unlocking locking good)

theorem execute_complete_of_instruction
    (instructionIff : ∀ ctx phase program s ins events result,
      Runs (advance ctx phase program s ins) events result ↔
        InstructionRun ctx phase program s ins events result)
    {ctx : Context} {unlock lock : ByteArray} {events : List Event}
    {result : Except Failure Unit} (evaluation : Evaluation ctx unlock lock events result) :
    Runs (execute ctx unlock lock) events result := by
  have phaseRun := fun ctx phase program stack events result =>
    (runPhase_iff_of_instruction instructionIff ctx phase program stack events result).2
  unfold execute
  cases evaluation with
  | unlockFailure unlocking =>
    apply (Runs_bind_iff _ _ _ _).2
    exact Or.inl ⟨_, phaseRun _ _ _ _ _ _ unlocking, rfl⟩
  | lockFailure unlocking locking =>
    apply (Runs_bind_iff _ _ _ _).2
    refine Or.inr ⟨_, _, _, rfl, phaseRun _ _ _ _ _ _ unlocking, ?_⟩
    apply (Runs_bind_iff _ _ _ _).2
    exact Or.inl ⟨_, phaseRun _ _ _ _ _ _ locking, rfl⟩
  | outerFalse unlocking locking falseTop =>
    apply (Runs_bind_iff _ _ _ _).2
    refine Or.inr ⟨_, _, _, rfl, phaseRun _ _ _ _ _ _ unlocking, ?_⟩
    apply (Runs_bind_iff _ _ _ _).2
    refine Or.inr ⟨_, _, [], by simp, phaseRun _ _ _ _ _ _ locking, ?_⟩
    have top := (topFalse_iff _).2 falseTop
    simp [top, failed, Runs.done]
  | ordinary unlocking locking trueTop ordinary =>
    apply (Runs_bind_iff _ _ _ _).2
    refine Or.inr ⟨_, _, _, rfl, phaseRun _ _ _ _ _ _ unlocking, ?_⟩
    apply (Runs_bind_iff _ _ _ _).2
    refine Or.inr ⟨_, _, [], by simp, phaseRun _ _ _ _ _ _ locking, ?_⟩
    have top := (topTrue_iff _).2 trueTop
    simp [top, ordinary, done, Runs.done]
  | pushOnlyFailure unlocking locking trueTop p2sh bad =>
    apply (Runs_bind_iff _ _ _ _).2
    refine Or.inr ⟨_, _, _, rfl, phaseRun _ _ _ _ _ _ unlocking, ?_⟩
    apply (Runs_bind_iff _ _ _ _).2
    refine Or.inr ⟨_, _, [], by simp, phaseRun _ _ _ _ _ _ locking, ?_⟩
    have top := (topTrue_iff _).2 trueTop
    have hp : pushOnly unlock = false := by cases h : pushOnly unlock <;> simp_all [pushOnly_iff]
    simp [top, p2sh, hp, failed, Runs.done]
  | savedEmpty unlocking locking trueTop p2sh pushes =>
    apply (Runs_bind_iff _ _ _ _).2
    refine Or.inr ⟨_, _, _, rfl, phaseRun _ _ _ _ _ _ unlocking, ?_⟩
    apply (Runs_bind_iff _ _ _ _).2
    refine Or.inr ⟨_, _, [], by simp, phaseRun _ _ _ _ _ _ locking, ?_⟩
    have top := (topTrue_iff _).2 trueTop
    have hp := (pushOnly_iff unlock).2 pushes
    simp [top, p2sh, hp, failed, Runs.done]
  | redeemFailure unlocking locking trueTop p2sh pushes redeeming =>
    simp only [List.append_assoc]
    apply (Runs_bind_iff _ _ _ _).2
    refine Or.inr ⟨_, _, _, rfl, phaseRun _ _ _ _ _ _ unlocking, ?_⟩
    apply (Runs_bind_iff _ _ _ _).2
    refine Or.inr ⟨_, _, _, rfl, phaseRun _ _ _ _ _ _ locking, ?_⟩
    have top := (topTrue_iff _).2 trueTop
    have hp := (pushOnly_iff unlock).2 pushes
    simp only [top, Bool.not_true, Bool.false_eq_true, ite_false, p2sh, ite_true, hp]
    apply (Runs_bind_iff _ _ _ _).2
    exact Or.inl ⟨_, phaseRun _ _ _ _ _ _ redeeming, rfl⟩
  | redeemFalse unlocking locking trueTop p2sh pushes redeeming falseTop =>
    simp only [List.append_assoc]
    apply (Runs_bind_iff _ _ _ _).2
    refine Or.inr ⟨_, _, _, rfl, phaseRun _ _ _ _ _ _ unlocking, ?_⟩
    apply (Runs_bind_iff _ _ _ _).2
    refine Or.inr ⟨_, _, _, rfl, phaseRun _ _ _ _ _ _ locking, ?_⟩
    have top := (topTrue_iff _).2 trueTop
    have hp := (pushOnly_iff unlock).2 pushes
    simp only [top, Bool.not_true, Bool.false_eq_true, ite_false, p2sh, ite_true, hp]
    apply (Runs_bind_iff _ _ _ _).2
    refine Or.inr ⟨_, _, [], by simp, phaseRun _ _ _ _ _ _ redeeming, ?_⟩
    have final := (topFalse_iff _).2 falseTop
    simp [final, failed, Runs.done]
  | redeemSuccess unlocking locking trueTop p2sh pushes redeeming finalTrue =>
    simp only [List.append_assoc]
    apply (Runs_bind_iff _ _ _ _).2
    refine Or.inr ⟨_, _, _, rfl, phaseRun _ _ _ _ _ _ unlocking, ?_⟩
    apply (Runs_bind_iff _ _ _ _).2
    refine Or.inr ⟨_, _, _, rfl, phaseRun _ _ _ _ _ _ locking, ?_⟩
    have top := (topTrue_iff _).2 trueTop
    have hp := (pushOnly_iff unlock).2 pushes
    simp only [top, Bool.not_true, Bool.false_eq_true, ite_false, p2sh, ite_true, hp]
    apply (Runs_bind_iff _ _ _ _).2
    refine Or.inr ⟨_, _, [], by simp, phaseRun _ _ _ _ _ _ redeeming, ?_⟩
    have final := (topTrue_iff _).2 finalTrue
    simp [final, done, Runs.done]

theorem execute_iff_of_instruction
    (instructionIff : ∀ ctx phase program s ins events result,
      Runs (advance ctx phase program s ins) events result ↔
        InstructionRun ctx phase program s ins events result)
    (ctx : Context) (unlock lock : ByteArray) (events : List Event)
    (result : Except Failure Unit) :
    Runs (execute ctx unlock lock) events result ↔ Evaluation ctx unlock lock events result :=
  ⟨execute_sound_of_instruction instructionIff ctx unlock lock events result,
    execute_complete_of_instruction instructionIff⟩

end Zcash.Pools.Transparent.Script.VM
