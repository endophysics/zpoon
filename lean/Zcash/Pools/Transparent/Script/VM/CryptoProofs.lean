module

public import Zcash.Pools.Transparent.Script.VM.CoreProofs

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

private def crypto (ctx : Context) (phase : Phase) (program : ByteArray) (s : State)
    (ins : Instruction) : Plan State :=
  let site : Site := ⟨phase, program, ins.start, ins.opcode, s.ordinal⟩
  let next := charged s ins
  if ins.opcode ≤ 170 then
    match s.stack with
    | [] => failed .underflow
    | x :: rest => .hash site (DigestAlgorithm ins.opcode) x (fun out =>
        checked { next with stack := out :: rest })
  else
    (signing ctx site next.ops s.stack).bind (fun (n, stack) => checked { next with ops := n, stack := stack })

private theorem dispatch (ctx : Context) (phase : Phase) (program : ByteArray) (s : State)
    (ins : Instruction) (size : ins.payloadStop - ins.payloadStart ≤ 520)
    (cost : (charged s ins).ops ≤ 201) (active : Reached s)
    (range : 166 ≤ ins.opcode ∧ ins.opcode ≤ 170 ∨ 172 ≤ ins.opcode ∧ ins.opcode ≤ 175) :
    advance ctx phase program s ins = crypto ctx phase program s ins := by
  have cost' : s.ops + (if ins.opcode > 96 then 1 else 0) ≤ 201 := cost
  have de : disabled ins.opcode ≠ true := by
    intro hit
    simp only [disabled, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hit
    omega
  have running : s.branches.all id = true := by simpa [List.all_eq_true, Reached] using active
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
  simp only [advance, Id.run, pure, ite_eq_right (Nat.not_lt_of_ge size),
    ite_eq_right (Nat.not_lt_of_ge cost'), de, Bool.false_eq_true, ite_false,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    n99, n100, n101, n102, n103, n104, or_self, running, Bool.not_true, n78, n79,
    small, nop, n177, crypto, charged]
  rcases range with h | h
  · have algorithm : hashAlgorithm ins.opcode = DigestAlgorithm ins.opcode := by
      have cases' : ins.opcode = 166 ∨ ins.opcode = 167 ∨ ins.opcode = 168 ∨
          ins.opcode = 169 ∨ ins.opcode = 170 := by omega
      rcases cases' with eq | eq | eq | eq | eq <;> rw [eq] <;> rfl
    simp only [h.1, h.2, ite_true, and_self, algorithm]
    cases s.stack <;> rfl
  · have off : ¬ ins.opcode ≤ 170 := by omega
    simp only [h.1, h.2, off, and_false, and_self, ite_true, ite_false]

private theorem crypto_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (active : Reached s)
    (range : 166 ≤ ins.opcode ∧ ins.opcode ≤ 170 ∨ 172 ≤ ins.opcode ∧ ins.opcode ≤ 175) :
    Runs (crypto ctx phase program s ins) events result ↔
      ∃ r, InstructionEffect ctx phase program s ins events r ∧ result = stackBound r := by
  constructor
  · intro run
    rcases range with h | h
    · simp only [crypto, h.2, ite_true] at run
      cases stack : s.stack with
      | nil =>
        simp only [stack, failed] at run
        cases run
        exact ⟨_, .hashMissing active h.1 h.2 stack, rfl⟩
      | cons x xs =>
        simp only [stack] at run
        cases run with
        | hash width tail =>
          obtain ⟨rfl, rfl⟩ := (checked_iff ..).mp tail
          exact ⟨_, .hash active h.1 h.2 stack width, rfl⟩
    · have off : ¬ ins.opcode ≤ 170 := by omega
      simp only [crypto, off, ite_false] at run
      rcases (Runs_bind_iff ..).mp run with ⟨e, fail, rfl⟩ | ⟨⟨n, xs⟩, pre, suf, rfl, signed, tail⟩
      · exact ⟨_, .signFailure active h.1 h.2 ((signing_iff ..).mp fail), rfl⟩
      · obtain ⟨rfl, rfl⟩ := (checked_iff ..).mp tail
        rw [List.append_nil]
        exact ⟨_, .signSuccess active h.1 h.2 ((signing_iff ..).mp signed), rfl⟩
  · rintro ⟨r, effect, rfl⟩
    cases effect with
    | hashMissing _ _ hi empty => simp only [crypto, hi, ite_true, empty, failed, stackBound]; exact .done
    | hash _ _ hi stack width =>
      simp only [crypto, hi, ite_true, stack]
      exact .hash width ((checked_iff ..).mpr ⟨rfl, rfl⟩)
    | signFailure _ lo _ fail =>
      have off : ¬ ins.opcode ≤ 170 := by omega
      simp only [crypto, off, ite_false]
      exact (Runs_bind_iff ..).mpr (.inl ⟨_, (signing_iff ..).mpr fail, rfl⟩)
    | signSuccess _ lo _ signed =>
      have off : ¬ ins.opcode ≤ 170 := by omega
      simp only [crypto, off, ite_false]
      exact (Runs_bind_iff ..).mpr (.inr ⟨_, _, [], (List.append_nil _).symm,
        (signing_iff ..).mpr signed, (checked_iff ..).mpr ⟨rfl, rfl⟩⟩)
    | skipped inactive _ => exact (inactive active).elim
    | localFailure _ localOpCode _ | localSuccess _ localOpCode _ => unfold LocalOpcode at localOpCode; omega
    | _ => omega

private theorem instruction_crypto_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (active : Reached s)
    (range : 166 ≤ ins.opcode ∧ ins.opcode ≤ 170 ∨ 172 ≤ ins.opcode ∧ ins.opcode ≤ 175) :
    Runs (advance ctx phase program s ins) events result ↔ InstructionRun ctx phase program s ins events result := by
  have enabled : ¬ Disabled ins.opcode := by unfold Disabled; omega
  have normal : ins.opcode ≠ 101 ∧ ins.opcode ≠ 102 := by omega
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
    rw [dispatch _ _ _ _ _ size cost active range] at run
    obtain ⟨_, effect, rfl⟩ := (crypto_iff _ _ _ _ _ _ _ active range).mp run
    exact .effect size cost enabled normal effect
  · intro run
    cases run with
    | element large => exact (advance_element_iff _ _ _ _ _ _ _ large).mpr ⟨rfl, rfl⟩
    | cost size high => exact (advance_cost_iff _ _ _ _ _ _ _ size high).mpr ⟨rfl, rfl⟩
    | disabled _ _ op => exact (enabled op).elim
    | invalidConditional _ _ _ => omega
    | effect size cost _ _ effect =>
      rw [dispatch _ _ _ _ _ size cost active range]
      exact (crypto_iff _ _ _ _ _ _ _ active range).mpr ⟨_, effect, rfl⟩

theorem instruction_hash_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (active : Reached s) (lower : 166 ≤ ins.opcode) (upper : ins.opcode ≤ 170) :
    Runs (advance ctx phase program s ins) events result ↔ InstructionRun ctx phase program s ins events result :=
  instruction_crypto_iff _ _ _ _ _ _ _ active (.inl ⟨lower, upper⟩)

theorem instruction_signing_iff (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) (events : List Event) (result : Except Failure State)
    (active : Reached s) (lower : 172 ≤ ins.opcode) (upper : ins.opcode ≤ 175) :
    Runs (advance ctx phase program s ins) events result ↔ InstructionRun ctx phase program s ins events result :=
  instruction_crypto_iff _ _ _ _ _ _ _ active (.inr ⟨lower, upper⟩)

end Zcash.Pools.Transparent.Script.VM
