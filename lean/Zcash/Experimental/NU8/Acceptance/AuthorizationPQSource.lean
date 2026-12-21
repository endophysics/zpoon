module

public import Zcash.Experimental.NU8.Authorization.PQ.ReplayProofs
public import Zcash.Pools.Transparent.Script.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.AuthorizationProgress
open Zcash.Experimental.NU8.Authorization
open Zcash.Pools.Transparent.Script

/-- Original push grammar and resource bounds, independent of the PQ parser. -/
structure PQOpeningFor (script commitment : ByteArray) (input : PQ.VM.Input)
    (instructions : List Instruction) : Prop where
  framing : ScanFrom script 0 instructions script.size true
  bytes : script.size ≤ 174080
  count : 1 ≤ instructions.length ∧ instructions.length ≤ 1000
  pushes : input.arguments ++ [input.body] = instructions.map
    (fun ins => ⟨ins, PQ.VM.pushData script ins⟩)
  pushOnly : ∀ ins ∈ instructions, ins.opcode ≤ 79 ∨ 81 ≤ ins.opcode ∧ ins.opcode ≤ 96
  minimal : ∀ ins ∈ instructions, PQ.VM.minimalPush ins.opcode (PQ.VM.pushData script ins) = true
  arguments : ∀ p ∈ input.arguments, p.data.size ≤ 7812
  body : input.body.data.size ≤ 10000
  commitment : PQ.VM.bodyCommitment input.body.data = commitment

def PQOpening (script commitment : ByteArray) (input : PQ.VM.Input) : Prop :=
  ∃ instructions, PQOpeningFor script commitment input instructions

private theorem scan_run {s pos xs stop flag} (trace : ScanFrom s pos xs stop flag)
    (ended : stop = s.size) (complete : flag = true)
    (fuel : Nat) (enough : xs.length ≤ fuel) (rev : List Instruction) :
    scanFrom s fuel pos rev = ⟨rev.reverse ++ xs, s.size, true⟩ := by
  induction trace generalizing fuel rev with
  | exhausted eq =>
    cases fuel with
    | zero => simp [scanFrom, eq]
    | succ fuel => simp [scanFrom, eq, step]
  | malformed => contradiction
  | @next pos ins rest stop completeFlag frame tail ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have hit := (step_spec s _ _).mpr frame
      have run := ih ended complete fuel (by simpa using enough) (ins :: rev)
      simpa [scanFrom, hit, List.reverse_cons, List.append_assoc] using run

private theorem pushes_run (script : ByteArray) (instructions : List Instruction)
    (only : ∀ ins ∈ instructions, ins.opcode ≤ 79 ∨ 81 ≤ ins.opcode ∧ ins.opcode ≤ 96)
    (minimal : ∀ ins ∈ instructions, PQ.VM.minimalPush ins.opcode (PQ.VM.pushData script ins) = true) :
    PQ.VM.readPushes script instructions = .ok (instructions.map (fun ins => ⟨ins, PQ.VM.pushData script ins⟩)) := by
  induction instructions with
  | nil => rfl
  | cons ins rest ih =>
    have head := only ins (by simp)
    have hm := minimal ins (by simp)
    have tail := ih (fun x mem => only x (by simp [mem])) (fun x mem => minimal x (by simp [mem]))
    have allowed : (ins.opcode ≤ 79 || (81 ≤ ins.opcode && ins.opcode ≤ 96)) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact head
    simp [PQ.VM.readPushes, allowed, hm, tail]

theorem pq_open_complete {script commitment input} (h : PQOpening script commitment input) :
    PQ.VM.parse script commitment = .ok input := by
  obtain ⟨instructions, h⟩ := h
  have run := scan_run h.framing rfl rfl 1001 (by have := h.count; omega) []
  have bounded : scanBounded script 174080 1001 = .ok ⟨instructions, script.size, true⟩ := by
    simp [scanBounded, Nat.not_lt_of_ge h.bytes, run]
  have pushes := pushes_run script instructions h.pushOnly h.minimal
  have args : input.arguments.any (fun p => p.data.size > 7812) = false := by
    apply List.any_eq_false.mpr
    intro p member
    simp [Nat.not_lt_of_ge (h.arguments p member)]
  have nonempty : instructions.isEmpty = false := by
    apply List.isEmpty_eq_false_iff.mpr
    exact List.length_pos_iff.mp (by have := h.count; omega)
  have size : ¬ instructions.length > 1000 := by have := h.count; omega
  simp [PQ.VM.parse, PQ.VM.parseUnchecked, Nat.not_lt_of_ge h.bytes, bounded,
    PQ.VM.parseScan, nonempty, size, pushes, ← h.pushes, PQ.VM.assemble,
    args, Nat.not_lt_of_ge h.body, h.commitment]

/-- Per-input source opening and program events; replies remain separately
associated to their reached primitive calls. -/
def PQRecordSource (s : PQ.Session) (r : PQ.Record) : Prop :=
  ∃ opened count, PQOpening r.input.script r.input.commitment opened ∧
    r.body = some opened.body.data ∧
    (∀ c ∈ r.calls, c.header = PQ.header s r.input opened.body.data) ∧
    PQ.VM.Runs (PQ.program r.input opened) r.events (.ok count)

theorem PQRecordSource.execution_complete {s r} (h : PQRecordSource s r) : PQ.Execution s r := by
  obtain ⟨opened, count, opening, body, calls, execution⟩ := h
  exact ⟨opened, count, pq_open_complete opening, body, calls, execution⟩

end Zcash.Experimental.NU8.Acceptance.AuthorizationProgress
