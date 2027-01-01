module

public import Zcash.Experimental.NU8.Authorization.PQ.VM
public import Zcash.Pools.Transparent.Script.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.LateTransparent
open Zcash.Experimental.NU8.Authorization
open Zcash.Pools.Transparent.Script

abbrev PQPushOnly (ins : Instruction) : Prop :=
  ins.opcode ≤ 79 ∨ 81 ≤ ins.opcode ∧ ins.opcode ≤ 96

/-- The input payload is already framed. These are consensus opening failures
    on the original byte sequence, before a body or any primitive calls exist. -/
inductive PQOpeningFailure (script : ByteArray) : PQ.VM.Failure → Prop where
  | empty (exhausted : script.size = 0) : PQOpeningFailure script .pushCount
  | nonminimal {before bad after}
      (bytes : script.size ≤ 174080)
      (count : (before ++ bad :: after).length ≤ 1000)
      (framed : ScanFrom script 0 (before ++ bad :: after) script.size true)
      (earlier : ∀ ins ∈ before, PQPushOnly ins ∧
        PQ.VM.minimalPush ins.opcode (PQ.VM.pushData script ins) = true)
      (push : PQPushOnly bad)
      (notMinimal : PQ.VM.minimalPush bad.opcode (PQ.VM.pushData script bad) = false) :
      PQOpeningFailure script .minimal

private theorem scan_complete {script pos instructions} {fuel : Nat} {rev : List Instruction}
    (framed : ScanFrom script pos instructions script.size true)
    (fits : instructions.length ≤ fuel) :
    scanFrom script fuel pos rev = ⟨rev.reverse ++ instructions, script.size, true⟩ := by
  generalize stopEq : script.size = stop at framed
  generalize completeEq : true = complete at framed
  induction framed generalizing fuel rev with
  | exhausted eq => cases fuel <;> simp [scanFrom, eq, step]
  | malformed => contradiction
  | @next pos ins tail stop complete frame _ ih =>
    cases fuel with
    | zero => simp at fits
    | succ fuel =>
      have next := ih (fuel := fuel) (rev := ins :: rev) (by simpa using fits) stopEq completeEq
      simp [scanFrom, (step_spec _ _ _).mpr frame, next, List.reverse_cons, List.append_assoc]

private theorem push_allowed {ins} (h : PQPushOnly ins) :
    (ins.opcode ≤ 79 || (81 ≤ ins.opcode && ins.opcode ≤ 96)) = true := by
  simpa only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private theorem read_nonminimal (script : ByteArray) {before bad after}
    (earlier : ∀ ins ∈ before, PQPushOnly ins ∧
      PQ.VM.minimalPush ins.opcode (PQ.VM.pushData script ins) = true)
    (push : PQPushOnly bad)
    (notMinimal : PQ.VM.minimalPush bad.opcode (PQ.VM.pushData script bad) = false) :
    PQ.VM.readPushes script (before ++ bad :: after) = .error .minimal := by
  induction before with
  | nil => simp [PQ.VM.readPushes, push_allowed push, notMinimal]
  | cons first tail ih =>
    have head := earlier first (by simp)
    have rest := ih fun ins member => earlier ins (by simp [member])
    simp [PQ.VM.readPushes, push_allowed head.1, head.2, rest]

/-- Derive the exact parser result; no transcript can override an invalid
    original opening by providing a different body or a claimed verdict. -/
theorem PQOpeningFailure.parse {script why} (h : PQOpeningFailure script why)
    (commitment : ByteArray) : PQ.VM.parse script commitment = .error why := by
  cases h with
  | empty exhausted =>
    have bounded : scanBounded script 174080 1001 = .ok ⟨[], script.size, true⟩ := by
      simp [scanBounded, scanFrom, step, exhausted]
    simp [PQ.VM.parse, PQ.VM.parseUnchecked, exhausted, bounded, PQ.VM.parseScan]
  | @nonminimal before bad after bytes count framed earlier push notMinimal =>
    have scan := scan_complete (fuel := 1001) (rev := []) framed (by omega)
    have bounded : scanBounded script 174080 1001 =
        .ok ⟨before ++ bad :: after, script.size, true⟩ := by
      simp [scanBounded, Nat.not_lt_of_ge bytes, scan]
    have pushes := read_nonminimal script (after := after) earlier push notMinimal
    have nonempty : (before ++ bad :: after).isEmpty = false := by simp
    have within : ¬ 1000 < before.length + (after.length + 1) := by simpa using Nat.not_lt_of_ge count
    simp [PQ.VM.parse, PQ.VM.parseUnchecked, Nat.not_lt_of_ge bytes, bounded, PQ.VM.parseScan,
      nonempty, within, pushes]

end Zcash.Experimental.NU8.Acceptance.LateTransparent
