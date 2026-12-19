module

public import Zcash.Experimental.NU8.Authorization.PQ.Instruction
public import Zcash.Experimental.NU8.Authorization.PQ.VM
public import Zcash.Pools.Transparent.Script.VM.CoreProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.PQ.VM
open Zcash.Pools.Transparent
open Script (Instruction)
open Script.VM (Stack number encodeNumber)

private instance : LawfulBEq ByteArray where
  eq_of_beq := by
    intro left right equal
    exact ByteArray.ext_iff.mpr (eq_of_beq (show (left.data == right.data) = true from equal))
  rfl := by
    intro bytes
    change (bytes.data == bytes.data) = true
    simp

def asLegacy (s : State) (ordinal : Nat) : Script.VM.State :=
  ⟨s.pc, ordinal, s.ops, s.stack, s.alt, s.branches⟩

/-- Forget only the PQ-specific guards and supply an arbitrary legacy ordinal.
    The remaining stack equation is exactly one successful, event-free legacy
    instruction, including the legacy post-step item bound. No claim is made
    about running that legacy program, its flags, or its other operations. -/
theorem local_preserved {s i xs alt} (allowed : Allowed s i) (step : Local s i xs alt)
    (bounded : Fits { charged s i with stack := xs, alt := alt }) (ctx phase body ordinal) :
    Script.VM.InstructionRun ctx phase body (asLegacy s ordinal) i []
      (.ok (asLegacy { charged s i with stack := xs, alt := alt } (ordinal + 1))) := by
  have legacy : Script.VM.InstructionEffect ctx phase body (asLegacy s ordinal) i []
      (.ok { Script.VM.charged (asLegacy s ordinal) i with stack := xs, alt := alt }) :=
    .localSuccess step.active step.opcode step.equation
  have result := Script.VM.InstructionRun.effect (s := asLegacy s ordinal) allowed.literal allowed.operations
    allowed.enabled allowed.reserved legacy
  have items : xs.length + alt.length ≤ 1000 := bounded.1
  simpa only [Script.VM.stackBound, Script.VM.charged, asLegacy, charged,
    ite_eq_right (Nat.not_lt_of_ge items)] using result

private theorem limited {op xs} (ok : operandLimit op xs = true) :
    ∀ x ∈ limitedItems op xs, x.size ≤ 520 := by
  by_cases roll : op = 122
  · subst op
    cases xs with
    | nil => simp [limitedItems]
    | cons n rest =>
      by_cases zero : number n ≤ 0
      · simp [limitedItems, zero]
      · simpa [limitedItems, operandLimit, zero] using ok
  · simpa [limitedItems, operandLimit, roll, or_assoc] using ok

private theorem operand_rules {op xs}
    (width : ¬ (xs.take (numericOperands op)).any
      (fun x => x.size > (if op == 177 then 5 else 4)) = true)
    (minimal : ¬ (!(xs.take (numericOperands op)).all numericMinimal) = true)
    (size : ¬ (!operandLimit op xs) = true) : Operands op xs := by
  refine ⟨?_, limited (by simpa using size)⟩
  have arity : numericCount op = numericOperands op := by
    simp [numericCount, numericOperands, or_assoc]
  rw [arity]
  intro x mem
  constructor
  · apply Nat.le_of_not_gt
    intro h
    exact width (List.any_eq_true.mpr ⟨x, mem, by simpa using h⟩)
  · have all : (xs.take (numericOperands op)).all numericMinimal = true := by simpa using minimal
    simpa [numericMinimal] using List.all_eq_true.mp all x mem

private def arguments (op : Nat) (xs : Stack) : Option (ByteArray × Stack) :=
  if op == 188 then match xs with
    | n :: signature :: rest => some (signature, n :: rest) | _ => none
  else match xs with | signature :: rest => some (signature, rest) | _ => none

private theorem check_stack {op key sig ok xs tail out}
    (code : 186 ≤ op ∧ op ≤ 188)
    (args : arguments op xs = some (sig, tail))
    (result : finishCheck op ok tail = .ok out) : CheckStack op key sig ok (key :: xs) out := by
  unfold arguments at args
  have cases' : op = 186 ∨ op = 187 ∨ op = 188 := by omega
  rcases cases' with rfl | rfl | rfl
  · cases xs <;> simp at args
    obtain ⟨rfl, rfl⟩ := args
    simp [finishCheck] at result
    subst out
    exact .push rfl
  · cases xs <;> simp at args
    obtain ⟨rfl, rfl⟩ := args
    cases ok <;> simp [finishCheck] at result
    subst out
    exact .verify rfl rfl
  · cases xs with
    | nil => simp at args
    | cons n rest =>
      cases rest <;> simp at args
      obtain ⟨rfl, rfl⟩ := args
      simp only [finishCheck, show (188 == 186) = false from rfl, show (188 == 187) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at result
      split at result
      · contradiction
      next h =>
        cases result
        have guard : n.size ≤ 4 ∧ encodeNumber (number n) = n := by simpa [numericMinimal] using h
        exact .add rfl guard.1 guard.2

/-- Transfer a single successful resumption. Error steps have no such
    resumption. This intermediate relation is used only in the simulation. -/
def Describes (ctx : Context) (limit : Nat) (body : ByteArray) (s : State) (i : Instruction)
    (count : Nat) (step : Step) : Prop :=
  let valid := fun es m t => Allowed s i ∧ Effect ctx limit body s i count es m t
  match step with
  | .done (.error _) => True
  | .done (.ok t) => valid [] count t
  | .hash d x k => ∀ y : ByteArray, y.size = 32 → valid [.hash ⟨i.start, i.opcode, count⟩ d x y] count (k y)
  | .check key sig k => ∀ ok es m t, Answer limit count i key sig ok es m → k ok = .ok t → valid es m t

private theorem check_describes {ctx limit body s i count key xs sig tail}
    (allowed : Allowed s i) (active : Active s) (top : s.stack = key :: xs)
    (code : 186 ≤ i.opcode ∧ i.opcode ≤ 188)
    (args : arguments i.opcode xs = some (sig, tail)) :
    Describes ctx limit body s i count (.check key sig (fun ok =>
      (finishCheck i.opcode ok tail).map fun stack => { charged s i with stack })) := by
  intro yes es m t answered resumed
  cases h : finishCheck i.opcode yes tail with
  | error => simp [h, Except.map] at resumed
  | ok stack =>
    simp [h, Except.map] at resumed
    subst t
    refine ⟨allowed, .check active answered ?_⟩
    rw [top]
    exact check_stack code args h

private theorem choose_step {ctx limit body s i count} {p : Prop} [Decidable p] {x y : Step}
    (yes : p → Describes ctx limit body s i count x)
    (no : ¬ p → Describes ctx limit body s i count y) :
    Describes ctx limit body s i count (if p then x else y) := by
  split
  · exact yes ‹_›
  · exact no ‹_›

set_option maxHeartbeats 1800000 in
theorem advance_sound (ctx limit body s i count) :
    Describes ctx limit body s i count (advance ctx body s i) := by
  unfold advance
  dsimp only [Id.run, pure]
  refine choose_step (fun _ => True.intro) (fun small => ?_)
  refine choose_step (fun _ => True.intro) (fun cost => ?_)
  refine choose_step (fun _ => True.intro) (fun enabled => ?_)
  refine choose_step (fun _ => True.intro) (fun normal => ?_)
  have allowed : Allowed s i := by
    have permitted : ¬ Script.VM.Disabled i.opcode ∧ ¬ Banned i.opcode := by
      simpa [Script.VM.disabled_iff, Banned, forbidden, or_assoc] using enabled
    exact ⟨Nat.le_of_not_gt small, Nat.le_of_not_gt cost, permitted.1, permitted.2, by simpa using normal⟩
  have reached : s.branches.all id = true ↔ Active s := by simp [Active]
  refine choose_step ?_ ?_
  · intro branch
    have op : i.opcode = 99 ∨ i.opcode = 100 := by simpa using branch
    split
    next active =>
      split
      · exact True.intro
      next x xs top =>
        split
        · exact True.intro
        next strict =>
          have valid : x = ByteArray.empty ∨ x = ByteArray.mk #[1] := by
            by_cases empty : x = ByteArray.empty
            · exact .inl empty
            · exact .inr (by simpa [empty] using strict)
          simp only [beq_iff_eq]
          exact ⟨allowed, .branch (reached.mp active) op top valid⟩
    next inactive => exact ⟨allowed, .nested (mt reached.mpr inactive) op⟩
  intro ordinary
  refine choose_step ?_ ?_
  · intro alt
    split
    · exact True.intro
    next b bs path => exact ⟨allowed, .alternate (by simpa using alt) path⟩
  intro notElse
  refine choose_step ?_ ?_
  · intro endIf
    split
    · exact True.intro
    next b bs path => exact ⟨allowed, .endBranch (by simpa using endIf) path⟩
  intro notEnd
  refine choose_step ?_ ?_
  · intro inactive
    have no : i.opcode ≠ 99 ∧ i.opcode ≠ 100 := by simpa using ordinary
    exact ⟨allowed, .skip (by simpa [← reached] using inactive)
      ⟨no.1, no.2, by simpa using notElse, by simpa using notEnd⟩⟩
  intro active
  have live := reached.mp (by simpa using active)
  refine choose_step ?_ ?_
  · intro push
    split
    · exact True.intro
    next minimal => exact ⟨allowed, .push live (by simpa using push) (by simpa using minimal)⟩
  intro _
  refine choose_step (fun nop => ⟨allowed, .nop live (by simpa [or_assoc] using nop)⟩) (fun _ => ?_)
  refine choose_step (fun _ => True.intro) (fun width => ?_)
  refine choose_step (fun _ => True.intro) (fun minimal => ?_)
  refine choose_step (fun _ => True.intro) (fun sizes => ?_)
  have args := operand_rules width minimal sizes
  refine choose_step ?_ (fun _ => ?_)
  · intro time
    split
    · exact True.intro
    next x rest top =>
      split
      · exact True.intro
      split
      · exact True.intro
      next locked =>
        have facts : 0 ≤ number x ∧ (number x < 500000000 ↔ ctx.lockTime < 500000000) ∧
            number x ≤ Int.ofNat ctx.lockTime ∧ ctx.sequence ≠ 4294967295 := by
          simpa [or_assoc, and_assoc] using locked
        exact ⟨allowed, .time live (by simpa using time) args top facts.1 facts.2.1 facts.2.2.1 facts.2.2.2⟩
  refine choose_step ?_ (fun _ => ?_)
  · intro hash
    split
    · exact True.intro
    next x rest top =>
      intro y size
      exact ⟨allowed, .hash live (by simpa using hash) args top size⟩
  refine choose_step ?_ ?_
  · intro roll
    split
    · exact True.intro
    next n rest top =>
      split
      · exact True.intro
      split
      · exact True.intro
      next valid =>
        have facts : 0 ≤ number n ∧ (number n).toNat < rest.length := by simpa using valid
        rw [getElem!_pos rest _ facts.2]
        exact ⟨allowed, .roll live (by simpa using roll) args top facts.1 facts.2⟩
  intro notRoll
  refine choose_step ?_ (fun _ => ?_)
  · intro signature
    split
    next key xs top =>
      split
      · exact True.intro
      next sig tail operands => exact check_describes allowed live top (by simpa using signature) operands
    · exact True.intro
  split
  next localCode =>
    split
    · exact True.intro
    next xs alt eq =>
      exact ⟨allowed, .shared ⟨live, (Script.VM.local_opcode_iff _).mp localCode, allowed.permitted,
        by simpa using notRoll, args, eq⟩⟩
  · exact True.intro

end Zcash.Experimental.NU8.Authorization.PQ.VM
