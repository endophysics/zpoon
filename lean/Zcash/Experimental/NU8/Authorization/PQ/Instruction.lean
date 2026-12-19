module

public import Zcash.Experimental.NU8.Authorization.PQ.Values
public import Zcash.Pools.Transparent.Script.VM.Spec

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.PQ.VM
open Zcash.Pools.Transparent
open Script (Instruction)
open Script.VM (Stack number encodeNumber truth boolean)

/-- The state before the first instruction and every completed step, including
    skipped instructions. The two stacks share both limits. -/
def Fits (s : State) : Prop :=
  s.stack.length + s.alt.length ≤ 1000 ∧ stackBytes s ≤ 1048576

def Active (s : State) : Prop := ∀ b ∈ s.branches, b = true

def charged (s : State) (i : Instruction) : State :=
  { s with pc := i.stop, ops := s.ops + if i.opcode > 96 then 1 else 0 }

def Banned (op : Nat) : Prop :=
  op ∈ [172, 173, 174, 175, 166, 167, 169, 110, 111, 120, 112, 121, 125]

structure Allowed (s : State) (i : Instruction) : Prop where
  literal : i.payloadStop - i.payloadStart ≤ 520
  operations : (charged s i).ops ≤ 201
  enabled : ¬ Script.VM.Disabled i.opcode
  permitted : ¬ Banned i.opcode
  reserved : i.opcode ≠ 101 ∧ i.opcode ≠ 102

/-- Top-first. The popped ROLL number is a numeric operand, not one of the
    moved items. In particular ROLL 0 does not impose a top-item size limit. -/
def limitedItems (op : Nat) (xs : Stack) : Stack :=
  if op = 122 then match xs with
    | [] => []
    | n :: rest => if number n ≤ 0 then [] else rest.take ((number n).toNat + 1)
  else xs.take (if op ∈ [118, 115, 168, 170, 105] then 1
    else if op ∈ [135, 136, 124] then 2 else if op = 123 then 3
    else if op = 114 then 4 else if op = 113 then 6 else 0)

def numericCount (op : Nat) : Nat :=
  if op = 122 ∨ op = 177 ∨ op = 139 ∨ op = 140 ∨ 143 ≤ op ∧ op ≤ 146 then 1
  else if op = 147 ∨ op = 148 ∨ 154 ≤ op ∧ op ≤ 164 then 2
  else if op = 165 then 3 else 0

structure Operands (op : Nat) (xs : Stack) : Prop where
  minimal : ∀ x ∈ xs.take (numericCount op),
    x.size ≤ (if op = 177 then 5 else 4) ∧ encodeNumber (number x) = x
  limited : ∀ x ∈ limitedItems op xs, x.size ≤ 520

/-- The legacy equations are shared only for these pure, reached operations.
    ROLL has its own PQ rule. No legacy phase, signatures or flags are invoked. -/
structure Local (s : State) (i : Instruction) (xs alt : Stack) : Prop where
  active : Active s
  opcode : Script.VM.LocalOpcode i.opcode
  permitted : ¬ Banned i.opcode
  notRoll : i.opcode ≠ 122
  operands : Operands i.opcode s.stack
  equation : Script.VM.localOp i.opcode s.stack s.alt = .ok (xs, alt)

/-- Zero or one verification event. A false nonempty reply cannot advance
    a successful path. The current count, not the opcode index, is the ordinal. -/
inductive Answer (limit count : Nat) (i : Instruction) (key sig : ByteArray) :
    Bool → List Event → Nat → Prop where
  | empty (pk : key.size = 40) (unsigned : sig.size = 0) :
      Answer limit count i key sig false [] count
  | signed (available : count < limit) (pk : key.size = 40) (width : sig.size = 7812) :
      Answer limit count i key sig true [.verify ⟨i.start, i.opcode, count⟩ key sig true] (count + 1)

/-- The top operand is the public key. ADD reads the number between the key
    and signature, but checks its encoding on resumption, after the answer. -/
inductive CheckStack (op : Nat) (key sig : ByteArray) (ok : Bool) : Stack → Stack → Prop where
  | push (code : op = 186) : CheckStack op key sig ok (key :: sig :: xs) (boolean ok :: xs)
  | verify (code : op = 187) (yes : ok = true) : CheckStack op key sig ok (key :: sig :: xs) xs
  | add {n : ByteArray} (code : op = 188) (width : n.size ≤ 4) (minimal : encodeNumber (number n) = n) :
      CheckStack op key sig ok (key :: n :: sig :: xs)
        (encodeNumber (number n + if ok then 1 else 0) :: xs)

/-- Successful instruction effects. All operations start with the unconditional
    charge. Only the `check` rule can advance the dynamic counter. -/
inductive Effect (ctx : Context) (limit : Nat) (body : ByteArray) (s : State) (i : Instruction)
    (count : Nat) : List Event → Nat → State → Prop where
  | branch (active : Active s) (op : i.opcode = 99 ∨ i.opcode = 100) (top : s.stack = x :: xs)
      (strict : x = ByteArray.empty ∨ x = ByteArray.mk #[1]) :
      Effect ctx limit body s i count [] count
        { charged s i with stack := xs, branches := (if i.opcode = 100 then !truth x else truth x) :: s.branches }
  | nested (inactive : ¬ Active s) (op : i.opcode = 99 ∨ i.opcode = 100) :
      Effect ctx limit body s i count [] count { charged s i with branches := false :: s.branches }
  | alternate (op : i.opcode = 103) (path : s.branches = b :: bs) :
      Effect ctx limit body s i count [] count { charged s i with branches := (!b) :: bs }
  | endBranch (op : i.opcode = 104) (path : s.branches = b :: bs) :
      Effect ctx limit body s i count [] count { charged s i with branches := bs }
  | skip (inactive : ¬ Active s) (ordinary : i.opcode ≠ 99 ∧ i.opcode ≠ 100 ∧ i.opcode ≠ 103 ∧ i.opcode ≠ 104) :
      Effect ctx limit body s i count [] count (charged s i)
  | push (active : Active s) (op : i.opcode ≤ 79 ∨ 81 ≤ i.opcode ∧ i.opcode ≤ 96)
      (minimal : minimalPush i.opcode (pushData body i) = true) :
      Effect ctx limit body s i count [] count { charged s i with stack := pushData body i :: s.stack }
  | nop (active : Active s) (op : i.opcode = 97 ∨ i.opcode = 176 ∨ 178 ≤ i.opcode ∧ i.opcode ≤ 185) :
      Effect ctx limit body s i count [] count (charged s i)
  | time (active : Active s) (op : i.opcode = 177) (args : Operands i.opcode s.stack)
      (top : s.stack = x :: xs) (nonnegative : 0 ≤ number x)
      (kind : number x < 500000000 ↔ ctx.lockTime < 500000000)
      (mature : number x ≤ Int.ofNat ctx.lockTime) (sequence : ctx.sequence ≠ 4294967295) :
      Effect ctx limit body s i count [] count (charged s i)
  | hash (active : Active s) (op : i.opcode = 168 ∨ i.opcode = 170) (args : Operands i.opcode s.stack)
      (top : s.stack = x :: xs) {y : ByteArray} (width : y.size = 32) :
      Effect ctx limit body s i count [.hash ⟨i.start, i.opcode, count⟩ (i.opcode == 170) x y]
        count { charged s i with stack := y :: xs }
  | roll (active : Active s) (op : i.opcode = 122) (args : Operands i.opcode s.stack)
      (top : s.stack = n :: xs) (nonnegative : 0 ≤ number n) (inRange : (number n).toNat < xs.length) :
      Effect ctx limit body s i count [] count { charged s i with stack :=
        xs[(number n).toNat] :: (xs.take (number n).toNat ++ xs.drop ((number n).toNat + 1)) }
  | check (active : Active s) (answer : Answer limit count i key sig ok es m)
      (result : CheckStack i.opcode key sig ok s.stack xs) :
      Effect ctx limit body s i count es m { charged s i with stack := xs }
  | shared (step : Local s i xs alt) :
      Effect ctx limit body s i count [] count { charged s i with stack := xs, alt := alt }

/-- Consume adjacent frames of the one committed body. The last state is an
    explicit index so cleanstack is recoverable without inspecting a plan. -/
inductive Steps (ctx : Context) (limit : Nat) (body : ByteArray) :
    State → Nat → List Event → State → Nat → Prop where
  | stop (endOfBody : s.pc = body.size) : Steps ctx limit body s n [] s n
  | next (frame : Script.InstructionSpec body s.pc i) (allowed : Allowed s i)
      (step : Effect ctx limit body s i n first m t) (bounded : Fits t)
      (rest : Steps ctx limit body t m tail last total) :
      Steps ctx limit body s n (first ++ tail) last total

def initial (opened : Input) : State := { stack := (opened.arguments.map Push.data).reverse }

structure BodyRun (ctx : Context) (length : Nat) (opened : Input) (events : List Event)
    (last : State) (total : Nat) : Prop where
  size : opened.body.data.size ≤ 10000
  start : Fits (initial opened)
  steps : Steps ctx (min (length / 7812) 20) opened.body.data (initial opened) 0 events last total
  complete : last.pc = opened.body.data.size
  balanced : last.branches = []
  clean : ∃ x, last.stack = [x] ∧ truth x = true
  bounded : Fits last

end Zcash.Experimental.NU8.Authorization.PQ.VM
