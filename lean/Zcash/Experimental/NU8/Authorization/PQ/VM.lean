module

public import Zcash.Pools.Transparent.Script.Exec
public import Zcash.Pools.Transparent.Script.VM.Exec
public import Zcash.Primitives.Blake2b256.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.PQ.VM

open Zcash.Pools.Transparent
open Zcash.Pools.Transparent.Script (Instruction)
open Zcash.Pools.Transparent.Script.VM (Stack number encodeNumber truth boolean localOp)

inductive Failure where
  | scriptSize | malformed | pushCount | pushOnly | minimal | argumentSize | bodySize | commitment
  | elementSize | opCount | disabled | invalid | stackSize | stackBytes | underflow | numeric
  | conditional | verify | returned | lockTime | falseTop | keySize | signatureSize | budget
  deriving DecidableEq, BEq, Repr

structure Context where
  lockTime : Nat
  sequence : Nat
  deriving DecidableEq, BEq, Repr

structure Push where
  instruction : Instruction
  data : ByteArray
  deriving DecidableEq, BEq

structure Input where
  arguments : List Push
  body : Push
  deriving DecidableEq, BEq

structure Site where
  pc : Nat
  opcode : Nat
  ordinal : Nat
  deriving DecidableEq, BEq, Repr

inductive Plan where
  | done (result : Except Failure Nat)
  | hash (site : Site) (double : Bool) (input : ByteArray) (resume : ByteArray → Plan)
  | verify (site : Site) (key signature : ByteArray) (resume : Bool → Plan)

inductive Event where
  | hash (site : Site) (double : Bool) (input output : ByteArray)
  | verify (site : Site) (key signature : ByteArray) (accepted : Bool)
  deriving DecidableEq, BEq

inductive Runs : Plan → List Event → Except Failure Nat → Prop where
  | done : Runs (.done result) [] result
  | hash : output.size = 32 → Runs (k output) tail result →
      Runs (.hash s double input k) (.hash s double input output :: tail) result
  | verify : Runs (k accepted) tail result →
      Runs (.verify s key signature k) (.verify s key signature accepted :: tail) result

def replay (plan : Plan) (events : List Event) : Option (Except Failure Nat) :=
  match plan, events with
  | .done result, [] => some result
  | .hash s double input k, .hash site d message output :: tail =>
      if s = site ∧ double = d ∧ input = message ∧ output.size = 32 then
        replay (k output) tail else none
  | .verify s key signature k, .verify site pk sig accepted :: tail =>
      if s = site ∧ key = pk ∧ signature = sig then replay (k accepted) tail else none
  | _, _ => none

def verifyEvents (events : List Event) : Nat :=
  events.foldl (fun n event => match event with | .verify .. => n + 1 | _ => n) 0

def acceptedEvents (events : List Event) : Prop :=
  ∀ s key signature, Event.verify s key signature false ∉ events

def budget (length : Nat) : Nat := min (length / 7812) 20

def pushData (program : ByteArray) (ins : Instruction) : ByteArray :=
  if ins.opcode ≤ 78 then program.extract ins.payloadStart ins.payloadStop
  else if ins.opcode = 79 then encodeNumber (-1)
  else encodeNumber (Int.ofNat (ins.opcode - 80))

def minimalPush (op : Nat) (data : ByteArray) : Bool :=
  if data.size = 0 then op == 0
  else if data.size = 1 && (data[0]!).toNat ≥ 1 && (data[0]!).toNat ≤ 16 then
    op == (data[0]!).toNat + 80
  else if data.size = 1 && (data[0]!).toNat = 129 then op == 79
  else if data.size ≤ 75 then op == data.size
  else if data.size ≤ 255 then op == 76
  else if data.size ≤ 65535 then op == 77
  else op == 78

def personalization : Zcash.Primitives.Blake2b256.Personalization :=
  ⟨ByteArray.mk #[90, 99, 97, 115, 104, 73, 80, 50, 55, 51, 83, 99, 114, 105, 112, 116], by decide⟩

def bodyCommitment (body : ByteArray) : ByteArray :=
  (Zcash.Primitives.Blake2b256.hash personalization body).val

/-- Decode each original framed push in order; no body reconstruction occurs. -/
def readPushes (script : ByteArray) : List Instruction → Except Failure (List Push)
  | [] => .ok []
  | ins :: rest =>
    if !(ins.opcode ≤ 79 || (81 ≤ ins.opcode && ins.opcode ≤ 96)) then .error .pushOnly
    else
      let data := pushData script ins
      if !minimalPush ins.opcode data then .error .minimal
      else match readPushes script rest with
        | .error e => .error e
        | .ok pushes => .ok (⟨ins, data⟩ :: pushes)

def assemble (pushes : List Push) : Except Failure Input :=
  match pushes.reverse with
  | [] => .error .pushCount
  | body :: revArgs =>
    let args := revArgs.reverse
    if args.any (fun p => p.data.size > 7812) then .error .argumentSize
    else if body.data.size > 10000 then .error .bodySize
    else .ok ⟨args, body⟩

def parseScan (script : ByteArray) (scan : Script.Scan) : Except Failure Input :=
  if !scan.complete then .error .malformed
  else if scan.instructions.isEmpty || scan.instructions.length > 1000 then .error .pushCount
  else match readPushes script scan.instructions with
    | .error e => .error e
    | .ok pushes => assemble pushes

def parseUnchecked (script : ByteArray) : Except Failure Input :=
  if script.size > 174080 then .error .scriptSize
  else match Script.scanBounded script 174080 1001 with
    | .error _ => .error .pushCount
    | .ok scan => parseScan script scan

def parse (script commitment : ByteArray) : Except Failure Input :=
  match parseUnchecked script with
  | .error e => .error e
  | .ok input =>
    if bodyCommitment input.body.data = commitment then .ok input else .error .commitment

def checks (body : ByteArray) : Nat :=
  (Script.scan body).instructions.foldl (fun n ins =>
    if 186 ≤ ins.opcode && ins.opcode ≤ 188 then n + 1 else n) 0

structure State where
  pc : Nat := 0
  ops : Nat := 0
  stack : Stack := []
  alt : Stack := []
  branches : List Bool := []

def stackBytes (s : State) : Nat :=
  (s.stack.foldl (fun n x => n + x.size) 0) + (s.alt.foldl (fun n x => n + x.size) 0)

def stackFailure (s : State) : Option Failure :=
  if s.stack.length + s.alt.length > 1000 then some .stackSize
  else if stackBytes s > 1048576 then some .stackBytes else none

def numericMinimal (x : ByteArray) : Bool := encodeNumber (number x) == x

def numericOperands (op : Nat) : Nat :=
  if op == 122 || op == 177 || op == 139 || op == 140 || (143 ≤ op && op ≤ 146) then 1
  else if op == 147 || op == 148 || (154 ≤ op && op ≤ 164) then 2
  else if op == 165 then 3 else 0

def operandLimit (op : Nat) (stack : Stack) : Bool :=
  let count := if op == 118 || op == 115 || op == 168 || op == 170 || op == 105 then 1
    else if op == 135 || op == 136 || op == 124 then 2
    else if op == 123 then 3 else if op == 114 then 4 else if op == 113 then 6 else 0
  if op == 122 then
    match stack with
    | n :: rest => let i := number n
      if i ≤ 0 then true else (rest.take (i.toNat + 1)).all (fun x => x.size ≤ 520)
    | [] => true
  else (stack.take count).all (fun x => x.size ≤ 520)

def forbidden (op : Nat) : Bool :=
  op == 172 || op == 173 || op == 174 || op == 175 || op == 166 || op == 167 ||
  op == 169 || op == 110 || op == 111 || op == 120 || op == 112 || op == 121 || op == 125

def failureOfLocal (e : Script.VM.Failure) : Failure :=
  match e with
  | .numeric => .numeric | .verify => .verify | .returned => .returned
  | _ => .underflow

def finishCheck (op : Nat) (ok : Bool) (rest : Stack) : Except Failure Stack :=
  if op == 186 then .ok (boolean ok :: rest)
  else if op == 187 then if ok then .ok rest else .error .verify
  else match rest with
    | [] => .error .underflow
    | n :: tail =>
      if n.size > 4 || !numericMinimal n then .error .numeric
      else .ok (encodeNumber (number n + if ok then 1 else 0) :: tail)

/-- One opcode. A local step cannot alter the check counter or choose the
next instruction after an unanswered operation. -/
inductive Step where
  | done (result : Except Failure State)
  | hash (double : Bool) (input : ByteArray) (resume : ByteArray → State)
  | check (key sig : ByteArray) (resume : Bool → Except Failure State)

def advance (ctx : Context) (program : ByteArray) (s : State) (ins : Instruction) : Step := Id.run do
  let op := ins.opcode
  let ops := s.ops + if op > 96 then 1 else 0
  let next := { s with pc := ins.stop, ops := ops }
  let proceed (t : State) : Step := .done (.ok t)
  if ins.payloadStop - ins.payloadStart > 520 then return .done (.error .elementSize)
  if ops > 201 then return .done (.error .opCount)
  if Script.VM.disabled op || forbidden op then return .done (.error .disabled)
  if op == 101 || op == 102 then return .done (.error .invalid)
  let active := s.branches.all id
  if op == 99 || op == 100 then
    if active then
      match s.stack with
      | [] => return .done (.error .conditional)
      | x :: rest =>
        if x != ByteArray.empty && x != ByteArray.mk #[1] then return .done (.error .conditional)
        let v := truth x
        return proceed { next with stack := rest, branches := (if op == 100 then !v else v) :: s.branches }
    else return proceed { next with branches := false :: s.branches }
  if op == 103 then
    match s.branches with
    | [] => return .done (.error .conditional)
    | b :: rest => return proceed { next with branches := (!b) :: rest }
  if op == 104 then
    match s.branches with
    | [] => return .done (.error .conditional)
    | _ :: rest => return proceed { next with branches := rest }
  if !active then return proceed next
  if op ≤ 79 || (81 ≤ op && op ≤ 96) then
    let data := pushData program ins
    if !minimalPush op data then return .done (.error .minimal)
    return proceed { next with stack := data :: s.stack }
  if op == 97 || op == 176 || (178 ≤ op && op ≤ 185) then return proceed next
  let numeric := s.stack.take (numericOperands op)
  if numeric.any (fun x => x.size > (if op == 177 then 5 else 4)) then
    return .done (.error .numeric)
  if !numeric.all numericMinimal then return .done (.error .numeric)
  if !operandLimit op s.stack then return .done (.error .elementSize)
  if op == 177 then
    match s.stack with
    | [] => return .done (.error .underflow)
    | x :: _ =>
      if x.size > 5 then return .done (.error .numeric)
      let n := number x
      if n < 0 || (n < 500000000) != (ctx.lockTime < 500000000) ||
          n > Int.ofNat ctx.lockTime || ctx.sequence == 4294967295 then return .done (.error .lockTime)
      return proceed next
  if op == 168 || op == 170 then
    match s.stack with
    | [] => return .done (.error .underflow)
    | x :: rest => return .hash (op == 170) x (fun output => {next with stack := output :: rest})
  if op == 122 then
    match s.stack with
    | [] => return .done (.error .underflow)
    | n :: rest =>
      if n.size > 4 then return .done (.error .numeric)
      let i := number n
      if i < 0 || i.toNat ≥ rest.length then return .done (.error .underflow)
      let item := rest[i.toNat]!
      return proceed { next with stack := item :: (rest.take i.toNat ++ rest.drop (i.toNat + 1)) }
  if 186 ≤ op && op ≤ 188 then
    match s.stack with
    | key :: rest =>
      let operands := if op == 188 then
        match rest with | n :: sig :: tail => some (sig, n :: tail) | _ => none
        else match rest with | sig :: tail => some (sig, tail) | _ => none
      match operands with
      | none => return .done (.error .underflow)
      | some (sig, tail) =>
        return .check key sig (fun ok => (finishCheck op ok tail).map fun stack => {next with stack})
    | _ => return .done (.error .underflow)
  if Script.VM.validLocal op then
    match localOp op s.stack s.alt with
    | .error e => return .done (.error (failureOfLocal e))
    | .ok (stack, alt) => return proceed { next with stack := stack, alt := alt }
  return .done (.error .invalid)

def proceed (next : Nat → State → Plan) (count : Nat) : Except Failure State → Plan
  | .error e => .done (.error e)
  | .ok s => match stackFailure s with
    | some e => .done (.error e)
    | none => next count s

/-- Only one transition can charge a unit. Width and pre-dispatch checks
precede the foreign operation; ADD interprets its number on resumption. -/
def dispatch (next : Nat → State → Plan) (limit count pc op : Nat) : Step → Plan
  | .done result => proceed next count result
  | .hash double input resume => .hash ⟨pc, op, count⟩ double input (fun output =>
    if output.size != 32 then .done (.error .invalid)
    else proceed next count (.ok (resume output)))
  | .check key sig resume =>
    let complete (ok : Bool) (n : Nat) := proceed next n (resume ok)
    if sig.isEmpty then
      if key.size != 40 then .done (.error .keySize) else complete false count
    else if count ≥ limit then .done (.error .budget)
    else if key.size != 40 then .done (.error .keySize)
    else if sig.size != 7812 then .done (.error .signatureSize)
    else .verify ⟨pc, op, count⟩ key sig (fun accepted =>
      if !accepted then .done (.error .verify)
      else complete true (count + 1))

def finish (count : Nat) (s : State) : Plan :=
  if !s.branches.isEmpty then .done (.error .conditional)
  else match s.stack with
    | [x] => if truth x then .done (.ok count) else .done (.error .falseTop)
    | _ => .done (.error .falseTop)

def loop (ctx : Context) (limit : Nat) (program : ByteArray) : Nat → Nat → State → Plan
  | 0, count, s => if s.pc == program.size then finish count s else .done (.error .malformed)
  | fuel + 1, count, s =>
    if s.pc == program.size then finish count s
    else match Script.step program s.pc with
      | none => .done (.error .malformed)
      | some ins => dispatch (loop ctx limit program fuel) limit count ins.start ins.opcode
          (advance ctx program s ins)

def execute (ctx : Context) (length : Nat) (input : Input) : Plan :=
  let initial : State := { stack := (input.arguments.map Push.data).reverse }
  if input.body.data.size > 10000 then .done (.error .bodySize)
  else match stackFailure initial with
    | some e => .done (.error e)
    | none => loop ctx (budget length) input.body.data input.body.data.size 0 initial

end Zcash.Experimental.NU8.Authorization.PQ.VM
