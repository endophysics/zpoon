module

public import Zcash.Pools.Transparent.Script.Exec
public import Zcash.Pools.Transparent.Script.VM.Local
public import Zcash.Pools.Transparent.Script.VM.Plan
public import Zcash.Pools.Transparent.Script.VM.SigningExec

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

def failed {α : Type} (e : Failure) : Plan α := .done (.error e)
def done {α : Type} (a : α) : Plan α := .done (.ok a)

def disabled (op : Nat) : Bool :=
  (126 ≤ op && op ≤ 129) || (131 ≤ op && op ≤ 134) ||
  op == 141 || op == 142 || (149 ≤ op && op ≤ 153) || op == 171

def validLocal (op : Nat) : Bool :=
  (105 ≤ op && op ≤ 125) || op == 130 || op == 135 || op == 136 ||
  op == 139 || op == 140 || (143 ≤ op && op ≤ 148) || (154 ≤ op && op ≤ 165)

def hashAlgorithm (op : Nat) : Algorithm :=
  match op with
  | 166 => .ripemd160 | 167 => .sha1 | 168 => .sha256 | 169 => .hash160
  | _ => .hash256

def checked (s : State) : Plan State :=
  if s.stack.length + s.alt.length > 1000 then failed .stackSize else done s

def advance (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) : Plan State := Id.run do
  let op := ins.opcode
  let site : Site := ⟨phase, program, ins.start, op, s.ordinal⟩
  let ops := s.ops + if op > 96 then 1 else 0
  if ins.payloadStop - ins.payloadStart > 520 then return failed .elementSize
  if ops > 201 then return failed .opCount
  if disabled op then return failed .disabled
  if op == 101 || op == 102 then return failed .invalid
  let active := s.branches.all id
  let next := { s with pc := ins.stop, ordinal := s.ordinal + 1, ops := ops }
  if op == 99 || op == 100 then
    if active then
      match s.stack with
      | [] => return failed .conditional
      | x :: rest =>
        let v := truth x
        return checked { next with stack := rest, branches := (if op == 100 then !v else v) :: s.branches }
    else return checked { next with branches := false :: s.branches }
  if op == 103 then
    match s.branches with
    | [] => return failed .conditional
    | b :: rest => return checked { next with branches := (!b) :: rest }
  if op == 104 then
    match s.branches with
    | [] => return failed .conditional
    | _ :: rest => return checked { next with branches := rest }
  if !active then return checked next
  if op ≤ 78 then
    return checked { next with stack := program.extract ins.payloadStart ins.payloadStop :: s.stack }
  if op == 79 then return checked { next with stack := encodeNumber (-1) :: s.stack }
  if 81 ≤ op && op ≤ 96 then
    return checked { next with stack := encodeNumber (Int.ofNat (op - 80)) :: s.stack }
  if op == 97 || op == 176 || (178 ≤ op && op ≤ 185) then return checked next
  if op == 177 then
    match s.stack with
    | [] => return failed .underflow
    | x :: _ =>
      if x.size > 5 then return failed .numeric
      let n := number x
      if n < 0 || (n < 500000000) != (ctx.lockTime < 500000000) ||
          n > Int.ofNat ctx.lockTime || ctx.sequence == 4294967295 then return failed .lockTime
      return checked next
  if 166 ≤ op && op ≤ 170 then
    match s.stack with
    | [] => return failed .underflow
    | x :: rest => return .hash site (hashAlgorithm op) x (fun output =>
        checked { next with stack := output :: rest })
  if 172 ≤ op && op ≤ 175 then
    return (signing ctx site ops s.stack).bind (fun (n, stack) => checked { next with ops := n, stack := stack })
  if validLocal op then
    match localOp op s.stack s.alt with
    | .error e => return failed e
    | .ok (stack, alt) => return checked { next with stack := stack, alt := alt }
  return failed .invalid

def phaseLoop (ctx : Context) (phase : Phase) (program : ByteArray) : Nat → State → Plan Stack
  | 0, s => if s.pc == program.size then
      if s.branches.isEmpty then done s.stack else failed .conditional
    else failed .malformed
  | fuel + 1, s =>
    if s.pc == program.size then
      if s.branches.isEmpty then done s.stack else failed .conditional
    else match Script.step program s.pc with
      | none => failed .malformed
      | some ins => (advance ctx phase program s ins).bind (phaseLoop ctx phase program fuel)

def runPhase (ctx : Context) (phase : Phase) (program : ByteArray) (stack : Stack) : Plan Stack :=
  if program.size > 10000 then failed .scriptSize
  else phaseLoop ctx phase program program.size { stack := stack }

def topTrue (stack : Stack) : Bool :=
  match stack with | [] => false | x :: _ => truth x

def pushOnly (program : ByteArray) : Bool :=
  match Script.scanExact program with
  | none => false
  | some instructions => instructions.all (fun ins => ins.opcode ≤ 96)

/-- Execute all selected legacy phases, preserving the unlocking stack for BIP 16. -/
def execute (ctx : Context) (unlock lock : ByteArray) : Plan Unit :=
  (runPhase ctx .unlock unlock []).bind fun saved =>
  (runPhase ctx .lock lock saved).bind fun outer =>
  if !topTrue outer then failed .falseTop else
  if Script.IsP2SH lock then
    if !pushOnly unlock then failed .pushOnly else
    match saved with
    | [] => failed .falseTop
    | redeem :: rest => (runPhase ctx .redeem redeem rest).bind fun final =>
        if topTrue final then done () else failed .falseTop
  else done ()

end Zcash.Pools.Transparent.Script.VM
