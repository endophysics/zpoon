module

public import Zcash.Pools.Transparent.Script.VM.Local
public import Zcash.Pools.Transparent.Script.VM.SigningSpec

@[expose] public section

namespace Zcash.Pools.Transparent.Script.VM

/-- The opcodes disabled regardless of branch activity. -/
def Disabled (op : Nat) : Prop :=
  126 ≤ op ∧ op ≤ 129 ∨ 131 ≤ op ∧ op ≤ 134 ∨ op = 141 ∨ op = 142 ∨
    149 ≤ op ∧ op ≤ 153 ∨ op = 171

instance (op : Nat) : Decidable (Disabled op) := by unfold Disabled; infer_instance

def LocalOpcode (op : Nat) : Prop :=
  105 ≤ op ∧ op ≤ 125 ∨ op = 130 ∨ op = 135 ∨ op = 136 ∨
    op = 139 ∨ op = 140 ∨ 143 ≤ op ∧ op ≤ 148 ∨ 154 ≤ op ∧ op ≤ 165

instance (op : Nat) : Decidable (LocalOpcode op) := by unfold LocalOpcode; infer_instance

/-- The state after framing and charging the current instruction. -/
def charged (s : State) (ins : Instruction) : State :=
  { s with pc := ins.stop, ordinal := s.ordinal + 1, ops := s.ops + if ins.opcode > 96 then 1 else 0 }

def Reached (s : State) : Prop := ∀ b ∈ s.branches, b = true
instance (s : State) : Decidable (Reached s) := by unfold Reached; infer_instance

def DigestAlgorithm (op : Nat) : Algorithm :=
  match op with
  | 166 => .ripemd160 | 167 => .sha1 | 168 => .sha256 | 169 => .hash160
  | _ => .hash256

/-- Resource validation is performed after a completed instruction. -/
def stackBound (r : Except Failure State) : Except Failure State :=
  match r with
  | .error e => .error e
  | .ok s => if s.stack.length + s.alt.length > 1000 then .error .stackSize else .ok s

/-- Independent instruction rules, after unconditional framing and operation checks.
    Pure stack and arithmetic equations are shared with the executable. -/
inductive InstructionEffect (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) : List Event → Except Failure State → Prop where
  | branchMissing (active : Reached s) (op : ins.opcode = 99 ∨ ins.opcode = 100)
      (empty : s.stack = []) : InstructionEffect ctx phase program s ins [] (.error .conditional)
  | branchActive (active : Reached s) (op : ins.opcode = 99 ∨ ins.opcode = 100)
      (stack : s.stack = x :: xs) :
      InstructionEffect ctx phase program s ins []
        (.ok { charged s ins with stack := xs, branches := (if ins.opcode = 100 then !truth x else truth x) :: s.branches })
  | branchSkipped (inactive : ¬ Reached s) (op : ins.opcode = 99 ∨ ins.opcode = 100) :
      InstructionEffect ctx phase program s ins []
        (.ok { charged s ins with branches := false :: s.branches })
  | elseMissing (op : ins.opcode = 103) (empty : s.branches = []) :
      InstructionEffect ctx phase program s ins [] (.error .conditional)
  | elseBranch (op : ins.opcode = 103) (branches : s.branches = b :: bs) :
      InstructionEffect ctx phase program s ins []
        (.ok { charged s ins with branches := (!b) :: bs })
  | endMissing (op : ins.opcode = 104) (empty : s.branches = []) :
      InstructionEffect ctx phase program s ins [] (.error .conditional)
  | endBranch (op : ins.opcode = 104) (branches : s.branches = b :: bs) :
      InstructionEffect ctx phase program s ins [] (.ok { charged s ins with branches := bs })
  | skipped (inactive : ¬ Reached s) (op : ins.opcode ≠ 99 ∧ ins.opcode ≠ 100 ∧
      ins.opcode ≠ 103 ∧ ins.opcode ≠ 104) :
      InstructionEffect ctx phase program s ins [] (.ok (charged s ins))
  | push (active : Reached s) (op : ins.opcode ≤ 78) :
      InstructionEffect ctx phase program s ins [] (.ok { charged s ins with stack := program.extract ins.payloadStart ins.payloadStop :: s.stack })
  | minusOne (active : Reached s) (op : ins.opcode = 79) :
      InstructionEffect ctx phase program s ins []
        (.ok { charged s ins with stack := encodeNumber (-1) :: s.stack })
  | integer (active : Reached s) (lower : 81 ≤ ins.opcode) (upper : ins.opcode ≤ 96) :
      InstructionEffect ctx phase program s ins []
        (.ok { charged s ins with stack := encodeNumber (Int.ofNat (ins.opcode - 80)) :: s.stack })
  | nop (active : Reached s) (op : ins.opcode = 97 ∨ ins.opcode = 176 ∨
      178 ≤ ins.opcode ∧ ins.opcode ≤ 185) :
      InstructionEffect ctx phase program s ins [] (.ok (charged s ins))
  | timeMissing (active : Reached s) (op : ins.opcode = 177) (empty : s.stack = []) :
      InstructionEffect ctx phase program s ins [] (.error .underflow)
  | timeWide (active : Reached s) (op : ins.opcode = 177) (stack : s.stack = x :: xs)
      (wide : x.size > 5) : InstructionEffect ctx phase program s ins [] (.error .numeric)
  | timeFailure (active : Reached s) (op : ins.opcode = 177) (stack : s.stack = x :: xs)
      (width : x.size ≤ 5) (invalid : number x < 0 ∨
        ((number x < 500000000) ↔ ¬ ctx.lockTime < 500000000) ∨
        number x > Int.ofNat ctx.lockTime ∨ ctx.sequence = 4294967295) :
      InstructionEffect ctx phase program s ins [] (.error .lockTime)
  | timeSuccess (active : Reached s) (op : ins.opcode = 177) (stack : s.stack = x :: xs)
      (width : x.size ≤ 5) (nonnegative : 0 ≤ number x)
      (category : (number x < 500000000 ↔ ctx.lockTime < 500000000))
      (bound : number x ≤ Int.ofNat ctx.lockTime) (sequence : ctx.sequence ≠ 4294967295) :
      InstructionEffect ctx phase program s ins [] (.ok (charged s ins))
  | hashMissing (active : Reached s) (lower : 166 ≤ ins.opcode) (upper : ins.opcode ≤ 170)
      (empty : s.stack = []) : InstructionEffect ctx phase program s ins [] (.error .underflow)
  | hash (active : Reached s) (lower : 166 ≤ ins.opcode) (upper : ins.opcode ≤ 170)
      (stack : s.stack = x :: xs) (width : output.size = (DigestAlgorithm ins.opcode).width) :
      InstructionEffect ctx phase program s ins
        [.hash ⟨phase, program, ins.start, ins.opcode, s.ordinal⟩
          (DigestAlgorithm ins.opcode) x output]
        (.ok { charged s ins with stack := output :: xs })
  | signFailure (active : Reached s) (lower : 172 ≤ ins.opcode) (upper : ins.opcode ≤ 175)
      (execution : Signing ctx ⟨phase, program, ins.start, ins.opcode, s.ordinal⟩
        (charged s ins).ops s.stack events (.error e)) :
      InstructionEffect ctx phase program s ins events (.error e)
  | signSuccess (active : Reached s) (lower : 172 ≤ ins.opcode) (upper : ins.opcode ≤ 175)
      (execution : Signing ctx ⟨phase, program, ins.start, ins.opcode, s.ordinal⟩
        (charged s ins).ops s.stack events (.ok (ops, stack))) :
      InstructionEffect ctx phase program s ins events
        (.ok { charged s ins with ops := ops, stack := stack })
  | localFailure (active : Reached s) (opcode : LocalOpcode ins.opcode)
      (execution : localOp ins.opcode s.stack s.alt = .error e) :
      InstructionEffect ctx phase program s ins [] (.error e)
  | localSuccess (active : Reached s) (opcode : LocalOpcode ins.opcode)
      (execution : localOp ins.opcode s.stack s.alt = .ok (stack, alt)) :
      InstructionEffect ctx phase program s ins []
        (.ok { charged s ins with stack := stack, alt := alt })
  | invalid (active : Reached s) (opcode : ins.opcode = 80 ∨ ins.opcode = 98 ∨
      ins.opcode = 137 ∨ ins.opcode = 138 ∨ ins.opcode ≥ 186) :
      InstructionEffect ctx phase program s ins [] (.error .invalid)

/-- Unconditional checks precede branch-sensitive behavior. -/
inductive InstructionRun (ctx : Context) (phase : Phase) (program : ByteArray)
    (s : State) (ins : Instruction) : List Event → Except Failure State → Prop where
  | element (large : 520 < ins.payloadStop - ins.payloadStart) :
      InstructionRun ctx phase program s ins [] (.error .elementSize)
  | cost (size : ins.payloadStop - ins.payloadStart ≤ 520) (high : 201 < (charged s ins).ops) :
      InstructionRun ctx phase program s ins [] (.error .opCount)
  | disabled (size : ins.payloadStop - ins.payloadStart ≤ 520) (cost : (charged s ins).ops ≤ 201)
      (op : Disabled ins.opcode) : InstructionRun ctx phase program s ins [] (.error .disabled)
  | invalidConditional (size : ins.payloadStop - ins.payloadStart ≤ 520)
      (cost : (charged s ins).ops ≤ 201) (op : ins.opcode = 101 ∨ ins.opcode = 102) :
      InstructionRun ctx phase program s ins [] (.error .invalid)
  | effect (size : ins.payloadStop - ins.payloadStart ≤ 520) (cost : (charged s ins).ops ≤ 201)
      (enabled : ¬ Disabled ins.opcode) (normal : ins.opcode ≠ 101 ∧ ins.opcode ≠ 102)
      (effect : InstructionEffect ctx phase program s ins events r) :
      InstructionRun ctx phase program s ins events (stackBound r)

/-- A phase consumes a complete succession of independently framed instructions. -/
inductive PhaseRun (ctx : Context) (phase : Phase) (program : ByteArray) :
    State → List Event → Except Failure Stack → Prop where
  | done (endOfProgram : s.pc = program.size) (balanced : s.branches = []) :
      PhaseRun ctx phase program s [] (.ok s.stack)
  | unbalanced (endOfProgram : s.pc = program.size) (unbalanced : s.branches ≠ []) :
      PhaseRun ctx phase program s [] (.error .conditional)
  | malformed (notEnd : s.pc ≠ program.size) (noFrame : ¬ ∃ ins, InstructionSpec program s.pc ins) :
      PhaseRun ctx phase program s [] (.error .malformed)
  | failure (frame : InstructionSpec program s.pc ins)
      (step : InstructionRun ctx phase program s ins events (.error e)) :
      PhaseRun ctx phase program s events (.error e)
  | next (frame : InstructionSpec program s.pc ins)
      (step : InstructionRun ctx phase program s ins first (.ok next))
      (tail : PhaseRun ctx phase program next rest result) :
      PhaseRun ctx phase program s (first ++ rest) result

/-- Each phase resets its auxiliary state and operation count. -/
inductive ProgramRun (ctx : Context) (phase : Phase) (program : ByteArray) (stack : Stack) :
    List Event → Except Failure Stack → Prop where
  | oversized (large : 10000 < program.size) : ProgramRun ctx phase program stack [] (.error .scriptSize)
  | run (size : program.size ≤ 10000) (execution : PhaseRun ctx phase program { stack := stack } events result) :
      ProgramRun ctx phase program stack events result

/-- BIP-16 push-only classification over complete original-byte framing. -/
def PushOnly (program : ByteArray) : Prop :=
  ∃ instructions, ScanFrom program 0 instructions program.size true ∧
    ∀ ins ∈ instructions, ins.opcode ≤ 96

def StackTrue : Stack → Prop
  | [] => False
  | x :: _ => truth x = true

/-- Full legacy evaluation, including preservation of the original unlocking stack. -/
inductive Evaluation (ctx : Context) (unlock lock : ByteArray) :
    List Event → Except Failure Unit → Prop where
  | unlockFailure (unlocking : ProgramRun ctx .unlock unlock [] events (.error e)) :
      Evaluation ctx unlock lock events (.error e)
  | lockFailure (unlocking : ProgramRun ctx .unlock unlock [] first (.ok saved))
      (locking : ProgramRun ctx .lock lock saved rest (.error e)) :
      Evaluation ctx unlock lock (first ++ rest) (.error e)
  | outerFalse (unlocking : ProgramRun ctx .unlock unlock [] first (.ok saved))
      (locking : ProgramRun ctx .lock lock saved rest (.ok outer))
      (falseTop : ¬ StackTrue outer) :
      Evaluation ctx unlock lock (first ++ rest) (.error .falseTop)
  | ordinary (unlocking : ProgramRun ctx .unlock unlock [] first (.ok saved))
      (locking : ProgramRun ctx .lock lock saved rest (.ok outer))
      (trueTop : StackTrue outer) (ordinary : ¬ IsP2SH lock) :
      Evaluation ctx unlock lock (first ++ rest) (.ok ())
  | pushOnlyFailure (unlocking : ProgramRun ctx .unlock unlock [] first (.ok saved))
      (locking : ProgramRun ctx .lock lock saved rest (.ok outer))
      (trueTop : StackTrue outer) (p2sh : IsP2SH lock) (bad : ¬ PushOnly unlock) :
      Evaluation ctx unlock lock (first ++ rest) (.error .pushOnly)
  | savedEmpty (unlocking : ProgramRun ctx .unlock unlock [] first (.ok []))
      (locking : ProgramRun ctx .lock lock [] rest (.ok outer))
      (trueTop : StackTrue outer) (p2sh : IsP2SH lock) (pushOnly : PushOnly unlock) :
      Evaluation ctx unlock lock (first ++ rest) (.error .falseTop)
  | redeemFailure (unlocking : ProgramRun ctx .unlock unlock [] first (.ok (redeem :: saved)))
      (locking : ProgramRun ctx .lock lock (redeem :: saved) second (.ok outer))
      (trueTop : StackTrue outer) (p2sh : IsP2SH lock) (pushOnly : PushOnly unlock)
      (redeeming : ProgramRun ctx .redeem redeem saved third (.error e)) :
      Evaluation ctx unlock lock (first ++ second ++ third) (.error e)
  | redeemFalse (unlocking : ProgramRun ctx .unlock unlock [] first (.ok (redeem :: saved)))
      (locking : ProgramRun ctx .lock lock (redeem :: saved) second (.ok outer))
      (trueTop : StackTrue outer) (p2sh : IsP2SH lock) (pushOnly : PushOnly unlock)
      (redeeming : ProgramRun ctx .redeem redeem saved third (.ok final))
      (falseTop : ¬ StackTrue final) :
      Evaluation ctx unlock lock (first ++ second ++ third) (.error .falseTop)
  | redeemSuccess (unlocking : ProgramRun ctx .unlock unlock [] first (.ok (redeem :: saved)))
      (locking : ProgramRun ctx .lock lock (redeem :: saved) second (.ok outer))
      (trueTop : StackTrue outer) (p2sh : IsP2SH lock) (pushOnly : PushOnly unlock)
      (redeeming : ProgramRun ctx .redeem redeem saved third (.ok final))
      (finalTrue : StackTrue final) :
      Evaluation ctx unlock lock (first ++ second ++ third) (.ok ())

end Zcash.Pools.Transparent.Script.VM
