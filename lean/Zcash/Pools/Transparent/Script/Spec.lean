module

public import Std

@[expose] public section

namespace Zcash.Pools.Transparent.Script

inductive Mode where
  | legacy | accurate
  deriving DecidableEq, BEq, Repr

structure Instruction where
  opcode : Nat
  start : Nat
  stop : Nat
  payloadStart : Nat
  payloadStop : Nat
  deriving DecidableEq, BEq, Repr

structure Scan where
  instructions : List Instruction
  cursor : Nat
  complete : Bool
  deriving DecidableEq, BEq, Repr

structure Redeem where
  start : Nat
  stop : Nat
  count : Nat
  deriving DecidableEq, BEq, Repr

/-- Byte access used only at positions independently checked by the framing rules. -/
def byte (s : ByteArray) (i : Nat) : Nat := (s[i]?.getD 0).toNat

/-- Width of the little-endian length field (zero for a direct push or non-push). -/
def lengthWidth (op : Nat) : Nat :=
  if op = 76 then 1 else if op = 77 then 2 else if op = 78 then 4 else 0

/-- Length field, interpreted without machine-integer overflow. -/
def littleLength (s : ByteArray) (i width : Nat) : Nat :=
  if width = 1 then byte s i
  else if width = 2 then byte s i + 256 * byte s (i + 1)
  else if width = 4 then byte s i + 256 * byte s (i + 1) +
    65536 * byte s (i + 2) + 16777216 * byte s (i + 3)
  else 0

/-- Declarative framing of one complete instruction, with half-open original spans. -/
def InstructionSpec (s : ByteArray) (pos : Nat) (ins : Instruction) : Prop :=
  pos < s.size ∧
  let op := byte s pos
  let width := lengthWidth op
  let payload := pos + 1 + width
  let len := if op ≤ 75 then op else littleLength s (pos + 1) width
  payload ≤ s.size ∧ payload + len ≤ s.size ∧
  ins = ⟨op, pos, payload + len, payload, payload + len⟩

/-- Exact maximal prefix, including the cursor of the first malformed instruction. -/
inductive ScanFrom (s : ByteArray) : Nat → List Instruction → Nat → Bool → Prop where
  | exhausted {pos} : pos = s.size → ScanFrom s pos [] pos true
  | malformed {pos} : pos < s.size → (¬ ∃ ins, InstructionSpec s pos ins) →
      ScanFrom s pos [] pos false
  | next {pos ins rest stop complete} : InstructionSpec s pos ins →
      ScanFrom s ins.stop rest stop complete → ScanFrom s pos (ins :: rest) stop complete

def ScanSpec (s : ByteArray) (result : Scan) : Prop :=
  ScanFrom s 0 result.instructions result.cursor result.complete

/-- Raw instruction encodings, including original nonminimal length prefixes. -/
def reconstruct (s : ByteArray) : List Instruction → ByteArray
  | [] => ByteArray.empty
  | ins :: rest => s.extract ins.start ins.stop ++ reconstruct s rest

/-- The selected historical static contribution; data bytes never enter this table. -/
def contribution (mode : Mode) (previous opcode : Nat) : Nat :=
  if opcode = 172 ∨ opcode = 173 then 1
  else if opcode = 174 ∨ opcode = 175 then
    if mode = .accurate ∧ 81 ≤ previous ∧ previous ≤ 96 then previous - 80 else 20
  else 0

/-- A count is a sequence of framed instructions ending at exhaustion or the
first incomplete instruction.  The previous opcode is local to this scan. -/
inductive CountFrom (mode : Mode) (s : ByteArray) : Nat → Nat → Nat → Prop where
  | done {pos prev} : (pos = s.size ∨ (pos < s.size ∧ ¬ ∃ ins, InstructionSpec s pos ins)) →
      CountFrom mode s pos prev 0
  | step {pos prev ins n} : InstructionSpec s pos ins →
      CountFrom mode s ins.stop ins.opcode n →
      CountFrom mode s pos prev (contribution mode prev ins.opcode + n)

def CountSpec (mode : Mode) (s : ByteArray) (n : Nat) : Prop := CountFrom mode s 0 0 n

/-- Exact BIP-16 template, not a subsequence or a normalized script. -/
def IsP2SH (s : ByteArray) : Prop :=
  s.size = 23 ∧ byte s 0 = 169 ∧ byte s 1 = 20 ∧ byte s 22 = 135

instance (s : ByteArray) : Decidable (IsP2SH s) := by
  unfold IsP2SH
  infer_instance

/-- Byte interval copied only after the framing checks have validated it. -/
def slice (s : ByteArray) (start stop : Nat) : ByteArray := s.extract start stop

/-- A push-only complete trace. OP_RESERVED is accepted by the historical
counting helper. Small integer opcodes have an empty parser payload. -/
inductive PushFrom (s : ByteArray) : Nat → Option Instruction → Instruction → Prop where
  | done {pos last} : pos = s.size → PushFrom s pos (some last) last
  | next {pos last ins final} : InstructionSpec s pos ins → ins.opcode ≤ 96 →
      PushFrom s ins.stop (some ins) final → PushFrom s pos last final

def P2SHSpec (unlock lock : ByteArray) (result : Option Redeem) : Prop :=
  match result with
  | some r => IsP2SH lock ∧ ∃ ins, PushFrom unlock 0 none ins ∧
      r.start = ins.payloadStart ∧ r.stop = ins.payloadStop ∧
      CountSpec .accurate (slice unlock r.start r.stop) r.count
  | none => ¬ IsP2SH lock ∨ ¬ ∃ ins, PushFrom unlock 0 none ins

end Zcash.Pools.Transparent.Script
