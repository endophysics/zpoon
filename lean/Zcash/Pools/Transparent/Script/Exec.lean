module

public import Zcash.Pools.Transparent.Script.Spec

@[expose] public section

namespace Zcash.Pools.Transparent.Script

/-- At most four bytes. Unlike the closed-form source weights this reads
from low to high by repeated base-256 expansion. -/
def readLE (s : ByteArray) (i : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => byte s i + 256 * readLE s (i + 1) n

/-- Decode one instruction without allocating a push payload. -/
def step (s : ByteArray) (pos : Nat) : Option Instruction :=
  if pos < s.size then
    let op := byte s pos
    let width := lengthWidth op
    let payload := pos + 1 + width
    let len := if op ≤ 75 then op else readLE s (pos + 1) width
    if payload ≤ s.size ∧ payload + len ≤ s.size then
      some ⟨op, pos, payload + len, payload, payload + len⟩
    else none
  else none

/-- Fuel is bounded by the script size: every successful step consumes an opcode. -/
def scanFrom (s : ByteArray) : Nat → Nat → List Instruction → Scan
  | 0, pos, rev => ⟨rev.reverse, pos, pos == s.size⟩
  | fuel + 1, pos, rev =>
    match step s pos with
    | none => ⟨rev.reverse, pos, pos == s.size⟩
    | some ins => scanFrom s fuel ins.stop (ins :: rev)

def scan (s : ByteArray) : Scan := scanFrom s s.size 0 []

/-- A resource refusal is distinct from a malformed suffix. Inspect at most
one more frame to distinguish an actual item overrun from natural termination. -/
inductive Refusal where
  | bytes | items
  deriving DecidableEq

def scanBounded (s : ByteArray) (bytes items : Nat) : Except Refusal Scan :=
  if s.size > bytes then .error .bytes else
    let result := scanFrom s items 0 []
    if !result.complete && (step s result.cursor).isSome then .error .items else .ok result

/-- Strict endpoint; unlike counting it rejects a malformed trailing instruction. -/
def scanExact (s : ByteArray) : Option (List Instruction) :=
  let result := scan s
  if result.complete then some result.instructions else none

/-- Direct tail-recursive counting avoids materializing an instruction list. -/
def countFrom (mode : Mode) (s : ByteArray) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, total => total
  | fuel + 1, pos, prev, total =>
    match step s pos with
    | none => total
    | some ins => countFrom mode s fuel ins.stop ins.opcode
        (total + contribution mode prev ins.opcode)

def count (mode : Mode) (s : ByteArray) : Nat := countFrom mode s s.size 0 0 0

/-- Track only the final payload, rather than collecting the whole unlocking script. -/
def lastPushFrom (s : ByteArray) : Nat → Nat → Option Instruction → Option Instruction
  | 0, pos, last => if pos = s.size then last else none
  | fuel + 1, pos, last =>
    if pos = s.size then last else
    match step s pos with
    | none => none
    | some ins => if ins.opcode ≤ 96 then lastPushFrom s fuel ins.stop (some ins) else none

def p2sh (unlock lock : ByteArray) : Option Redeem :=
  if IsP2SH lock then
    match lastPushFrom unlock unlock.size 0 none with
    | none => none
    | some ins => some ⟨ins.payloadStart, ins.payloadStop,
        count .accurate (slice unlock ins.payloadStart ins.payloadStop)⟩
  else none

end Zcash.Pools.Transparent.Script
