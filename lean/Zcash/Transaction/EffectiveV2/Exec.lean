import Zcash.Encoding.Fields.CompositionExec
import Zcash.Encoding.Words.Exec
import Zcash.Pools.Sprout.Wire.Exec
import Zcash.Transaction.EffectiveV2.Spec
import Zcash.Transaction.Transparent.Wire.Exec
import Zcash.Transaction.VersionWord.Exec

namespace Zcash.Transaction.EffectiveV2

open Zcash.Encoding
open Zcash.Encoding.Fields

/-- Executable form of the unflagged raw-word effective-V2 selector. -/
def selectsEffectiveV2 (word : VersionWord.Word) : Bool :=
  !word.overwintered && decide (2 ≤ word.raw)

/-- Translate reusable field failures into the public effective-V2 outcome
space, preserving local resource refusal as distinct from malformed bytes. -/
def liftFieldError {α : Type} : Except DecodeError α → Except Error α
  | .ok value => .ok value
  | .error .resourceRefused => .error .resourceRefused
  | .error error => .error (.malformed error)

/-- Read the transaction-level JoinSplit authorization tail as exact source
ranges; no authorization is read by the zero-JoinSplit branch. -/
def readAuthorization (cursor : Cursor) : Except DecodeError (AuthorizationView × Cursor) := do
  let (publicKey, afterPublicKey) ← readBytes 32 cursor
  let (signature, next) ← readBytes 64 afterPublicKey
  pure ({ publicKey, signature }, next)

/-- Continue after a successful `VersionWord.read cursor`, using its word
and successor cursor unchanged. The caller establishes that handoff, and
this entry point checks the effective-V2 selector. -/
def decodeSelected (budget : Budget) (cursor : Cursor) (version : VersionWord.Word)
    (afterVersion : Cursor) : Except Error (View × Cursor) := do
  if !selectsEffectiveV2 version then
    throw (.unsupportedVersion version)
  let (inputs, afterInputs) ←
    liftFieldError (readCounted 41 budget.inputs Transparent.Wire.readInput afterVersion)
  let (outputs, afterOutputs) ←
    liftFieldError (readCounted 9 budget.outputs Transparent.Wire.readOutput afterInputs)
  let (lockTime, afterLockTime) ← liftFieldError (Words.readUInt32 afterOutputs)
  let (joinSplits, afterJoinSplits) ←
    liftFieldError (readCounted 1802 budget.joinSplits Pools.Sprout.Wire.read afterLockTime)
  let (authorization, next) ←
    if joinSplits.isEmpty then
      pure (none, afterJoinSplits)
    else
      let (tail, afterTail) ← liftFieldError (readAuthorization afterJoinSplits)
      pure (some tail, afterTail)
  let view : View :=
    { cursor
      span := { start := cursor.position, stop := next.position }
      version
      inputs
      outputs
      lockTime
      joinSplits
      authorization }
  pure (view, next)

/-- Decode one effective-V2 transaction prefix under an explicit operational
budget. -/
def decodePrefixWithBudget (budget : Budget) (cursor : Cursor) : Except Error (View × Cursor) := do
  let (version, afterVersion) ← liftFieldError (VersionWord.read cursor)
  decodeSelected budget cursor version afterVersion

/-- Decode one effective-V2 transaction prefix using only byte-derived
operational bounds. -/
def decodePrefix (cursor : Cursor) : Except Error (View × Cursor) :=
  decodePrefixWithBudget (Budget.forCursor cursor) cursor

/-- Decode exactly one effective-V2 transaction under an explicit budget. -/
def decodeExactWithBudget (budget : Budget) (cursor : Cursor) : Except Error View := do
  let (view, next) ← decodePrefixWithBudget budget cursor
  if next.position = cursor.limit then
    pure view
  else
    throw (.malformed .trailingBytes)

/-- Decode exactly one effective-V2 transaction in its whole bounded view. -/
def decodeExact (cursor : Cursor) : Except Error View :=
  decodeExactWithBudget (Budget.forCursor cursor) cursor

/-- Append an authorization tail without altering already-written bytes. -/
def appendAuthorization (out : ByteArray) (authorization : AuthorizationValue) : ByteArray :=
  (out.fastAppend authorization.publicKey).fastAppend authorization.signature

/-- Append the transaction-wide tail when its checked value supplies one. -/
def appendAuthorizationOption (out : ByteArray) : Option AuthorizationValue → ByteArray
  | none => out
  | some authorization => appendAuthorization out authorization

/-- Append a complete effective-V2 value in BCTV14 legacy field order.  The
checked `encode` entry point enforces all representation-domain conditions. -/
def append (out : ByteArray) (value : Value) : ByteArray :=
  let out := VersionWord.append out value.version
  let out := appendCounted out Transparent.Wire.appendInput value.inputs
  let out := appendCounted out Transparent.Wire.appendOutput value.outputs
  let out := Words.appendUInt32 out value.lockTime
  let out := appendCounted out Pools.Sprout.Wire.append value.joinSplits
  appendAuthorizationOption out value.authorization

/-- Canonically encode a representation-domain-valid effective-V2 value. -/
def encode (value : Value) : Option ByteArray :=
  if _ : value.WellFormed then some (append ByteArray.empty value) else none

end Zcash.Transaction.EffectiveV2
