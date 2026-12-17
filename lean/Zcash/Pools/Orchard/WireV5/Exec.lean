module

public import Zcash.Encoding.Fields.CompositionExec
public import Zcash.Encoding.Words.Exec
public import Zcash.Pools.Orchard.WireV5.Spec

@[expose] public section

namespace Zcash.Pools.Orchard.WireV5

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

namespace Action

/-- Read one V5 Orchard action without copying either ciphertext. -/
def read (cursor : Cursor) : Except DecodeError (View × Cursor) := do
  if !(wireBytes ≤ cursor.remaining) then
    throw .truncated
  let (cv, afterCv) ← readHash32 cursor
  let (nullifier, afterNullifier) ← readHash32 afterCv
  let (rk, afterRk) ← readHash32 afterNullifier
  let (cmx, afterCmx) ← readHash32 afterRk
  let (ephemeralKey, afterEphemeral) ← readHash32 afterCmx
  let (encCiphertext, afterEnc) ← readBytes encCiphertextBytes afterEphemeral
  let (outCiphertext, next) ← readBytes outCiphertextBytes afterEnc
  pure
    ({ span := { start := cursor.position, stop := next.position }
       cv := cv
       nullifier := nullifier
       rk := rk
       cmx := cmx
       ephemeralKey := ephemeralKey
       encCiphertext := encCiphertext
       outCiphertext := outCiphertext }, next)

/-- Append one materialized V5 Orchard action. -/
def append (out : ByteArray) (value : Value) : ByteArray :=
  let out := value.cv.appendWireBytes out
  let out := value.nullifier.appendWireBytes out
  let out := value.rk.appendWireBytes out
  let out := value.cmx.appendWireBytes out
  let out := value.ephemeralKey.appendWireBytes out
  let out := out.fastAppend value.encCiphertext
  out.fastAppend value.outCiphertext

/-- Checked action encoding accepts only the two fixed ciphertext widths. -/
def encode (value : Value) : Option ByteArray :=
  if value.WellFormed then some (append ByteArray.empty value) else none

end Action

namespace Tail

/-- Read one externally counted action authorization signature without copying it. -/
def readActionSig (cursor : Cursor) : Except DecodeError (Span × Cursor) :=
  readBytes actionSigBytes cursor

/-- Read the raw V5 Orchard tail selected by a known nonzero action count.
`proofBudget` is an operational bound only; the decoded proof length is always
its actual canonical CompactSize value. -/
def read (actionBudget proofBudget actionCount : Nat) (cursor : Cursor) :
    Except DecodeError (View × Cursor) := do
  let (rawFlags, afterFlags) ← readLE 1 cursor
  let (balance, afterBalance) ← readI64 afterFlags
  let (anchor, afterAnchor) ← readHash32 afterBalance
  let (proofLength, afterProofLength) ← readCompactSize64 afterAnchor
  let (proof, afterProof) ← readBytes proofLength afterProofLength
  if !(proofLength ≤ proofBudget) then
    throw .resourceRefused
  let (actionSigs, afterActionSigs) ←
    readCountedBody actionSigBytes actionBudget actionCount readActionSig
      (fun _ error => error) id afterProof
  let (bindingSig, next) ← readBytes bindingSigBytes afterActionSigs
  pure
    ({ span := { start := cursor.position, stop := next.position }
       flags := UInt8.ofNat rawFlags
       flagsSpan := { start := cursor.position, stop := afterFlags.position }
       balance := balance
       balanceSpan := { start := afterFlags.position, stop := afterBalance.position }
       anchor := anchor
       anchorSpan := { start := afterBalance.position, stop := afterAnchor.position }
       proofLengthSpan := { start := afterAnchor.position, stop := afterProofLength.position }
       proof := proof
       actionSigs := actionSigs
       bindingSig := bindingSig }, next)

/-- Append a present V5 Orchard tail in source order. -/
def append (out : ByteArray) (value : Value) : ByteArray :=
  let out := appendLE out 1 value.flags.toNat
  let out := appendI64 out value.balance
  let out := value.anchor.appendWireBytes out
  let out := appendVarBytes out value.proof
  let out := appendElements (fun destination signature => destination.fastAppend signature) out value.actionSigs
  out.fastAppend value.bindingSig

end Tail

/-- Read a bounded raw V5 Orchard region. Counts and proof lengths are checked
against caller-supplied resource budgets, never against contextual admission rules. -/
def read (actionBudget proofBudget : Nat) (cursor : Cursor) : Except DecodeError (View × Cursor) := do
  let (actions, afterActions) ← readCounted Action.wireBytes actionBudget Action.read cursor
  match actions with
  | [] =>
      pure
        ({ span := { start := cursor.position, stop := afterActions.position }
           actions := actions
           tail := none }, afterActions)
  | _ :: _ =>
      let (tail, next) ← Tail.read actionBudget proofBudget actions.length afterActions
      pure
        ({ span := { start := cursor.position, stop := next.position }
           actions := actions
           tail := some tail }, next)

/-- Append a materialized V5 Orchard region. Well-formed values select the tail
exactly when actions are nonempty. -/
def append (out : ByteArray) (value : Value) : ByteArray :=
  let out := appendCounted out Action.append value.actions
  match value.tail with
  | none => out
  | some tail => Tail.append out tail

/-- Checked V5 Orchard-region encoding. -/
def encode (value : Value) : Option ByteArray :=
  if value.WellFormed then some (append ByteArray.empty value) else none

end Zcash.Pools.Orchard.WireV5
