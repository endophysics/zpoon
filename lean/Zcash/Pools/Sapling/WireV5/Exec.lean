module

public import Zcash.Encoding.Fields.CompositionExec
public import Zcash.Encoding.Words.Exec
public import Zcash.Pools.Sapling.WireV5.Spec

@[expose] public section

namespace Zcash.Pools.Sapling.WireV5

open Zcash.Encoding.Fields Zcash.Encoding.Words Zcash.Types

namespace Spend

/-- Read one V5 Sapling spend effect without allocating any authorization bytes. -/
def read (cursor : Cursor) : Except DecodeError (View × Cursor) := do
  if !(wireBytes ≤ cursor.remaining) then
    throw .truncated
  let (cv, afterCv) ← readHash32 cursor
  let (nullifier, afterNullifier) ← readHash32 afterCv
  let (rk, next) ← readHash32 afterNullifier
  pure ({ span := { start := cursor.position, stop := next.position }, cv, nullifier, rk }, next)

@[no_expose]
def append (out : ByteArray) (value : Value) : ByteArray :=
  let out := value.cv.appendWireBytes out
  let out := value.nullifier.appendWireBytes out
  value.rk.appendWireBytes out

end Spend

namespace Output

/-- Read one V5 Sapling output effect without allocating either ciphertext. -/
def read (cursor : Cursor) : Except DecodeError (View × Cursor) := do
  if !(wireBytes ≤ cursor.remaining) then
    throw .truncated
  let (cv, afterCv) ← readHash32 cursor
  let (cmu, afterCmu) ← readHash32 afterCv
  let (ephemeralKey, afterEphemeral) ← readHash32 afterCmu
  let afterEnc ← consume encCiphertextBytes afterEphemeral
  let next ← consume outCiphertextBytes afterEnc
  pure ({ span := { start := cursor.position, stop := next.position }, cv, cmu, ephemeralKey }, next)

@[no_expose]
def append (out : ByteArray) (value : Value) : ByteArray :=
  let out := value.cv.appendWireBytes out
  let out := value.cmu.appendWireBytes out
  let out := value.ephemeralKey.appendWireBytes out
  let out := out.fastAppend value.encCiphertext
  out.fastAppend value.outCiphertext

end Output

/-- Read a fixed-width opaque source span without materializing its bytes. -/
def readFixed (width : Nat) (cursor : Cursor) : Except DecodeError (Span × Cursor) :=
  readBytes width cursor

private def appendFixed (out : ByteArray) (values : List ByteArray) : ByteArray :=
  appendElements appendBytes out values

private def appendAuthorizations (out : ByteArray) (value : Value) : ByteArray :=
  let out := appendFixed out value.spendProofs
  let out := appendFixed out value.spendAuthSigs
  appendFixed out value.outputProofs

/-- Read the standalone V5 Sapling region under explicit operational effect caps.
The external authorization arrays are bounded by the already decoded effect counts. -/
def read (maxSpends maxOutputs : Nat) (cursor : Cursor) : Except DecodeError (View × Cursor) := do
  let (spends, afterSpends) ← readCounted Spend.wireBytes maxSpends Spend.read cursor
  let (outputs, afterOutputs) ← readCounted Output.wireBytes maxOutputs Output.read afterSpends
  match spends, outputs with
  | [], [] =>
      let view : View := { span := { start := cursor.position, stop := afterOutputs.position }, spends := spends, outputs := outputs, balance := none, anchor := none, spendProofs := [], spendAuthSigs := [], outputProofs := [], bindingSig := none }
      pure (view, afterOutputs)
  | _, _ =>
      let (balance, afterBalance) ← readI64 afterOutputs
      let balanceSpan := { start := afterOutputs.position, stop := afterBalance.position }
      let (anchor, afterAnchor) ←
        match spends with
        | [] => pure (none, afterBalance)
        | _ :: _ =>
            let (anchor, afterAnchor) ← readHash32 afterBalance
            pure (some (anchor, { start := afterBalance.position, stop := afterAnchor.position }), afterAnchor)
      let (spendProofs, afterSpendProofs) ← readCountedBody proofBytes maxSpends spends.length
        (readFixed proofBytes) (fun _ error => error) id afterAnchor
      let (spendAuthSigs, afterSpendAuthSigs) ← readCountedBody spendAuthSigBytes maxSpends spends.length
        (readFixed spendAuthSigBytes) (fun _ error => error) id afterSpendProofs
      let (outputProofs, afterOutputProofs) ← readCountedBody proofBytes maxOutputs outputs.length
        (readFixed proofBytes) (fun _ error => error) id afterSpendAuthSigs
      let (bindingSig, next) ← readFixed bindingSigBytes afterOutputProofs
      let view : View := { span := { start := cursor.position, stop := next.position }, spends := spends, outputs := outputs, balance := some (balance, balanceSpan), anchor := anchor, spendProofs := spendProofs, spendAuthSigs := spendAuthSigs, outputProofs := outputProofs, bindingSig := some bindingSig }
      pure (view, next)

/-- Append a V5 Sapling region. `encode` below exposes the checked public boundary;
this primitive is the allocation-conscious writer used once a value is known well formed. -/
@[no_expose]
def append (out : ByteArray) (value : Value) : ByteArray :=
  let out := appendCounted out Spend.append value.spends
  let out := appendCounted out Output.append value.outputs
  match value.spends, value.outputs with
  | [], [] => out
  | [], _ :: _ =>
      match value.balance, value.bindingSig with
      | some balance, some bindingSig =>
          (appendAuthorizations (appendI64 out balance) value).fastAppend bindingSig
      | _, _ => out
  | _ :: _, _ =>
      match value.balance, value.anchor, value.bindingSig with
      | some balance, some anchor, some bindingSig =>
          let out := anchor.appendWireBytes (appendI64 out balance)
          (appendAuthorizations out value).fastAppend bindingSig
      | _, _, _ => out

/-- Checked V5 Sapling encoding rejects inconsistent cardinalities, presences,
fixed widths, signed balance range, and count-domain overflows. -/
def encode (value : Value) : Option ByteArray :=
  if value.WellFormed then some (append ByteArray.empty value) else none

end Zcash.Pools.Sapling.WireV5
