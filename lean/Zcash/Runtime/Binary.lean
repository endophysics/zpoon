module

public import Zcash.Transaction.Spec

public section

namespace Zcash.Runtime.Binary

open Zcash.Types Zcash.Transaction

/-- Transport limits for BZCQ/BZCR v1. They do not define consensus limits. -/
def maxFileBytes : Nat := 1_048_576
def maxRecords : Nat := 256
def maxTransactions : Nat := 1_024
def maxInputsPerTransaction : Nat := 1_024
def maxTotalInputs : Nat := 16_384

/-- Every malformed request is classified before any semantic result is produced. -/
inductive ProtocolError where
  | fileTooLarge
  | truncated
  | badMagic
  | unsupportedVersion
  | unsupportedOperation
  | emptyBatch
  | tooManyRecords
  | recordTooLarge
  | duplicateId
  | trailingBytes
  | tooManyTransactions
  | tooManyInputs
  | tooManyTotalInputs
  | echoResponseTooLarge
  | responseTooLarge
  | invalidField
  | tooManyItems
deriving Repr, DecidableEq

/-- Stable diagnostic text for the worker's deliberate protocol-rejection channel. -/
def ProtocolError.message : ProtocolError → String
  | .fileTooLarge => "file exceeds maximum size"
  | .truncated => "truncated envelope"
  | .badMagic => "bad request magic"
  | .unsupportedVersion => "unsupported version"
  | .unsupportedOperation => "unsupported operation"
  | .emptyBatch => "empty batch"
  | .tooManyRecords => "too many records"
  | .recordTooLarge => "record payload exceeds maximum size"
  | .duplicateId => "duplicate record id"
  | .trailingBytes => "trailing bytes"
  | .tooManyTransactions => "too many transactions"
  | .tooManyInputs => "too many transaction inputs"
  | .tooManyTotalInputs => "too many batch inputs"
  | .echoResponseTooLarge => "echo response exceeds maximum size"
  | .responseTooLarge => "response exceeds maximum size"
  | .invalidField => "noncanonical or invalid payload field"
  | .tooManyItems => "too many payload items"

private def responseMagic : ByteArray := ([0x42, 0x5a, 0x43, 0x52] : List UInt8).toByteArray

/-- A checked cursor whose limit permits sub-payload parsing without copying it. -/
structure Cursor where
  bytes : ByteArray
  position : Nat
  limit : Nat

private def Cursor.remaining (cursor : Cursor) : Nat :=
  cursor.limit - cursor.position

private def Cursor.atEnd (cursor : Cursor) : Bool :=
  cursor.position == cursor.limit

private def Cursor.advance (cursor : Cursor) (count : Nat) : Option Cursor :=
  if count ≤ cursor.remaining then
    some { cursor with position := cursor.position + count }
  else
    none

private def Cursor.takeByte (cursor : Cursor) : Option (UInt8 × Cursor) :=
  if cursor.position < cursor.limit then
    match cursor.bytes[cursor.position]? with
    | some byte => some (byte, { cursor with position := cursor.position + 1 })
    | none => none
  else
    none

private def takeByte (cursor : Cursor) : Except ProtocolError (UInt8 × Cursor) :=
  match cursor.takeByte with
  | some result => .ok result
  | none => .error .truncated

private def takeCursorBytes (cursor : Cursor) (count : Nat) : Except ProtocolError Cursor :=
  match cursor.advance count with
  | some next => .ok next
  | none => .error .truncated

private def takeHash32 (cursor : Cursor) : Except ProtocolError (Hash32 × Cursor) := do
  let next ← takeCursorBytes cursor 32
  if next.position > cursor.bytes.size then throw .truncated
  let mut value := 0
  for i in [:32] do
    value := (value <<< 8) + cursor.bytes[cursor.position + 31 - i]!.toNat
  pure (BitVec.ofNat 256 value, next)

private def u32OfLE (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat (b0.toNat + 256 * b1.toNat + 65_536 * b2.toNat + 16_777_216 * b3.toNat)

/-- Decode four little-endian bytes without allocating intermediate byte arrays. -/
def takeU32 (cursor : Cursor) : Except ProtocolError (UInt32 × Cursor) := do
  let (b0, cursor) ← takeByte cursor
  let (b1, cursor) ← takeByte cursor
  let (b2, cursor) ← takeByte cursor
  let (b3, cursor) ← takeByte cursor
  pure (u32OfLE b0 b1 b2 b3, cursor)

private def u32LE (value : UInt32) : ByteArray :=
  let n := value.toNat
  [UInt8.ofNat n, UInt8.ofNat (n / 256), UInt8.ofNat (n / 65_536), UInt8.ofNat (n / 16_777_216)].toByteArray

private def expectMagic (cursor : Cursor) : Except ProtocolError Cursor := do
  let (b0, cursor) ← takeByte cursor
  let (b1, cursor) ← takeByte cursor
  let (b2, cursor) ← takeByte cursor
  let (b3, cursor) ← takeByte cursor
  if b0 == 0x42 && b1 == 0x5a && b2 == 0x43 && b3 == 0x51 then
    pure cursor
  else
    throw .badMagic

/-- A request record retains only raw input fields; no host-derived validity bit exists. -/
inductive Payload where
  | echo (source : ByteArray) (offset length : Nat)
  | coinbase (block : BlockView)

structure RequestRecord where
  identifier : UInt32
  payload : Payload

structure Request where
  operation : UInt32
  digest : Hash32
  records : List RequestRecord

/-- Output is a bounded source slice, copied directly into the final response once. -/
inductive ResponseOutput where
  | empty
  | sourceSlice (source : ByteArray) (offset length : Nat)

structure ResponseRecord where
  identifier : UInt32
  resultCode : UInt32
  output : ResponseOutput

structure Response where
  operation : UInt32
  digest : Hash32
  records : List ResponseRecord

private structure InputsDecoded where
  inputs : List OutPoint
  cursor : Cursor

private structure TransactionsDecoded where
  transactions : List TransactionView
  cursor : Cursor
  inputCount : Nat

private def decodeInputs : Nat → Cursor → Except ProtocolError InputsDecoded
  | 0, cursor => pure { inputs := [], cursor }
  | remaining + 1, cursor => do
      let (hash, cursor) ← takeHash32 cursor
      let (index, cursor) ← takeU32 cursor
      let decoded ← decodeInputs remaining cursor
      pure {
        inputs := { hash, index } :: decoded.inputs
        cursor := decoded.cursor
      }

private def decodeTransactions : Nat → Cursor → Nat → Except ProtocolError TransactionsDecoded
  | 0, cursor, _ => pure { transactions := [], cursor, inputCount := 0 }
  | remaining + 1, cursor, remainingInputBudget => do
      let (wireCount, cursor) ← takeU32 cursor
      let inputCount := wireCount.toNat
      if maxInputsPerTransaction < inputCount then
        throw .tooManyInputs
      if remainingInputBudget < inputCount then
        throw .tooManyTotalInputs
      let inputs ← decodeInputs inputCount cursor
      let decoded ← decodeTransactions remaining inputs.cursor (remainingInputBudget - inputCount)
      pure {
        transactions := { transparentInputs := inputs.inputs } :: decoded.transactions
        cursor := decoded.cursor
        inputCount := inputCount + decoded.inputCount
      }

private def decodeCoinbasePayload (cursor : Cursor) (remainingInputBudget : Nat) :
    Except ProtocolError (BlockView × Nat) := do
  let (wireCount, cursor) ← takeU32 cursor
  let transactionCount := wireCount.toNat
  if maxTransactions < transactionCount then
    throw .tooManyTransactions
  let decoded ← decodeTransactions transactionCount cursor remainingInputBudget
  if decoded.cursor.atEnd then
    pure ({ transactions := decoded.transactions }, decoded.inputCount)
  else
    throw .trailingBytes

private def decodeRecord (operation : UInt32) (cursor : Cursor) (remainingInputBudget : Nat) :
    Except ProtocolError (RequestRecord × Cursor × Nat) := do
  let (identifier, cursor) ← takeU32 cursor
  let (wireLength, cursor) ← takeU32 cursor
  let length := wireLength.toNat
  if maxFileBytes < length then
    throw .recordTooLarge
  let payloadStart := cursor.position
  let cursor ← takeCursorBytes cursor length
  if operation = 0 then
    pure ({ identifier, payload := .echo cursor.bytes payloadStart length }, cursor, 0)
  else
    let payloadCursor := { bytes := cursor.bytes, position := payloadStart, limit := cursor.position }
    let (block, inputCount) ← decodeCoinbasePayload payloadCursor remainingInputBudget
    pure ({ identifier, payload := .coinbase block }, cursor, inputCount)

private def decodeRecords : UInt32 → Nat → Cursor → List UInt32 → Nat →
    Except ProtocolError (List RequestRecord × Cursor)
  | _, 0, cursor, _, _ => pure ([], cursor)
  | operation, remaining + 1, cursor, seen, remainingInputBudget => do
      let (record, cursor, inputCount) ← decodeRecord operation cursor remainingInputBudget
      if seen.contains record.identifier then
        throw .duplicateId
      let decoded ← decodeRecords operation remaining cursor (record.identifier :: seen)
        (remainingInputBudget - inputCount)
      pure (record :: decoded.1, decoded.2)

/-- Strict BZCQ v1 decoding with all declared caps and complete consumption. -/
def decodeRequest (input : ByteArray) : Except ProtocolError Request := do
  if maxFileBytes < input.size then
    throw .fileTooLarge
  let start := { bytes := input, position := 0, limit := input.size }
  let cursor ← expectMagic start
  let (version, cursor) ← takeU32 cursor
  if version != 1 then
    throw .unsupportedVersion
  let (operation, cursor) ← takeU32 cursor
  if operation != 0 && operation != 1 then
    throw .unsupportedOperation
  let (digest, cursor) ← takeHash32 cursor
  let (wireCount, cursor) ← takeU32 cursor
  let recordCount := wireCount.toNat
  if recordCount = 0 then
    throw .emptyBatch
  if maxRecords < recordCount then
    throw .tooManyRecords
  if operation = 0 ∧ maxFileBytes < input.size + 4 * recordCount then
    throw .echoResponseTooLarge
  let (records, cursor) ← decodeRecords operation recordCount cursor [] maxTotalInputs
  if cursor.atEnd then
    pure { operation, digest, records }
  else
    throw .trailingBytes

private def executeRecordWith (checker : BlockView → LayoutResult)
    (record : RequestRecord) : ResponseRecord :=
  match record.payload with
  | .echo source offset length =>
      { identifier := record.identifier, resultCode := 0, output := .sourceSlice source offset length }
  | .coinbase block =>
      { identifier := record.identifier, resultCode := (checker block).code, output := .empty }

private def appendOutput (destination : ByteArray) : ResponseOutput → ByteArray
  | .empty => destination
  | .sourceSlice source offset length => source.copySlice offset destination destination.size length false

private def appendResponseRecord (destination : ByteArray) (record : ResponseRecord) : ByteArray :=
  appendOutput
    (destination ++ u32LE record.identifier ++ u32LE record.resultCode ++ u32LE (match record.output with
      | .empty => 0
      | .sourceSlice _ _ length => UInt32.ofNat length))
    record.output

private def encodeResponse (response : Response) : Except ProtocolError ByteArray :=
  let header :=
    Hash32.appendWireBytes (responseMagic ++ u32LE 1 ++ u32LE response.operation) response.digest ++
      u32LE (UInt32.ofNat response.records.length)
  let bytes := response.records.foldl appendResponseRecord header
  if maxFileBytes < bytes.size then
    .error .responseTooLarge
  else
    .ok bytes

/-- Execute BZCQ request records with the supplied Lean rule and create a BZCR response. -/
def processWith (checker : BlockView → LayoutResult) (input : ByteArray) :
    Except ProtocolError ByteArray := do
  let request ← decodeRequest input
  let records := request.records.map (executeRecordWith checker)
  encodeResponse { operation := request.operation, digest := request.digest, records }

end Zcash.Runtime.Binary
