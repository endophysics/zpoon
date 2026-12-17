module

public import Zcash.Runtime.Binary
public import Zcash.Encoding.Fields.Exec
public import Zcash.Transaction.ContextExec
public import Zcash.Accounting.Exec

public section

namespace Zcash.Runtime.ContextProtocol

open Zcash.Network Zcash.Accounting Zcash.Encoding Zcash.Transaction.Context

/-- The context envelope is independent of the layout envelope. See `Zcash.Runtime.Binary.maxFileBytes`. -/
def maxFrameBytes : Nat := 4_194_304


abbrev Cursor := Fields.Cursor
abbrev ProtocolError := Zcash.Runtime.Binary.ProtocolError

/-- Context transport outcomes contain exact decoded fields, not host-derived validity bits. -/
inductive Output where
  | empty
  | amount (value : Int)
  | compact (value consumed : Nat)
  | activation (upgrade : Upgrade) (height : UInt32)
  | transparent (value : Int) (source : ByteArray) (offset length consumed : Nat)

structure Evaluation where
  outcome : CheckOutcome
  output : Output := .empty

private def reject : Evaluation := { outcome := .reject }
private def unsupported : Evaluation := { outcome := .unsupported }

def accepted (output : Output := .empty) : Evaluation := { outcome := .accept, output }

private def readU8 (cursor : Cursor) : Except Fields.DecodeError (UInt8 × Cursor) := do
  let (value, next) ← Fields.readLE 1 cursor
  pure (UInt8.ofNat value, next)

private def readU32 (cursor : Cursor) : Except Fields.DecodeError (UInt32 × Cursor) := do
  let (value, next) ← Fields.readLE 4 cursor
  pure (UInt32.ofNat value, next)

private def finish (cursor : Cursor) : Except Fields.DecodeError Unit :=
  if cursor.position = cursor.limit then .ok () else .error .trailingBytes

private def readInts : Nat → Cursor → List Int → Except Fields.DecodeError (List Int × Cursor)
  | 0, cursor, reversed => .ok (reversed.reverse, cursor)
  | remaining + 1, cursor, reversed => do
      let (value, next) ← Fields.readI64 cursor
      readInts remaining next (value :: reversed)

private def readSequences : Nat → Cursor → List UInt32 →
    Except Fields.DecodeError (List UInt32 × Cursor)
  | 0, cursor, reversed => .ok (reversed.reverse, cursor)
  | remaining + 1, cursor, reversed => do
      let (value, next) ← readU32 cursor
      readSequences remaining next (value :: reversed)

/-- Decode the declared accounting projection; it is not a complete transaction parser. -/
def decodeAccounting (cursor : Cursor) : Except Fields.DecodeError AccountingInput := do
  let (network, cursor) ← readU8 cursor
  let (height, cursor) ← readU32 cursor
  let (fees, cursor) ← Fields.readI64 cursor
  let (subsidy, cursor) ← Fields.readI64 cursor
  let (deferred, cursor) ← Fields.readI64 cursor
  let (count, cursor) ← readU32 cursor
  if cursor.limit - cursor.position < count.toNat * 8 + 24 then
    throw .truncated
  let (transparent, cursor) ← readInts count.toNat cursor []
  let (sapling, cursor) ← Fields.readI64 cursor
  let (orchard, cursor) ← Fields.readI64 cursor
  let (ironwood, cursor) ← Fields.readI64 cursor
  finish cursor
  pure { network, height, fees, subsidy, deferred, transparent, sapling, orchard, ironwood }

/-- Explicit supplied context; no process clock or hidden parent-state lookup is used. -/
def decodeTiming (cursor : Cursor) : Except Fields.DecodeError TimingInput := do
  let (mode, cursor) ← readU8 cursor
  let (network, cursor) ← readU8 cursor
  let (flags, cursor) ← readU8 cursor
  let (height, cursor) ← readU32 cursor
  let (blockTime, cursor) ← readU32 cursor
  let (version, cursor) ← readU8 cursor
  let (branch, cursor) ← readU32 cursor
  let (lockTime, cursor) ← readU32 cursor
  let (expiry, cursor) ← readU32 cursor
  let (count, cursor) ← readU32 cursor
  if cursor.limit - cursor.position < count.toNat * 4 then
    throw .truncated
  let (sequences, cursor) ← readSequences count.toNat cursor []
  finish cursor
  pure { mode, network, flags, height, blockTime, version, branch, lockTime, expiry, sequences }

private def decodeConstraint (cursor : Cursor) : Except Fields.DecodeError (Bool × Cursor) := do
  let (constraint, cursor) ← readU8 cursor
  if constraint = 0 then pure (false, cursor)
  else if constraint = 1 then pure (true, cursor)
  else throw .outOfRange

private def scalar (operation : UInt32) (cursor : Cursor) : Except Fields.DecodeError Output := do
  if operation = 1 || operation = 8 then
    let (value, next) ← if operation = 1 then Fields.readCompactSize cursor else Fields.readCompactSize64 cursor
    pure (.compact value (next.position - cursor.position))
  else if operation = 2 then
    let (signed, cursor) ← decodeConstraint cursor
    let (value, cursor) ← Fields.readAmount signed cursor
    finish cursor
    pure (.amount value)
  else if operation = 3 then
    let (signed, cursor) ← decodeConstraint cursor
    let (operator, cursor) ← readU8 cursor
    let (lhs, cursor) ← Fields.readI64 cursor
    let (rhs, cursor) ← Fields.readI64 cursor
    finish cursor
    let result ← if operator = 0 then
      match checkedAdd signed lhs rhs with
      | some value => pure value
      | none => throw Fields.DecodeError.outOfRange
    else if operator = 1 then
      match checkedSub signed lhs rhs with
      | some value => pure value
      | none => throw Fields.DecodeError.outOfRange
    else
      throw Fields.DecodeError.outOfRange
    pure (.amount result)
  else
    let decoded ← Fields.readOutput cursor
    pure (.transparent decoded.value decoded.next.bytes decoded.scriptOffset decoded.scriptLength
      (decoded.next.position - cursor.position))

/- Contextual activation classification is operation-scoped: bounded height precedes
selected-network support and does not state whole-transaction consensus order. -/

/-- Actual pure candidate decisions used by the production native context worker. -/
def evaluate (operation : UInt32) (cursor : Cursor) : Evaluation :=
  if operation = 1 || operation = 2 || operation = 3 || operation = 4 || operation = 8 then
    match scalar operation cursor with
    | .ok output => accepted output
    | .error _ => reject
  else if operation = 5 then
    match (do
      let (network, cursor) ← readU8 cursor
      let (height, cursor) ← readU32 cursor
      finish cursor
      pure (network, height) : Except Fields.DecodeError (UInt8 × UInt32)) with
    | .error _ => reject
    | .ok (network, height) =>
        if height.toNat > 2147483647 then reject
        else if network = 0 then
          let upgrade := selectUpgrade .mainnet height
          accepted (.activation upgrade (activationHeight .mainnet upgrade))
        else if network = 1 then
          let upgrade := selectUpgrade .testnet height
          accepted (.activation upgrade (activationHeight .testnet upgrade))
        else unsupported
  else if operation = 6 then
    match decodeAccounting cursor with
    | .ok input => { outcome := checkAccounting input }
    | .error _ => reject
  else if operation = 7 then
    match decodeTiming cursor with
    | .ok input => { outcome := checkTiming input }
    | .error _ => reject
  else unsupported

private def pushLE : Nat → Nat → ByteArray → ByteArray
  | 0, _, bytes => bytes
  | count + 1, value, bytes =>
      pushLE count (value / 256) (bytes.push (UInt8.ofNat (value % 256)))

private def pushU32 (bytes : ByteArray) (value : UInt32) : ByteArray :=
  pushLE 4 value.toNat bytes

private def signedBits (value : Int) : Nat :=
  if value < 0 then (value + 18446744073709551616).toNat else value.toNat

private def Output.size : Output → Nat
  | .empty => 0
  | .amount _ => 8
  | .compact _ _ => 12
  | .activation _ _ => 13
  | .transparent _ _ _ length _ => 16 + length

private def appendOutput (bytes : ByteArray) : Output → ByteArray
  | .empty => bytes
  | .amount value => pushLE 8 (signedBits value) bytes
  | .compact value consumed => pushLE 4 consumed (pushLE 8 value bytes)
  | .activation upgrade height =>
      let bytes := pushU32 (pushU32 bytes upgrade.code) height
      match branchId upgrade with
      | none => pushU32 (bytes.push 0) 0
      | some branch => pushU32 (bytes.push 1) branch
  | .transparent value source offset length consumed =>
      let withMetadata := pushLE 4 length (pushLE 8 (signedBits value) bytes)
      let bytes := source.copySlice offset withMetadata withMetadata.size length false
      pushLE 4 consumed bytes

private structure Record where
  identifier : UInt32
  operation : UInt32
  cursor : Cursor

private def frameU32 (cursor : Cursor) : Except ProtocolError (UInt32 × Cursor) :=
  match readU32 cursor with
  | .ok result => .ok result
  | .error _ => .error .truncated

private def advance (cursor : Cursor) (length : Nat) : Except ProtocolError Cursor :=
  if cursor.position ≤ cursor.limit ∧ cursor.limit ≤ cursor.bytes.size ∧
      length ≤ cursor.limit - cursor.position then
    .ok { cursor with position := cursor.position + length }
  else .error .truncated

private def decodeRecords : Nat → Cursor → List UInt32 → Except ProtocolError (List Record × Cursor)
  | 0, cursor, _ => .ok ([], cursor)
  | count + 1, cursor, seen => do
      let (identifier, cursor) ← frameU32 cursor
      let (operation, cursor) ← frameU32 cursor
      let (length, cursor) ← frameU32 cursor
      if seen.contains identifier then throw .duplicateId
      let next ← advance cursor length.toNat
      let record : Record := {
        identifier
        operation
        cursor := { cursor with limit := next.position }
      }
      let (later, last) ← decodeRecords count next (identifier :: seen)
      pure (record :: later, last)

private def appendRecord (dispatch : UInt32 → Cursor → Evaluation) (bytes : ByteArray)
    (record : Record) : Except ProtocolError ByteArray := do
  let result := dispatch record.operation record.cursor
  let output := if result.outcome = .accept then result.output else .empty
  let length := output.size
  if maxFrameBytes < bytes.size + 12 + length then throw .responseTooLarge
  let bytes := pushLE 4 length (pushU32 (pushU32 bytes record.identifier) result.outcome.code)
  pure (appendOutput bytes output)

/-- Strict contextual framing with opaque identity, bounded batches and exact outer consumption. -/
def processWith (dispatch : UInt32 → Cursor → Evaluation) (input : ByteArray) :
    Except ProtocolError ByteArray := do
  if maxFrameBytes < input.size then throw .fileTooLarge
  let cursor := { bytes := input, position := 0, limit := input.size : Cursor }
  let (magic, cursor) ← frameU32 cursor
  if magic != 0x51505a42 then throw .badMagic
  let (version, cursor) ← frameU32 cursor
  if version != 1 then throw .unsupportedVersion
  let cursor ← advance cursor 32
  let (count, cursor) ← frameU32 cursor
  if count = 0 then throw .emptyBatch
  if Zcash.Runtime.Binary.maxRecords < count.toNat then throw .tooManyRecords
  let (records, last) ← decodeRecords count.toNat cursor []
  if last.position != last.limit then throw .trailingBytes
  let header := input.copySlice 4 (pushU32 ByteArray.empty 0x52505a42) 4 40 false
  records.foldlM (appendRecord dispatch) header

/-- Production dispatch is a concrete total definition, not a selectable mutant mode. -/
def process (input : ByteArray) : Except ProtocolError ByteArray :=
  processWith evaluate input

end Zcash.Runtime.ContextProtocol
