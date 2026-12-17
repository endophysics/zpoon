module

public import Zcash.Runtime.Binary
public import Zcash.Encoding.Fields.Exec
public import Zcash.Validation.Seeded.Exec
public import Zcash.Chain.Seeded.Exec

public section

namespace Zcash.Runtime.Transparent.Protocol

open Zcash.Types Zcash.Pools.Transparent Zcash.Validation.Seeded

/-- Operational bounds on this private protocol; not Zcash consensus limits. -/
def maxFrameBytes : Nat := 4_194_304
private def maxItems : Nat := 32_768
abbrev ProtocolError := Zcash.Runtime.Binary.ProtocolError
private abbrev Cursor := Zcash.Encoding.Fields.Cursor
private abbrev Decoder := StateT Cursor (Except ProtocolError)

private def readNat (width : Nat) : Decoder Nat := fun cursor =>
  match Zcash.Encoding.Fields.readLE width cursor with
  | .ok result => .ok result
  | .error _ => .error .truncated

private def takeBytes (count : Nat) : Decoder ByteArray := do
  let cursor ← get
  if cursor.position ≤ cursor.limit ∧ cursor.limit ≤ cursor.bytes.size ∧
      count ≤ cursor.limit - cursor.position then
    set { cursor with position := cursor.position + count }
    pure (cursor.bytes.extract cursor.position (cursor.position + count))
  else
    throw .truncated

private def pushLE : Nat → Nat → ByteArray → ByteArray
  | 0, _, bytes => bytes
  | count + 1, value, bytes =>
      pushLE count (value / 256) (bytes.push (UInt8.ofNat (value % 256)))

/-- Local binary field codec. Struct instances retain the declared field order. -/
private class Binary (α : Type) where
  read : Decoder α
  write : α → ByteArray → ByteArray
  size : α → Nat

private instance : Binary UInt8 where
  read := UInt8.ofNat <$> readNat 1
  write value bytes := bytes.push value
  size _ := 1

private instance : Binary UInt32 where
  read := UInt32.ofNat <$> readNat 4
  write value bytes := pushLE 4 value.toNat bytes
  size _ := 4

private instance : Binary UInt64 where
  read := UInt64.ofNat <$> readNat 8
  write value bytes := pushLE 8 value.toNat bytes
  size _ := 8

private instance : Binary Hash32 where
  read := BitVec.ofNat 256 <$> readNat 32
  write value bytes := pushLE 32 value.toNat bytes
  size _ := 32

private instance : Binary Int where
  read := Zcash.Encoding.Fields.signedI64FromWord <$> readNat 8
  write value bytes :=
    let bits := if value < 0 then (value + 18446744073709551616).toNat else value.toNat
    pushLE 8 bits bytes
  size _ := 8

private instance : Binary Bool where
  read := do
    match ← readNat 1 with
    | 0 => pure false
    | 1 => pure true
    | _ => throw .invalidField
  write value bytes := bytes.push (if value then 1 else 0)
  size _ := 1

private instance : Binary ByteArray where
  read := do
    let count ← readNat 4
    takeBytes count
  write value bytes :=
    let bytes := pushLE 4 value.size bytes
    value.copySlice 0 bytes bytes.size value.size false
  size value := 4 + value.size

private instance [Binary α] : Binary (Option α) where
  read := do
    match ← readNat 1 with
    | 0 => pure none
    | 1 => some <$> Binary.read
    | _ => throw .invalidField
  write value bytes :=
    match value with
    | none => bytes.push 0
    | some value => Binary.write value (bytes.push 1)
  size value :=
    match value with
    | none => 1
    | some value => 1 + Binary.size value

private def readItems [Binary α] : Nat → Decoder (List α)
  | 0 => pure []
  | count + 1 => do
      let value ← Binary.read
      let rest ← readItems count
      pure (value :: rest)

private instance [Binary α] : Binary (List α) where
  read := do
    let count ← readNat 4
    if maxItems < count then throw .tooManyItems
    let cursor ← get
    if cursor.limit - cursor.position < count then throw .truncated
    readItems count
  write values bytes := Id.run do
    let start := bytes.size
    let mut bytes := pushLE 4 0 bytes
    let mut count := 0
    for value in values do
      bytes := Binary.write value bytes
      count := count + 1
    for offset in [:4] do
      bytes := bytes.set! (start + offset) (UInt8.ofNat (count % 256))
      count := count / 256
    return bytes
  size values := values.foldl (fun size value => size + Binary.size value) 4

private instance : Binary OutPoint where
  read := do
    let hash : Hash32 ← Binary.read
    let index : UInt32 ← Binary.read
    pure { hash, index }
  write value bytes :=
    let bytes := Binary.write value.hash bytes
    let bytes := Binary.write value.index bytes
    bytes
  size value := Binary.size value.hash + Binary.size value.index

private instance : Binary Output where
  read := do
    let value : Int ← Binary.read
    let script : ByteArray ← Binary.read
    pure { value, script }
  write value bytes :=
    let bytes := Binary.write value.value bytes
    let bytes := Binary.write value.script bytes
    bytes
  size value := Binary.size value.value + Binary.size value.script

private instance : Binary Utxo where
  read := do
    let output : Output ← Binary.read
    let height : UInt32 ← Binary.read
    let coinbase : Bool ← Binary.read
    pure { output, height, coinbase }
  write value bytes :=
    let bytes := Binary.write value.output bytes
    let bytes := Binary.write value.height bytes
    let bytes := Binary.write value.coinbase bytes
    bytes
  size value := Binary.size value.output + Binary.size value.height + Binary.size value.coinbase

private instance : Binary ParentId where
  read := do
    let network : UInt8 ← Binary.read
    let blockHash : Hash32 ← Binary.read
    let height : UInt32 ← Binary.read
    let commitment : Hash32 ← Binary.read
    let generation : UInt64 ← Binary.read
    pure { network, blockHash, height, commitment, generation }
  write value bytes :=
    let bytes := Binary.write value.network bytes
    let bytes := Binary.write value.blockHash bytes
    let bytes := Binary.write value.height bytes
    let bytes := Binary.write value.commitment bytes
    let bytes := Binary.write value.generation bytes
    bytes
  size value := Binary.size value.network + Binary.size value.blockHash + Binary.size value.height + Binary.size value.commitment + Binary.size value.generation

private instance : Binary ReadEntry where
  read := do
    let point : OutPoint ← Binary.read
    let value : Option Utxo ← Binary.read
    pure { point, value }
  write value bytes :=
    let bytes := Binary.write value.point bytes
    let bytes := Binary.write value.value bytes
    bytes
  size value := Binary.size value.point + Binary.size value.value

private instance : Binary Snapshot where
  read := do
    let identity : ParentId ← Binary.read
    let entries : List ReadEntry ← Binary.read
    pure { identity, entries }
  write value bytes :=
    let bytes := Binary.write value.identity bytes
    let bytes := Binary.write value.entries bytes
    bytes
  size value := Binary.size value.identity + Binary.size value.entries

private instance : Binary TxInput where
  read := do
    let point : OutPoint ← Binary.read
    let script : ByteArray ← Binary.read
    let sequence : UInt32 ← Binary.read
    let coinbaseHeight : Option UInt32 ← Binary.read
    pure { point, script, sequence, coinbaseHeight }
  write value bytes :=
    let bytes := Binary.write value.point bytes
    let bytes := Binary.write value.script bytes
    let bytes := Binary.write value.sequence bytes
    let bytes := Binary.write value.coinbaseHeight bytes
    bytes
  size value := Binary.size value.point + Binary.size value.script + Binary.size value.sequence + Binary.size value.coinbaseHeight

private instance : Binary Transaction where
  read := do
    let id : Hash32 ← Binary.read
    let raw : ByteArray ← Binary.read
    let version : UInt8 ← Binary.read
    let branch : UInt32 ← Binary.read
    let lockTime : UInt32 ← Binary.read
    let expiry : UInt32 ← Binary.read
    let sproutCount : UInt32 ← Binary.read
    let saplingSpendCount : UInt32 ← Binary.read
    let saplingOutputCount : UInt32 ← Binary.read
    let orchardActionCount : UInt32 ← Binary.read
    let ironwoodActionCount : UInt32 ← Binary.read
    let saplingBalance : Int ← Binary.read
    let orchardBalance : Int ← Binary.read
    let ironwoodBalance : Int ← Binary.read
    let inputs : List TxInput ← Binary.read
    let outputs : List Output ← Binary.read
    pure { id, raw, version, branch, lockTime, expiry, sproutCount, saplingSpendCount, saplingOutputCount, orchardActionCount, ironwoodActionCount, saplingBalance, orchardBalance, ironwoodBalance, inputs, outputs }
  write value bytes :=
    let bytes := Binary.write value.id bytes
    let bytes := Binary.write value.raw bytes
    let bytes := Binary.write value.version bytes
    let bytes := Binary.write value.branch bytes
    let bytes := Binary.write value.lockTime bytes
    let bytes := Binary.write value.expiry bytes
    let bytes := Binary.write value.sproutCount bytes
    let bytes := Binary.write value.saplingSpendCount bytes
    let bytes := Binary.write value.saplingOutputCount bytes
    let bytes := Binary.write value.orchardActionCount bytes
    let bytes := Binary.write value.ironwoodActionCount bytes
    let bytes := Binary.write value.saplingBalance bytes
    let bytes := Binary.write value.orchardBalance bytes
    let bytes := Binary.write value.ironwoodBalance bytes
    let bytes := Binary.write value.inputs bytes
    let bytes := Binary.write value.outputs bytes
    bytes
  size value := Binary.size value.id + Binary.size value.raw + Binary.size value.version + Binary.size value.branch + Binary.size value.lockTime + Binary.size value.expiry + Binary.size value.sproutCount + Binary.size value.saplingSpendCount + Binary.size value.saplingOutputCount + Binary.size value.orchardActionCount + Binary.size value.ironwoodActionCount + Binary.size value.saplingBalance + Binary.size value.orchardBalance + Binary.size value.ironwoodBalance + Binary.size value.inputs + Binary.size value.outputs

private instance : Binary Block where
  read := do
    let id : Hash32 ← Binary.read
    let parentHash : Hash32 ← Binary.read
    let time : UInt32 ← Binary.read
    let transactions : List Transaction ← Binary.read
    pure { id, parentHash, time, transactions }
  write value bytes :=
    let bytes := Binary.write value.id bytes
    let bytes := Binary.write value.parentHash bytes
    let bytes := Binary.write value.time bytes
    let bytes := Binary.write value.transactions bytes
    bytes
  size value := Binary.size value.id + Binary.size value.parentHash + Binary.size value.time + Binary.size value.transactions

private instance : Binary PreparationInput where
  read := do
    let snapshot : Snapshot ← Binary.read
    let block : Block ← Binary.read
    let package : UInt8 ← Binary.read
    let profileId : Hash32 ← Binary.read
    let packageId : Hash32 ← Binary.read
    let inputId : Hash32 ← Binary.read
    pure { snapshot, block, package, profileId, packageId, inputId }
  write value bytes :=
    let bytes := Binary.write value.snapshot bytes
    let bytes := Binary.write value.block bytes
    let bytes := Binary.write value.package bytes
    let bytes := Binary.write value.profileId bytes
    let bytes := Binary.write value.packageId bytes
    let bytes := Binary.write value.inputId bytes
    bytes
  size value := Binary.size value.snapshot + Binary.size value.block + Binary.size value.package + Binary.size value.profileId + Binary.size value.packageId + Binary.size value.inputId

private instance : Binary Change where
  read := do
    let point : OutPoint ← Binary.read
    let before : Option Utxo ← Binary.read
    let after : Option Utxo ← Binary.read
    pure { point, before, after }
  write value bytes :=
    let bytes := Binary.write value.point bytes
    let bytes := Binary.write value.before bytes
    let bytes := Binary.write value.after bytes
    bytes
  size value := Binary.size value.point + Binary.size value.before + Binary.size value.after

private instance : Binary SpendContext where
  read := do
    let txIndex : UInt32 ← Binary.read
    let previousOutputs : List Output ← Binary.read
    pure { txIndex, previousOutputs }
  write value bytes :=
    let bytes := Binary.write value.txIndex bytes
    let bytes := Binary.write value.previousOutputs bytes
    bytes
  size value := Binary.size value.txIndex + Binary.size value.previousOutputs

private instance : Binary Binding where
  read := do
    let parent : ParentId ← Binary.read
    let profileId : Hash32 ← Binary.read
    let packageId : Hash32 ← Binary.read
    let inputId : Hash32 ← Binary.read
    let blockId : Hash32 ← Binary.read
    let package : UInt8 ← Binary.read
    pure { parent, profileId, packageId, inputId, blockId, package }
  write value bytes :=
    let bytes := Binary.write value.parent bytes
    let bytes := Binary.write value.profileId bytes
    let bytes := Binary.write value.packageId bytes
    let bytes := Binary.write value.inputId bytes
    let bytes := Binary.write value.blockId bytes
    let bytes := Binary.write value.package bytes
    bytes
  size value := Binary.size value.parent + Binary.size value.profileId + Binary.size value.packageId + Binary.size value.inputId + Binary.size value.blockId + Binary.size value.package

private instance : Binary Job where
  read := do
    let binding : Binding ← Binary.read
    let id : UInt32 ← Binary.read
    let kind : UInt8 ← Binary.read
    let txIndex : UInt32 ← Binary.read
    let inputIndex : UInt32 ← Binary.read
    let input : ByteArray ← Binary.read
    pure { binding, id, kind, txIndex, inputIndex, input }
  write value bytes :=
    let bytes := Binary.write value.binding bytes
    let bytes := Binary.write value.id bytes
    let bytes := Binary.write value.kind bytes
    let bytes := Binary.write value.txIndex bytes
    let bytes := Binary.write value.inputIndex bytes
    let bytes := Binary.write value.input bytes
    bytes
  size value := Binary.size value.binding + Binary.size value.id + Binary.size value.kind + Binary.size value.txIndex + Binary.size value.inputIndex + Binary.size value.input

private instance : Binary Plan where
  read := do
    let binding : Binding ← Binary.read
    let height : UInt32 ← Binary.read
    let fees : Int ← Binary.read
    let subsidy : Int ← Binary.read
    let changes : List Change ← Binary.read
    let contexts : List SpendContext ← Binary.read
    let jobs : List Job ← Binary.read
    pure { binding, height, fees, subsidy, changes, contexts, jobs }
  write value bytes :=
    let bytes := Binary.write value.binding bytes
    let bytes := Binary.write value.height bytes
    let bytes := Binary.write value.fees bytes
    let bytes := Binary.write value.subsidy bytes
    let bytes := Binary.write value.changes bytes
    let bytes := Binary.write value.contexts bytes
    let bytes := Binary.write value.jobs bytes
    bytes
  size value := Binary.size value.binding + Binary.size value.height + Binary.size value.fees + Binary.size value.subsidy + Binary.size value.changes + Binary.size value.contexts + Binary.size value.jobs

private instance : Binary PrimitiveResult where
  read := do
    let job : Job ← Binary.read
    let output : ByteArray ← Binary.read
    pure { job, output }
  write value bytes :=
    let bytes := Binary.write value.job bytes
    let bytes := Binary.write value.output bytes
    bytes
  size value := Binary.size value.job + Binary.size value.output

private instance : Binary AcceptedTransition where
  read := do
    let plan : Plan ← Binary.read
    let results : List PrimitiveResult ← Binary.read
    let commitment : Hash32 ← Binary.read
    pure { plan, results, commitment }
  write value bytes :=
    let bytes := Binary.write value.plan bytes
    let bytes := Binary.write value.results bytes
    let bytes := Binary.write value.commitment bytes
    bytes
  size value := Binary.size value.plan + Binary.size value.results + Binary.size value.commitment

private instance : Binary CommitRecord where
  read := do
    let transition : AcceptedTransition ← Binary.read
    let committed : ParentId ← Binary.read
    pure { transition, committed }
  write value bytes :=
    let bytes := Binary.write value.transition bytes
    let bytes := Binary.write value.committed bytes
    bytes
  size value := Binary.size value.transition + Binary.size value.committed

private instance : Binary UndoOutput where
  read := do
    let restored : ParentId ← Binary.read
    let changes : List Change ← Binary.read
    pure { restored, changes }
  write value bytes :=
    let bytes := Binary.write value.restored bytes
    let bytes := Binary.write value.changes bytes
    bytes
  size value := Binary.size value.restored + Binary.size value.changes

private def encode [Binary α] (value : α) : ByteArray :=
  Binary.write value (ByteArray.emptyWithCapacity (Binary.size value))

private def listWithin (values : List α) : Bool :=
  values.length ≤ maxItems

private def planWithin (value : Plan) : Bool :=
  listWithin value.changes &&
    listWithin value.contexts &&
      value.contexts.all (fun context => listWithin context.previousOutputs) &&
        listWithin value.jobs

private def transitionWithin (value : AcceptedTransition) : Bool :=
  planWithin value.plan && listWithin value.results

private def undoWithin (value : UndoOutput) : Bool :=
  listWithin value.changes

/-- A successful seeded operation's typed result, before bounded transport encoding. -/
inductive Output where
  | plan (value : Plan)
  | transition (value : AcceptedTransition)
  | commit (value : CommitRecord)
  | undo (value : UndoOutput)
  | entries (value : List ReadEntry)
  | int (value : Int)
  | empty

private def Output.within : Output → Bool
  | .plan value => planWithin value
  | .transition value => transitionWithin value
  | .commit value => transitionWithin value.transition
  | .undo value => undoWithin value
  | .entries value => listWithin value
  | .int _ | .empty => true

private def Output.size : Output → Nat
  | .plan value => Binary.size value
  | .transition value => Binary.size value
  | .commit value => Binary.size value
  | .undo value => Binary.size value
  | .entries value => Binary.size value
  | .int value => Binary.size value
  | .empty => 0

private def Output.bytes : Output → ByteArray
  | .plan value => encode value
  | .transition value => encode value
  | .commit value => encode value
  | .undo value => encode value
  | .entries value => encode value
  | .int value => encode value
  | .empty => ByteArray.empty

private def encodeOutput (prefixBytes : Nat) (output : Output) :
    Except ProtocolError ByteArray := do
  if !output.within then throw .tooManyItems
  if maxFrameBytes < prefixBytes + 12 + output.size then throw .responseTooLarge
  pure output.bytes

/-- Structured requests keep raw transactions separate from primitive results. -/
inductive Request where
  | prepare (input : PreparationInput)
  | finalize (input : PreparationInput) (plan : Plan) (results : List PrimitiveResult)
  | commit (current : ParentId) (input : PreparationInput) (transition : AcceptedTransition)
  | undo (current : ParentId) (input : PreparationInput) (record : CommitRecord)
  | applyJournal (entries : List ReadEntry) (changes : List Change)
  | reverseJournal (entries : List ReadEntry) (changes : List Change)
  | coinbaseSpend (network package : UInt8) (height : UInt32) (utxo : Utxo) (hasOutputs : Bool)
  | subsidy (height : UInt32)
  | unsupported

private def decodeOperation (operation : UInt32) : Decoder Request := do
  let request ← match operation.toNat with
    | 1 => Request.prepare <$> Binary.read
    | 2 => do return .finalize (← Binary.read) (← Binary.read) (← Binary.read)
    | 3 => do return .commit (← Binary.read) (← Binary.read) (← Binary.read)
    | 4 => do return .undo (← Binary.read) (← Binary.read) (← Binary.read)
    | 5 => do return .applyJournal (← Binary.read) (← Binary.read)
    | 6 => do return .reverseJournal (← Binary.read) (← Binary.read)
    | 7 => do
        let network : UInt8 ← Binary.read
        let package : UInt8 ← Binary.read
        let height : UInt32 ← Binary.read
        let utxo : Utxo ← Binary.read
        let hasOutputs : Bool ← Binary.read
        pure (.coinbaseSpend network package height utxo hasOutputs)
    | 8 => Request.subsidy <$> Binary.read
    | _ => do
        let cursor ← get
        set { cursor with position := cursor.limit }
        pure .unsupported
  let cursor ← get
  if cursor.position != cursor.limit then throw .trailingBytes
  pure request

/-- Only owned pure checks decide state and obligation acceptance. -/
def evaluate (request : Request) : Except KernelError Output := do
  match request with
  | .prepare input => Output.plan <$> Zcash.Validation.Seeded.prepare input
  | .finalize input plan results => Output.transition <$> Zcash.Validation.Seeded.finalize input plan results
  | .commit current input transition =>
      Output.commit <$> Zcash.Chain.Seeded.checkCommit current input transition
  | .undo current input record => Output.undo <$> Zcash.Chain.Seeded.checkUndo current input record
  | .applyJournal entries changes => Output.entries <$> applyJournalEntries entries changes
  | .reverseJournal entries changes =>
      Output.entries <$> applyJournalEntries entries (reverseChanges changes)
  | .coinbaseSpend network package height utxo hasOutputs =>
      Zcash.Validation.Seeded.checkSelectedCoinbaseSpend network package height utxo hasOutputs
      pure .empty
  | .subsidy height =>
      if maxHeight < height.toNat then throw .invalidContext
      pure (.int (blockSubsidy height))
  | .unsupported => throw .unsupported

private structure Record where
  identifier : UInt32
  request : Request

private def frameNat (width : Nat) (cursor : Cursor) : Except ProtocolError (Nat × Cursor) :=
  readNat width cursor

private def advance (cursor : Cursor) (length : Nat) : Except ProtocolError Cursor :=
  if cursor.position ≤ cursor.limit ∧ cursor.limit ≤ cursor.bytes.size ∧
      length ≤ cursor.limit - cursor.position then
    .ok { cursor with position := cursor.position + length }
  else .error .truncated

private def decodeRecords : Nat → Cursor → List UInt32 → Except ProtocolError (List Record × Cursor)
  | 0, cursor, _ => pure ([], cursor)
  | count + 1, cursor, seen => do
      let (identifier, cursor) ← frameNat 4 cursor
      let identifier := UInt32.ofNat identifier
      let (operation, cursor) ← frameNat 4 cursor
      let (length, cursor) ← frameNat 4 cursor
      if seen.contains identifier then throw .duplicateId
      let next ← advance cursor length
      let (request, _) ← decodeOperation (UInt32.ofNat operation) { cursor with limit := next.position }
      let (rest, last) ← decodeRecords count next (identifier :: seen)
      pure ({ identifier, request } :: rest, last)

private def errorOutcome (error : KernelError) : Nat :=
  if error == .unsupported then 3 else if error == .missingContext then 2 else 1

private def appendRecord (dispatch : Request → Except KernelError Output)
    (bytes : ByteArray) (record : Record) : Except ProtocolError ByteArray := do
  let (outcome, output) ← match dispatch record.request with
    | .ok result => do
        let output ← encodeOutput bytes.size result
        pure (0, output)
    | .error error =>
        pure (errorOutcome error, pushLE 4 error.code.toNat (ByteArray.emptyWithCapacity 4))
  if maxFrameBytes < bytes.size + 12 + output.size then throw .responseTooLarge
  let bytes := pushLE 4 output.size (pushLE 4 outcome (pushLE 4 record.identifier.toNat bytes))
  pure (output.copySlice 0 bytes bytes.size output.size false)

/-- Exact outer/payload consumption, bounded batches and opaque producer identity. -/
def processWith (dispatch : Request → Except KernelError Output) (input : ByteArray) :
    Except ProtocolError ByteArray := do
  if maxFrameBytes < input.size then throw .fileTooLarge
  let cursor : Cursor := { bytes := input, position := 0, limit := input.size }
  let (magic, cursor) ← frameNat 4 cursor
  if magic != 0x51535a42 then throw .badMagic
  let (version, cursor) ← frameNat 4 cursor
  if version != 1 then throw .unsupportedVersion
  let cursor ← advance cursor 32
  let (count, cursor) ← frameNat 4 cursor
  if count = 0 then throw .emptyBatch
  if Zcash.Runtime.Binary.maxRecords < count then throw .tooManyRecords
  let (records, last) ← decodeRecords count cursor []
  if last.position != last.limit then throw .trailingBytes
  let header := input.copySlice 4 (pushLE 4 0x52535a42 (ByteArray.emptyWithCapacity 44)) 4 40 false
  records.foldlM (appendRecord dispatch) header

/-- Production worker has no mutation selector or runtime substitution. -/
def process (input : ByteArray) : Except ProtocolError ByteArray := processWith evaluate input

end Zcash.Runtime.Transparent.Protocol
