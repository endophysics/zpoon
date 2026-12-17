module

public import Lean.Elab.Tactic.Omega
public import Zcash.Accounting.Arithmetic
public import Zcash.Pools.Transparent.Spec

@[expose] public section

namespace Zcash.Pools.Transparent

open Zcash.Types

/-- Scheduled subsidy for the pinned configured-regtest parent.  The exponent is
bounded before `^` so adversarial heights never allocate a huge natural number. -/
def blockSubsidy (height : UInt32) : Int :=
  if height.toNat = 0 then 0
  else
    let halvings := (height.toNat + 1) / 288
    if halvings < 30 then
      (625000000 : Int) / Int.ofNat ((2 : Nat) ^ halvings)
    else 0

private def supportedStateNetwork (network : UInt8) : Bool := network.toNat = 2

private def supportedSpendNetwork (network : UInt8) : Bool :=
  network.toNat = 0 || network.toNat = 1 || network.toNat = 2

/-- Retain an amount only when it is a valid nonnegative Zcash amount. -/
def checkedNonnegative (value : Int) : Except KernelError Int :=
  if Zcash.Accounting.ValidAmount false value then .ok value else .error .amountRange

private def validStoredUtxo (parent : ParentId) (utxo : Utxo) : Bool :=
  0 < utxo.height.toNat && utxo.height.toNat ≤ parent.height.toNat &&
    utxo.height.toNat ≤ maxHeight &&
      decide (Zcash.Accounting.ValidAmount false utxo.output.value)

private def insertSnapshotEntry (parent : ParentId) (table : UtxoTable)
    (entry : ReadEntry) : Except KernelError UtxoTable :=
  match table.get? entry.point.key with
  | some _ => .error .invalidSnapshot
  | none =>
      match entry.value with
      | none => .ok (table.insert entry.point.key entry)
      | some utxo =>
          if validStoredUtxo parent utxo then
            .ok (table.insert entry.point.key entry)
          else
            .error .invalidSnapshot

private def snapshotTable (snapshot : Snapshot) : Except KernelError UtxoTable := do
  if supportedStateNetwork snapshot.identity.network then
    if snapshot.identity.height.toNat ≤ maxHeight then
      snapshot.entries.foldlM (insertSnapshotEntry snapshot.identity) (∅ : UtxoTable)
    else
      .error .invalidContext
  else
    .error .unsupported

private def checkTransparentOnly (transaction : Transaction) : Except KernelError Unit :=
  if transaction.sproutCount = 0 && transaction.saplingSpendCount = 0 &&
      transaction.saplingOutputCount = 0 && transaction.orchardActionCount = 0 &&
        transaction.ironwoodActionCount = 0 && transaction.saplingBalance = 0 &&
          transaction.orchardBalance = 0 && transaction.ironwoodBalance = 0 then
    .ok ()
  else
    .error .unsupported

/-- The transparent-only projection retains Zebra's Sapling-or-later nonempty
input/output rule for both selected transaction versions. -/
private def checkTransparentShape (transaction : Transaction) : Except KernelError Unit :=
  if transaction.inputs.isEmpty || transaction.outputs.isEmpty then
    .error .invalidLayout
  else
    .ok ()

private def lockTimeFinal (height blockTime : UInt32) (transaction : Transaction) : Bool :=
  if transaction.lockTime = 0 then true
  else if transaction.inputs.any (fun input => input.sequence != 0xffffffff) then
    if transaction.lockTime.toNat < 500000000 then
      transaction.lockTime.toNat < height.toNat
    else
      transaction.lockTime.toNat < blockTime.toNat
  else
    true

private def checkPinnedTiming (height blockTime : UInt32) (coinbase : Bool)
    (transaction : Transaction) : Except KernelError Unit := do
  if transaction.version.toNat = 4 || transaction.version.toNat = 5 then
    if transaction.version.toNat = 4 || transaction.branch = 0xc2d6d0b4 then
      if lockTimeFinal height blockTime transaction then
        if coinbase then
          if transaction.expiry = height then .ok () else .error .invalidTiming
        else if transaction.expiry = 0 ||
            (height.toNat ≤ transaction.expiry.toNat && transaction.expiry.toNat ≤ 499999999) then
          .ok ()
        else
          .error .invalidTiming
      else
        .error .invalidTiming
    else
      .error .invalidTiming
  else
    .error .unsupported

private def checkCoinbaseShape (height : UInt32) (transaction : Transaction) : Except KernelError Unit :=
  match transaction.inputs with
  | [input] =>
      if input.point.isNull then
        if input.coinbaseHeight = some height then .ok () else .error .invalidLayout
      else
        .error .invalidLayout
  | _ => .error .invalidLayout

private def checkOrdinaryInputs (inputs : List TxInput) : Except KernelError Unit :=
  inputs.foldlM (fun _ input =>
    if input.point.isNull || input.coinbaseHeight.isSome then .error .invalidLayout else .ok ()) ()

private def checkTransactionId (seen : Std.TreeMap Nat Unit) (transaction : Transaction) :
    Except KernelError (Std.TreeMap Nat Unit) :=
  if seen.contains transaction.id.toNat then
    .error .duplicateTransaction
  else
    .ok (seen.insert transaction.id.toNat ())

private def checkOrdinaryTransactions (height blockTime : UInt32)
    (transactions : List Transaction) (seen : Std.TreeMap Nat Unit) :
    Except KernelError Unit :=
  match transactions with
  | [] => .ok ()
  | transaction :: remaining => do
      let seen ← checkTransactionId seen transaction
      checkTransparentOnly transaction
      checkTransparentShape transaction
      checkOrdinaryInputs transaction.inputs
      checkPinnedTiming height blockTime false transaction
      checkOrdinaryTransactions height blockTime remaining seen

private def checkBlockForm (height : UInt32) (block : Block) : Except KernelError Unit :=
  match block.transactions with
  | [] => .error .invalidLayout
  | coinbase :: ordinary => do
      let seen ← checkTransactionId (∅ : Std.TreeMap Nat Unit) coinbase
      checkTransparentOnly coinbase
      checkTransparentShape coinbase
      checkCoinbaseShape height coinbase
      checkPinnedTiming height block.time true coinbase
      checkOrdinaryTransactions height block.time ordinary seen

/-- Checked ordered nonnegative output accumulation.  Each recursive call checks
the next prefix before descending. -/
def checkedOutputPrefix (accumulator : Int) (outputs : List Output) : Except KernelError Int := do
  let accumulator ← checkedNonnegative accumulator
  match outputs with
  | [] => .ok accumulator
  | output :: remaining =>
      let value ← checkedNonnegative output.value
      let next ← checkedNonnegative (accumulator + value)
      checkedOutputPrefix next remaining

def checkedOutputTotal (outputs : List Output) : Except KernelError Int :=
  checkedOutputPrefix 0 outputs

/-- Apply one checked journal edge to the persistent footprint map. -/
def applyJournalChange (table : UtxoTable) (change : Change) : Except KernelError UtxoTable :=
  match table.get? change.point.key with
  | none => .error .missingContext
  | some entry =>
      if entry.point = change.point then
        if entry.value = change.before then
          .ok (table.insert change.point.key { point := change.point, value := change.after })
        else
          .error .invalidSnapshot
      else
        .error .invalidSnapshot

/-- Apply an ordered journal without materialising a replacement whole UTXO set. -/
def applyJournalTable (table : UtxoTable) (changes : List Change) :
    Except KernelError UtxoTable :=
  changes.foldlM applyJournalChange table

/-- Apply journal entries to an already materialised explicit footprint.  A failed
attempt returns its original persistent map, making rejection non-mutation observable. -/
def attemptApplyJournal (table : UtxoTable) (changes : List Change) :
    UtxoTable × Except KernelError UtxoTable :=
  match applyJournalTable table changes with
  | .ok next => (next, .ok next)
  | .error error => (table, .error error)

private def journalTable (entries : List ReadEntry) : Except KernelError UtxoTable :=
  entries.foldlM (fun table entry =>
    match table.get? entry.point.key with
    | none => .ok (table.insert entry.point.key entry)
    | some _ => .error .invalidSnapshot) (∅ : UtxoTable)

/-- Runtime journal application keeps explicit absence rows and emits canonical map-key order. -/
@[no_expose]
def applyJournalEntries (entries : List ReadEntry) (changes : List Change) :
    Except KernelError (List ReadEntry) := do
  let table ← journalTable entries
  match attemptApplyJournal table changes with
  | (_, .error error) => .error error
  | (next, .ok _) => .ok (tableEntries next)

/-- State-returning form of the public entry-list operation, for non-mutation laws. -/
@[no_expose]
def attemptJournalEntries (entries : List ReadEntry) (changes : List Change) :
    List ReadEntry × Except KernelError (List ReadEntry) :=
  match journalTable entries with
  | .error error => (entries, .error error)
  | .ok table =>
      match attemptApplyJournal table changes with
      | (_, .error error) => (tableEntries table, .error error)
      | (next, .ok _) => (tableEntries next, .ok (tableEntries next))

/-- Coinbases use the supplied resolved maturity policy.  Mainnet/testnet
retain the source unshielded-spend restriction; configured Regtest deliberately
permits it. -/
@[no_expose]
def checkCoinbaseSpend (policy : MaturityPolicy) (network : UInt8) (height : UInt32)
    (utxo : Utxo) (hasTransparentOutputs : Bool) : Except KernelError Unit := do
  if supportedSpendNetwork network then
    if utxo.coinbase then
      let maturity := policy.coinbaseMaturity height
      if utxo.height.toNat + maturity ≤ maxHeight then
        if network.toNat ≠ 2 && hasTransparentOutputs then
          .error .unshieldedCoinbase
        else if utxo.height.toNat + maturity ≤ height.toNat then
          .ok ()
        else
          .error .immatureCoinbase
      else
        /- Zebra's helper treats this invalid stored-origin arithmetic as outside
           its valid UTXO domain rather than a normal consensus rejection. -/
        .error .unsupported
    else
      .ok ()
  else
    .error .unsupported

private structure SpentInputsResult (inputs : List TxInput) where
  table : UtxoTable
  spent : Std.TreeMap Nat Unit
  previousOutputs : List Output
  journalRev : List Change
  arity : previousOutputs.length = inputs.length

private structure CheckedFee where
  value : Int
  valid : Zcash.Accounting.ValidAmount false value

private def checkFee (value : Int) : Except KernelError CheckedFee :=
  if valid : Zcash.Accounting.ValidAmount false value then
    .ok { value := value, valid := valid }
  else
    .error .amountRange

private def spendInputs (policy : MaturityPolicy) (height : UInt32)
    (hasTransparentOutputs : Bool) (table : UtxoTable) (spent : Std.TreeMap Nat Unit)
    (inputs : List TxInput) (journalRev : List Change) :
    Except KernelError (SpentInputsResult inputs) :=
  match inputs with
  | [] => .ok {
      table := table
      spent := spent
      previousOutputs := []
      journalRev := journalRev
      arity := rfl
    }
  | input :: remaining =>
      if spent.contains input.point.key then
        .error .duplicateSpend
      else
        match table.get? input.point.key with
        | none => .error .missingContext
        | some entry =>
            if entry.point = input.point then
              match entry.value with
              | none => .error .missingUtxo
              | some utxo => do
                  checkCoinbaseSpend policy 2 height utxo hasTransparentOutputs
                  let table := table.insert input.point.key { point := input.point, value := none }
                  let spent := spent.insert input.point.key ()
                  let journalRev :=
                    { point := input.point, before := some utxo, after := none } :: journalRev
                  let later ←
                    spendInputs policy height hasTransparentOutputs table spent remaining journalRev
                  .ok {
                    table := later.table
                    spent := later.spent
                    previousOutputs := utxo.output :: later.previousOutputs
                    journalRev := later.journalRev
                    arity := by simp [later.arity]
                  }
            else
              .error .invalidSnapshot

private def createOutputs (height : UInt32) (coinbase : Bool) (transaction : Transaction)
    (table : UtxoTable) (journalRev : List Change) : Except KernelError (UtxoTable × List Change) :=
  let rec go (index : Nat) (outputs : List Output) (table : UtxoTable)
      (journalRev : List Change) : Except KernelError (UtxoTable × List Change) :=
    match outputs with
    | [] => .ok (table, journalRev)
    | output :: remaining =>
        if index ≤ 4294967295 then
          let point : OutPoint := { hash := transaction.id, index := UInt32.ofNat index }
          match table.get? point.key with
          | none => .error .missingContext
          | some entry =>
              if entry.point = point then
                match entry.value with
                | some _ => .error .outputCollision
                | none =>
                    let utxo : Utxo := { output := output, height := height, coinbase := coinbase }
                    let table := table.insert point.key { point := point, value := some utxo }
                    let journalRev := { point := point, before := none, after := some utxo } :: journalRev
                    go (index + 1) remaining table journalRev
              else
                .error .invalidSnapshot
        else
          .error .invalidContext
  go 0 transaction.outputs table journalRev

private structure OrdinaryTransactionResult (transaction : Transaction) (txIndex : UInt32) where
  table : UtxoTable
  spent : Std.TreeMap Nat Unit
  journalRev : List Change
  context : SpendContext
  fee : CheckedFee
  contextIndex : context.txIndex = txIndex
  contextArity : context.previousOutputs.length = transaction.inputs.length

private def executeOrdinaryTransaction (policy : MaturityPolicy) (height : UInt32)
    (transaction : Transaction) (table : UtxoTable) (spent : Std.TreeMap Nat Unit)
    (journalRev : List Change) (txIndex : UInt32) :
    Except KernelError (OrdinaryTransactionResult transaction txIndex) := do
  let hasTransparentOutputs := !transaction.outputs.isEmpty
  let spentInputs ←
    spendInputs policy height hasTransparentOutputs table spent transaction.inputs journalRev
  let inputTotal ← checkedOutputTotal spentInputs.previousOutputs
  let outputTotal ← checkedOutputTotal transaction.outputs
  if outputTotal ≤ inputTotal then
    let fee ← checkFee (inputTotal - outputTotal)
    let (table, journalRev) ← createOutputs height false transaction spentInputs.table spentInputs.journalRev
    .ok {
      table := table
      spent := spentInputs.spent
      journalRev := journalRev
      context := { txIndex := txIndex, previousOutputs := spentInputs.previousOutputs }
      fee := fee
      contextIndex := rfl
      contextArity := spentInputs.arity
    }
  else
    .error .negativeFee

private structure OrdinaryTransactionsResult (transactions : List Transaction) (txIndex : Nat) where
  table : UtxoTable
  journalRev : List Change
  contexts : List SpendContext
  fees : CheckedFee
  contextsComplete : ContextsCompleteFrom txIndex transactions contexts

private def executeOrdinaryTransactions (policy : MaturityPolicy) (height : UInt32)
    (transactions : List Transaction) (table : UtxoTable) (spent : Std.TreeMap Nat Unit)
    (journalRev : List Change) (fees : CheckedFee) (txIndex : Nat) :
    Except KernelError (OrdinaryTransactionsResult transactions txIndex) :=
  match transactions with
  | [] => .ok {
      table := table
      journalRev := journalRev
      contexts := []
      fees := fees
      contextsComplete := True.intro
    }
  | transaction :: remaining =>
      if indexBound : txIndex ≤ 4294967295 then do
        let first ←
          executeOrdinaryTransaction policy height transaction table spent journalRev (UInt32.ofNat txIndex)
        let fees ← checkFee (fees.value + first.fee.value)
        let later ←
          executeOrdinaryTransactions policy height remaining first.table first.spent first.journalRev
            fees (txIndex + 1)
        .ok {
          table := later.table
          journalRev := later.journalRev
          contexts := first.context :: later.contexts
          fees := later.fees
          contextsComplete := ⟨indexBound, first.contextIndex, first.contextArity,
            later.contextsComplete⟩
        }
      else
        .error .invalidContext

private structure PreparedCertificate (policy : MaturityPolicy) (input : PreparationInput) where
  prepared : StatePrepared
  envelope : PreparationEnvelope policy input prepared

private def prepareStateCertified (policy : MaturityPolicy) (input : PreparationInput) :
    Except KernelError (PreparedCertificate policy input) := do
  if networkSupported : input.snapshot.identity.network = 2 then
    if parentMatches : input.block.parentHash = input.snapshot.identity.blockHash then
      if parentHeight : input.snapshot.identity.height.toNat < maxHeight then
        let height := UInt32.ofNat (input.snapshot.identity.height.toNat + 1)
        checkBlockForm height input.block
        let table ← snapshotTable input.snapshot
        match blockTransactions : input.block.transactions with
        | [] => .error .invalidLayout
        | coinbase :: ordinary =>
            let coinbaseTotal ← checkedOutputTotal coinbase.outputs
            let (table, journalRev) ← createOutputs height true coinbase table []
            let initialFees : CheckedFee :=
              { value := 0, valid := by decide }
            let ordinaryResult ←
              executeOrdinaryTransactions policy height ordinary table
                (∅ : Std.TreeMap Nat Unit) journalRev initialFees 1
            let subsidy := blockSubsidy height
            let rewardLimit ← checkedNonnegative (subsidy + ordinaryResult.fees.value)
            if coinbaseTotal ≤ rewardLimit then
              have heightNat :
                  height.toNat = input.snapshot.identity.height.toNat + 1 := by
                dsimp [height]
                apply UInt32.toNat_ofNat_of_lt
                have boundedParent : input.snapshot.identity.height.toNat < 2147483647 := by
                  simpa [maxHeight] using parentHeight
                change input.snapshot.identity.height.toNat + 1 < 4294967296
                omega
              have heightBound : height.toNat ≤ maxHeight := by
                rw [heightNat]
                simpa [Nat.succ_eq_add_one] using Nat.succ_le_iff.mpr parentHeight
              have networkDomain : input.snapshot.identity.network.toNat = 2 := by
                simpa using congrArg UInt8.toNat networkSupported
              have contextsComplete :
                  PreparedContextsComplete input.block ordinaryResult.contexts := by
                simp [PreparedContextsComplete, blockTransactions,
                  ordinaryResult.contextsComplete]
              let prepared : StatePrepared := {
                height := height, fees := ordinaryResult.fees.value, subsidy := subsidy,
                changes := ordinaryResult.journalRev.reverse, contexts := ordinaryResult.contexts
              }
              .ok {
                prepared := prepared,
                envelope := ⟨networkDomain, parentMatches, parentHeight,
                  contextsComplete, ⟨heightNat, heightBound, rfl,
                    ordinaryResult.fees.valid.1, ordinaryResult.fees.valid⟩⟩
              }
            else
              .error .coinbaseReward
      else
        .error .invalidContext
    else
      .error .staleParent
  else
    .error .unsupported

/-- Public preparation executes the single certified kernel path under the
resolved domain policy; proof fields are erased and introduce no second
validation pass. -/
@[no_expose]
def prepareState (policy : MaturityPolicy) (input : PreparationInput) :
    Except KernelError StatePrepared :=
  (prepareStateCertified policy input).map (fun certificate => certificate.prepared)

/-- The accepted public result is accompanied by the certificate produced during
the same kernel execution, not by a post-execution revalidation. -/
theorem prepareState_success_envelope_core (policy : MaturityPolicy) (input : PreparationInput)
    (prepared : StatePrepared) :
    prepareState policy input = .ok prepared → PreparationEnvelope policy input prepared := by
  unfold prepareState
  cases certified : prepareStateCertified policy input with
  | error error =>
      simp [Except.map]
  | ok certificate =>
      intro accepted
      have same : certificate.prepared = prepared := by
        simpa [certified, Except.map] using accepted
      subst prepared
      exact certificate.envelope



end Zcash.Pools.Transparent
