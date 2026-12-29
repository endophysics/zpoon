module

public import Zcash.Validation.Historical.MixedBlockValidationExec
public import Zcash.Pools.Sapling.Recovery.Keys
public import Zcash.Pools.Orchard.Recovery.Keys

@[expose] public section

namespace Zcash.Validation.Historical.RecoveryKeys

open Zcash.Types Zcash.Primitives.Historical Zcash.Upgrades.Historical
open Zcash.Primitives.Blake2b256.Batch (Reply Request)
open Zcash.Commitments.History (HashCall)
open MixedBlockValidation (Accepted Error ReceiptMode)

abbrev Sapling := Zcash.Pools.Sapling.WireV5.Output.View
abbrev Action := Zcash.Pools.Orchard.WireV5.Action.View

structure Site where
  job : Job
  branch : Nat
  format : Nat
  ordinal : Nat
  start : Nat
  source : ByteArray

abbrev Observe (m : Type → Type) := Site → String → ByteArray → ByteArray → Option ByteArray → m Unit

/-- Only the two pools' remaining operation sites are configurable. The
    empty selection is the original hashes, keys and Sapling Pedersen mode. -/
structure Profile where
  sapling : Zcash.Pools.Sapling.Recovery.Answers := fun _ => none
  ironwood : Zcash.Pools.Orchard.Recovery.Answers := fun _ => none

open Zcash.Pools.Sapling.Recovery in
def saplingRowsM [Monad m] (observe : Observe m) (job : Job) (v : ActionAuthorization.TxView)
    (digest : Hash32) (start : Nat) (views : List Sapling) (traces : List Trace) (outputs : List RecoveredOutput)
    (more : Answers := fun _ => none) : m (Except SaplingRecovery.Error Unit) :=
  match start, views, traces, outputs with
  | _, [], [], [] => pure (.ok ())
  | i, a :: as, t :: ts, o :: os => do
    unless SaplingRecovery.RowAssociated v digest i a t do return .error .association
    let site : Site := ⟨job, t.branchId, t.format, i, t.start, t.output⟩
    match ← checkKeysM (fun op => observe site op.role op.input) (a.materialize v.bytes) t.calls more with
    | .error e => return .error (.primitive e)
    | .ok n =>
      if t.sdkPlaintext ≠ n.plaintext then return .error .plaintext
      if o ≠ n.project i then return .error .summary
      saplingRowsM observe job v digest (i+1) as ts os more
  | _, _, _, _ => pure (.error .cardinality)

abbrev IronwoodAssociated (v : Zcash.Transaction.V6.View) (digest : Hash32) (i : Nat) (a : Action)
    (t : Zcash.Pools.Orchard.Recovery.Trace) : Prop :=
  t.rawSha256 = digest ∧ t.branchId = v.branchId.toNat ∧ t.actionIndex = i ∧ t.action = a.span.extract v.bytes

open Zcash.Pools.Orchard.Recovery in
def ironwoodRowsM [Monad m] (observe : Observe m) (job : Job) (v : Zcash.Transaction.V6.View)
    (digest : Hash32) (start : Nat) (views : List Action) (traces : List Trace) (outputs : List RecoveredOutput)
    (more : Answers := fun _ => none) : m (Except IronwoodRecovery.Error Unit) :=
  match start, views, traces, outputs with
  | _, [], [], [] => pure (.ok ())
  | i, a :: as, t :: ts, o :: os => do
    unless IronwoodAssociated v digest i a t do return .error .association
    let site : Site := ⟨job, t.branchId, 6, i, a.span.start, t.action⟩
    match ← checkKeysM (fun op => observe site op.role op.input) (a.materialize v.bytes) t.calls more with
    | .error e => return .error (.primitive e)
    | .ok n =>
      if t.sdkPlaintext ≠ n.plaintext then return .error .plaintext
      if o ≠ n.project i then return .error .summary
      ironwoodRowsM observe job v digest (i+1) as ts os more
  | _, _, _, _ => pure (.error .cardinality)

def checkSaplingM [Monad m] (observe : Observe m) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt)
    (profile : Profile := {}) (mode : ReceiptMode := .native) :
    m (Except SaplingRecovery.Error Unit) := do
  if receipts.any (fun r => r.job.kind != .coinbaseRecovery && !r.saplingRecovery.isEmpty) then
    return .error .association
  let some v := SaplingRecovery.selected scope.commitments.projection | return .ok ()
  let outputs := (SaplingAuthorization.componentOf v).outputs
  if outputs.isEmpty then return .ok ()
  let rows := SaplingRecovery.responses receipts
  if rows.isEmpty && exactFailedPrefix scope.prepared (mode.jobs scope) receipts then return .ok ()
  let [r] := rows | return .error .cardinality
  unless r.ok do
    unless r.recoveredOutputs.isEmpty && r.saplingRecovery.isEmpty do return .error .association
    return .ok ()
  unless scope.prepared.effective.sapling.coinbaseNotes = true ∧
      scope.prepared.effective.sapling.plaintextVersion = 2 ∧ v.branch = branchId scope.prepared.era ∧
      SaplingRecovery.jobs scope.prepared = [r.job] ∧ r.job = SaplingRecovery.expected scope.prepared do
    return .error .association
  saplingRowsM observe r.job v scope.prepared.block.rawSha256 0 outputs r.saplingRecovery r.recoveredOutputs profile.sapling

def checkIronwoodM [Monad m] (observe : Observe m) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt)
    (profile : Profile := {}) (mode : ReceiptMode := .native) :
    m (Except IronwoodRecovery.Error Unit) := do
  if receipts.any (fun r => r.job.kind != .ironwoodCoinbaseRecovery && !r.ironwoodRecovery.isEmpty) then
    return .error .association
  let some v := IronwoodRecovery.selected scope.commitments.projection | return .ok ()
  let rows := IronwoodRecovery.responses receipts
  if rows.isEmpty && exactFailedPrefix scope.prepared (mode.jobs scope) receipts then return .ok ()
  let [r] := rows | return .error .cardinality
  unless r.ok do
    unless r.recoveredOutputs.isEmpty && r.ironwoodRecovery.isEmpty do return .error .association
    return .ok ()
  unless scope.prepared.era.hasIronwood = true ∧ v.branchId.toNat = branchId scope.prepared.era ∧
      IronwoodRecovery.jobs scope.prepared = [r.job] ∧ r.job = IronwoodRecovery.expected scope.prepared do
    return .error .association
  ironwoodRowsM observe r.job v scope.prepared.block.rawSha256 0 v.ironwood.actions r.ironwoodRecovery
    r.recoveredOutputs profile.ironwood

/-- Even an unselected job (for example Orchard) cannot both refuse and
    supply recovered outputs. On an exact prefix only the last job can fail.
    Preserve any earlier replay error before checking that last association. -/
def checkTerminal (receipts : List Receipt) (result : Except IronwoodRecovery.Error Unit) :
    Except Error Unit :=
  match result with
  | .error e => .error (.ironwoodRecovery e)
  | .ok () =>
    if receipts.getLast?.any (fun r => !r.ok && !r.recoveredOutputs.isEmpty) then
      .error (.completion .receipt)
    else .ok ()

/-- A terminal native failure does not vouch for preceding positive recovery
    transcripts. Check those that were reached, without demanding future jobs
    or replaying the failed operation itself. The ordinary finisher still owns
    malformed job sequences and the original negative. -/
def checkM [Monad m] (observe : Observe m) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt)
    (profile : Profile := {}) (mode : ReceiptMode := .native) : m (Except Error Unit) := do
  let jobs := mode.jobs scope
  unless (receipts.map (·.job) == jobs && receipts.all (·.ok)) ||
      exactFailedPrefix scope.prepared jobs receipts do return .ok ()
  match ← checkSaplingM observe scope receipts profile mode with
  | .error e => return .error (.saplingRecovery e)
  | .ok () => return checkTerminal receipts (← checkIronwoodM observe scope receipts profile mode)

def check (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) (profile : Profile := {})
    (mode : ReceiptMode := .native) : Except Error Unit :=
  checkM (m := Id) (fun _ _ _ _ _ => ()) scope receipts profile mode

def finish (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla) (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen)
    (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) (profile : Profile := {}) : Except Error Accepted := do
  check scope receipts profile
  MixedBlockValidation.finish blake sinsemilla pedersen scope receipts

def finishM [Monad m] (blake : List Request → m (List Reply))
    (history : HashCall → Request → m (Except HistoryStaged.Error (List Reply)))
    (note : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (sapling : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt)
    (profile : Profile := {}) : m (Except Error Accepted) :=
  match check scope receipts profile with
  | .error e => pure (.error e)
  | .ok () => MixedBlockValidation.finishM blake history note sapling job noteJob scope receipts

end Zcash.Validation.Historical.RecoveryKeys
