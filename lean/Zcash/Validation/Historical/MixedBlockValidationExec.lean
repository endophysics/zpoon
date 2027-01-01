module

public import Zcash.Validation.Historical.Exec
public import Zcash.Validation.Historical.HistoryExec
public import Zcash.Validation.Historical.HistoryStaged
public import Zcash.Validation.Historical.MixedBlockCommitmentsExec
public import Zcash.Validation.Historical.MixedBlockCommitmentsStaged
public import Zcash.Validation.Historical.MixedBlockValidationSpec
public import Zcash.Validation.Historical.ConcreteSprout
public import Zcash.Validation.Historical.NoteTreeValidation
public import Zcash.Validation.Historical.SaplingTreeValidation
public import Zcash.Validation.Historical.SigopsExec
public import Zcash.Validation.Historical.ScriptExecutionExec
public import Zcash.Validation.Historical.SaplingAuthorizationExec
public import Zcash.Validation.Historical.SaplingV4Exec
public import Zcash.Validation.Historical.JoinSplitPlan.Staged
public import Zcash.Primitives.Sha256.Exec
public import Zcash.Validation.Historical.IronwoodRecoveryExec
public import Zcash.Validation.Historical.SaplingRecoveryExec
public import Zcash.Commitments.HistoryAuthorization.Exec

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockValidation

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Commitments.Historical
open Zcash.Commitments.History (HashCall Plan)
open Zcash.Primitives.Historical
open Zcash.Pools.Orchard.NoteTree (Sinsemilla combine)
open Zcash.Pools.Sapling.NoteTree (Pedersen)

/-- Failures introduced by the source-bound mixed-block adapter. Existing
preparation and completion failures retain their original error values, while
the staged constructor keeps its own checked-transport error distinct. -/
inductive Error where
  | commitments (error : MixedBlockCommitments.Error)
  | staged (error : MixedBlockCommitments.Staged.Error)
  | transactionRoot
  | policy (selection : PolicySelection)
  | policyMismatch
  | prepare (error : RuleError)
  | missingParentHistory
  | historyAuthorization (error : Zcash.Primitives.Blake2b256.Batch.Error)
  | headerCommitment
  | combinedReceipt
  | sigopsProvider
  | scriptExecution (error : ScriptExecution.Error)
  | completion (error : RejectReason)
  | history (error : CheckedHistory.Error)
  | historyTransport (error : HistoryStaged.Error)
  | noteTree (error : NoteTreeValidation.Error)
  | noteTreeTransport (error : NoteTreeStaged.Error)
  | saplingTree (error : SaplingTreeValidation.Error)
  | saplingTreeTransport (error : SaplingTreeStaged.Error)
  | sproutConstruction (error : SproutConstruction.Error)
  | sproutNativeRefusal (kind : JobKind)
  | sproutCurrentComparison
  | sproutTraceComparison
  | saplingInputs (error : SaplingAuthorization.Error)
  | saplingV4Inputs (error : SaplingAuthorization.Error)
  | joinSplitInputs (error : JoinSplitPlan.Error)
  | ironwoodRecovery (error : IronwoodRecovery.Error)
  | saplingRecovery (error : SaplingRecovery.Error)
  deriving DecidableEq

open Zcash.Primitives.Blake2b256.Batch (Reply Request)
attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure Except.mapError


/-- Resolve the next-height policy from the checked profile rather than from a
transaction format or a caller-provided era. -/
def selectNextPolicy (state : State) : Except Error Policy :=
  match selectPolicy state.profile (candidate state) with
  | .selected selected => .ok selected
  | selection => .error (.policy selection)

/-- Only the unsupported NU8 boundary is checked early; all older failures
retain their existing decoding and preparation precedence. -/
def nu8Preflight (state : State) : Bool :=
  nu8CutoffAt state.profile.consensus (state.height + 1)

theorem nu8Preflight_selectAt (state : State) (boundary : nu8Preflight state = true) :
    selectAt state.profile.consensus ⟨⟨state.height⟩, state.height + 1⟩ = .unsupportedNu8 :=
  nu8CutoffAt_selectAt state.profile.consensus state.height boundary

/-- Prepare the existing historical validator on the block assembled by the
mixed commitment constructor. This is a component entry point for a staged
constructor; it validates root and policy bindings but makes no source claim
about a caller-supplied `Result`. -/
def prepareFromResult (state : State) (commitments : MixedBlockCommitments.Result)
    (receivedAt : Nat) : Except Error Prepared := do
  if nu8Preflight state then
    .error (.prepare (.unsupported .nu8))
  if commitments.transactionTree.root != commitments.projection.block.merkleRoot then
    .error .transactionRoot
  let selected ← selectNextPolicy state
  let _ ← (NoteTreeValidation.preflight state selected.orchard selected.ironwood).mapError .noteTree
  let prepared ← (prepareBlock state commitments.projection.block receivedAt).mapError .prepare
  if prepared.era ≠ selected.era ∨ prepared.effective ≠ selected then
    .error .policyMismatch
  pure ⟨commitments, selected, prepared⟩

theorem prepareFromResult_nu8 (state : State) (commitments : MixedBlockCommitments.Result)
    (receivedAt : Nat) (boundary : nu8Preflight state = true) :
    prepareFromResult state commitments receivedAt = .error (.prepare (.unsupported .nu8)) := by
  simp [prepareFromResult, boundary]

/-- Check the source-derived history-and-authorization header component with a
pure BLAKE2b interpretation. The retained parent is read before any completion
or epoch installation. -/
def checkHeader (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (scope : Prepared) : Except Error HeaderChecked :=
  match scope.selected.headerRoot with
  | .historyAndAuthorization =>
      match scope.prepared.before.history with
      | none => .error .missingParentHistory
      | some parent =>
          let combined := Zcash.Commitments.HistoryAuthorization.combine blake parent.root
            scope.commitments.authorizationRoot
          if scope.prepared.block.commitment = combined then
            .ok ⟨scope, some combined⟩
          else .error .headerCommitment
  | _ => .ok ⟨scope, none⟩



private def historyFailure : CheckedHistory.Error → Error
  | .combinedReceipt => .combinedReceipt
  | .rejected reason => .completion reason
  | error => .history error

/-- Only an exact failing Sapling append prefix is a refusal of the
redundant comparison. Other failures stay with the receipt owner. -/
private def saplingRefusedFor (prepared : Zcash.Validation.Historical.Prepared)
    (jobs : List Job) (receipts : List Receipt) : Bool :=
  match receipts.getLast? with
  | some receipt => receipt.job.kind == .saplingAppend && !receipt.ok &&
      exactFailedPrefix prepared jobs receipts
  | none => false

@[no_expose]
def saplingRefused (prepared : Zcash.Validation.Historical.Prepared) (receipts : List Receipt) : Bool :=
  saplingRefusedFor prepared prepared.jobs receipts

def compareSapling (native : Completion) (computed : TreeState) : Except Error Completion :=
  if computed = native.sapling then .ok { native with sapling := computed }
  else .error (.saplingTree .comparison)

abbrev SproutReady := ConcreteSprout.Ready

/-- Derive the Sprout construction before making it available to either finisher.
Missing anchors and spent capacity are candidate failures, not native verdicts. -/
def prepareSprout (scope : Prepared) : Except Error (SproutReady scope) :=
  (ConcreteSprout.prepare scope).mapError .sproutConstruction

/-- The append job runs even without JoinSplits. Its writer encodes the checked
unchanged tree, not necessarily the bytes preserved by local construction.
With JoinSplits, construction has already checked and encoded the append. -/
def sproutNativeCurrent (computed : SproutConstruction.Result) : Option TreeState :=
  match computed.rows with
  | [] => (SproutConstruction.readTree computed.current).toOption.map fun tree =>
      { computed.current with frontier := Zcash.Pools.Sprout.NoteTree.encode tree }
  | _ :: _ => some computed.current

/-- Both native Sprout results are mandatory comparisons, never replacement data.
Check the writer forms, then restore the exact locally selected caches for
installation and for the historical trace association check. -/
def compareSprout (native : Completion) (computed : SproutConstruction.Result) : Except Error Completion :=
  if sproutNativeCurrent computed ≠ some native.sprout then .error .sproutCurrentComparison
  else if native.trace ≠ computed.nativeTrace then .error .sproutTraceComparison
  else .ok { native with sprout := computed.current, trace := computed.trace }

def selectSprout {scope : Prepared} (selection : Option (SproutReady scope))
    (completed : Completion) : Except Error Completion :=
  match selection with
  | none => .ok completed
  | some ready => compareSprout completed ready.result

@[simp]
theorem selectSprout_none (scope : Prepared) (completed : Completion) :
    selectSprout (scope := scope) none completed = .ok completed := rfl

/-- An exact terminal Sprout refusal contradicts a successfully constructed
local plan. An unrelated terminal refusal still belongs to the old receipt
checker; an unattached receipt cannot be used to claim either kind of refusal. -/
def checkSproutRefusalFor (mode : ReceiptMode) (scope : Prepared) (receipts : List Receipt) :
    Except Error Unit :=
  match receipts.getLast? with
  | some receipt =>
    if (receipt.job.kind == .sproutAppend || receipt.job.kind == .sproutAnchorTrace) &&
        !receipt.ok && exactFailedPrefix scope.prepared (mode.jobs scope) receipts then
      .error (.sproutNativeRefusal receipt.job.kind)
    else .ok ()
  | none => .ok ()

@[inline]
def checkSproutRefusal (scope : Prepared) (receipts : List Receipt) : Except Error Unit :=
  checkSproutRefusalFor .native scope receipts

structure NoteFinalization where
  selected : CheckedHistory.Selection
  inputs : NoteTreeValidation.Inputs
  native : Completion

/-- Reject corrupt supplied caches before scheduling any note-tree work or
interpreting a native append refusal as candidate invalidity. The exact
receipt fold is reused for both redundant comparisons and MMR finalization. -/
private def planNotesFor (mode : ReceiptMode) (scope : Prepared) (receipts : List Receipt) :
    Except Error NoteFinalization := do
  let selected ← (CheckedHistory.selectWindows scope.prepared).mapError historyFailure
  let inputs ← (NoteTreeValidation.prepare scope.prepared scope.commitments.projection).mapError .noteTree
  let jobs := mode.jobs scope
  if let some pool := NoteTreeValidation.failedAppendFor scope.prepared jobs receipts then
    throw (.noteTree (.nativeRefusal pool))
  if saplingRefusedFor scope.prepared jobs receipts then throw (.saplingTree .nativeRefusal)
  let native ← (CheckedHistory.readCompletionFor scope.prepared jobs receipts).mapError historyFailure
  -- `finish` and `finishM` have already checked the authorization commitment.
  -- A contradiction in an otherwise successful reply is not a bad header.
  if !Sigops.agrees scope.commitments.projection scope.prepared receipts then throw .sigopsProvider
  let _ ← (IronwoodRecovery.check scope.commitments.projection scope.prepared receipts
    native.ironwoodRecovered).mapError .ironwoodRecovery
  let _ ← (SaplingRecovery.check scope.commitments.projection scope.prepared receipts
    native.recovered).mapError .saplingRecovery
  pure ⟨selected, inputs, native⟩

@[no_expose]
def planNotes (scope : Prepared) (receipts : List Receipt) : Except Error NoteFinalization :=
  planNotesFor .native scope receipts

@[no_expose]
def planHistory (checked : HeaderChecked) (notes : NoteFinalization) (completed : Completion) :
    Except Error (Plan (Plan (Except CheckedHistory.Error State))) :=
  (CheckedHistory.planCompleted checked.scope.prepared notes.selected completed checked.combined)
    |>.mapError historyFailure

/-- Legacy JoinSplit authorization uses local SHA-256. The staged path still
associates each of the two digest responses with its exact request. -/
@[no_expose]
def joinSplitSha (requests : List Zcash.Primitives.Sha256.Batch.Request) :
    List Zcash.Primitives.Sha256.Batch.Reply :=
  requests.map fun request => ⟨request, (Zcash.Primitives.Sha256.hash request.input).val⟩

/-- Local-only completion has no native Sapling authorization slots. Check
the whole residual inventory without reading any authorization payload. -/
private def checkNoAttachment (attachment : Receipt → Option α) (receipts : List Receipt) :
    Except SaplingAuthorization.Error Unit :=
  if receipts.all (fun receipt => (attachment receipt).isNone) then .ok ()
  else .error .association

@[no_expose] def checkModernFor (mode : ReceiptMode) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (scope : Prepared) (receipts : List Receipt) : Except SaplingAuthorization.Error Unit :=
  if mode.localSapling then checkNoAttachment Receipt.saplingAuthorization receipts
  else SaplingAuthorization.check blake scope.commitments.projection receipts

@[no_expose] def checkV4For (mode : ReceiptMode) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (scope : Prepared) (receipts : List Receipt) : Except SaplingAuthorization.Error Unit :=
  if mode.localSapling then checkNoAttachment Receipt.saplingV4Authorization receipts
  else SaplingV4.check blake scope.prepared scope.commitments.projection receipts

private abbrev BoundAccepted (scope : Prepared) := { result : Accepted // result.checked.scope = scope }

/-- Shared checked construction; local authorization for omitted proof or
signature obligations belongs to the caller. -/
private def finishBound (mode : ReceiptMode)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (sinsemilla : Sinsemilla)
    (pedersen : Pedersen) (scope : Prepared) (receipts : List Receipt)
    (sprout : Option (SproutReady scope)) : Except Error (BoundAccepted scope) := do
  let checked ← checkHeader blake scope
  let computed ← (Zcash.Pools.Orchard.NoteTree.Plan.eval (Zcash.Pools.Sapling.NoteTree.combine pedersen)
    (SaplingTreeValidation.plan scope.prepared scope.commitments.projection)).mapError .saplingTree
  let notes ← planNotesFor mode scope receipts
  let _ ← (checkModernFor mode blake scope receipts).mapError .saplingInputs
  let _ ← (ScriptExecution.check blake scope.commitments.projection scope.prepared receipts).mapError .scriptExecution
  let _ ← (checkV4For mode blake scope receipts).mapError .saplingV4Inputs
  let _ ← (JoinSplitPlan.check Zcash.Primitives.Sha256.hash blake scope.prepared
    scope.commitments.projection receipts).mapError .joinSplitInputs
  let modern ← (Zcash.Pools.Orchard.NoteTree.Plan.eval (combine sinsemilla)
    (NoteTreeValidation.plan notes.inputs notes.native)).mapError .noteTree
  let compared ← compareSapling modern computed
  let completed ← selectSprout sprout compared
  let parent ← planHistory checked notes completed
  let next ← (Plan.eval blake parent).mapError (fun e => .history (.history e))
  let installed ← (Plan.eval blake next).mapError (fun e => .history (.history e))
  let after ← installed.mapError historyFailure
  pure ⟨⟨⟨scope, checked.combined⟩, receipts, completed, after⟩, rfl⟩

/-- Complete the selected receipt schedule. Only callers that have checked
the omitted authorization obligations may publish a local-mode result. -/
@[no_expose, inline]
def finishFor (mode : ReceiptMode)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (sinsemilla : Sinsemilla)
    (pedersen : Pedersen) (scope : Prepared) (receipts : List Receipt)
    (sprout : Option (SproutReady scope)) : Except Error Accepted :=
  (finishBound mode blake sinsemilla pedersen scope receipts sprout).map Subtype.val

/-- Checked construction precedes both MMR phases. Neither the old opaque
append provider nor a caller chooses the installed tree values. -/
@[no_expose]
def finish (blake : Zcash.Primitives.Blake2b256.Interpretation) (sinsemilla : Sinsemilla)
    (pedersen : Pedersen) (scope : Prepared) (receipts : List Receipt)
    (sprout : Option (SproutReady scope) := none) : Except Error Accepted :=
  finishFor .native blake sinsemilla pedersen scope receipts sprout

/-- Execute the component header check through the associated BLAKE2b batch
interface. Transport checking remains inside `combineM`; truthfulness is a
separate premise of its refinement theorem. -/
def checkHeaderM [Monad m] (exchange : List Request → m (List Reply)) (job : Nat)
    (scope : Prepared) : m (Except Error HeaderChecked) :=
  match scope.selected.headerRoot with
  | .historyAndAuthorization =>
      match scope.prepared.before.history with
      | none => pure (.error .missingParentHistory)
      | some parent => do
          match ← Zcash.Commitments.HistoryAuthorization.combineM exchange job parent.root
              scope.commitments.authorizationRoot with
          | .error error => pure (.error (.historyAuthorization error))
          | .ok combined =>
              if scope.prepared.block.commitment = combined then
                pure (.ok ⟨scope, some combined⟩)
              else pure (.error .headerCommitment)
  | _ => pure (.ok ⟨scope, none⟩)

def noteContext (noteJob : Nat) (scope : Prepared) : NoteTreeStaged.Context :=
  ⟨noteJob, scope.prepared.block.hash, scope.prepared.before.tip, scope.prepared.block.rawSha256⟩

def saplingContext (noteJob : Nat) (scope : Prepared) : SaplingTreeStaged.Context :=
  ⟨noteJob, scope.prepared.block.hash, scope.prepared.before.tip, scope.prepared.block.rawSha256⟩

private def checkModernForM [Monad m] (mode : ReceiptMode)
    (exchange : List Request → m (List Reply)) (job : Nat)
    (scope : Prepared) (receipts : List Receipt) : m (Except SaplingAuthorization.Error Unit) :=
  if mode.localSapling then pure (checkNoAttachment Receipt.saplingAuthorization receipts)
  else SaplingAuthorization.checkM exchange job scope.commitments.projection receipts

private def checkV4ForM [Monad m] (mode : ReceiptMode)
    (exchange : List Request → m (List Reply)) (job : Nat)
    (scope : Prepared) (receipts : List Receipt) : m (Except SaplingAuthorization.Error Unit) :=
  if mode.localSapling then pure (checkNoAttachment Receipt.saplingV4Authorization receipts)
  else SaplingV4.checkM exchange job scope.prepared scope.commitments.projection receipts

private def withHistoryPlanM [Monad m] (mode : ReceiptMode) (exchange : List Request → m (List Reply))
    (noteExchange : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (saplingExchange : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (scope : Prepared) (receipts : List Receipt)
    (sprout : Option (SproutReady scope))
    (runHistory : HeaderChecked → Completion → Plan (Plan (Except CheckedHistory.Error State)) → ExceptT Error m α) :
    ExceptT Error m α := do
  let checked ← ExceptT.mk (checkHeaderM exchange job scope)
  let tree ← ExceptT.mk ((·.mapError Error.saplingTreeTransport) <$>
    SaplingTreeStaged.run saplingExchange (saplingContext noteJob scope)
      (SaplingTreeValidation.plan scope.prepared scope.commitments.projection))
  let computed ← ExceptT.mk (pure (tree.mapError Error.saplingTree))
  let notes ← ExceptT.mk (pure (planNotesFor mode scope receipts))
  let _ ← ExceptT.mk ((·.mapError Error.saplingInputs) <$> checkModernForM mode exchange job scope receipts)
  let _ ← ExceptT.mk ((·.mapError Error.scriptExecution) <$>
    ScriptExecution.checkM exchange job scope.commitments.projection scope.prepared receipts)
  let _ ← ExceptT.mk ((·.mapError Error.saplingV4Inputs) <$> checkV4ForM mode exchange job scope receipts)
  let _ ← ExceptT.mk ((·.mapError Error.joinSplitInputs) <$>
    JoinSplitPlan.checkM (fun requests => pure (joinSplitSha requests)) exchange job scope.prepared
      scope.commitments.projection receipts)
  let built ← ExceptT.mk ((·.mapError Error.noteTreeTransport) <$>
    NoteTreeStaged.run noteExchange (noteContext noteJob scope) (NoteTreeValidation.plan notes.inputs notes.native))
  let modern ← ExceptT.mk (pure (built.mapError Error.noteTree))
  let compared ← ExceptT.mk (pure (compareSapling modern computed))
  let completed ← ExceptT.mk (pure (selectSprout sprout compared))
  let parent ← ExceptT.mk (pure (planHistory checked notes completed))
  runHistory checked completed parent

private def finishBoundM [Monad m] (mode : ReceiptMode) (exchange : List Request → m (List Reply))
    (historyExchange : HashCall → Request → m (Except HistoryStaged.Error (List Reply)))
    (noteExchange : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (saplingExchange : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (scope : Prepared) (receipts : List Receipt)
    (sprout : Option (SproutReady scope)) : m (Except Error (BoundAccepted scope)) :=
  (withHistoryPlanM mode exchange noteExchange saplingExchange job noteJob scope receipts sprout fun checked completed parent => do
    let next ← ExceptT.mk ((·.mapError Error.historyTransport) <$> HistoryStaged.run historyExchange job .parent parent)
    let installed ← ExceptT.mk ((·.mapError Error.historyTransport) <$> HistoryStaged.run historyExchange job .next next)
    let after ← ExceptT.mk (pure (installed.mapError historyFailure))
    pure ⟨⟨⟨scope, checked.combined⟩, receipts, completed, after⟩, rfl⟩ : ExceptT Error m (BoundAccepted scope)).run

/-- Staged receipt completion with the same local authorization obligations
as `finishFor`. -/
@[no_expose, inline]
def finishForM [Monad m] (mode : ReceiptMode) (exchange : List Request → m (List Reply))
    (historyExchange : HashCall → Request → m (Except HistoryStaged.Error (List Reply)))
    (noteExchange : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (saplingExchange : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (scope : Prepared) (receipts : List Receipt)
    (sprout : Option (SproutReady scope)) : m (Except Error Accepted) :=
  (·.map Subtype.val) <$> finishBoundM mode exchange historyExchange noteExchange saplingExchange
    job noteJob scope receipts sprout

/-- The real dependency-ordered exchanges use the very same note-tree and
history plans as pure construction. A refused round cannot feed the MMR. -/
@[no_expose]
def finishM [Monad m] (exchange : List Request → m (List Reply))
    (historyExchange : HashCall → Request → m (Except HistoryStaged.Error (List Reply)))
    (noteExchange : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (saplingExchange : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (scope : Prepared) (receipts : List Receipt)
    (sprout : Option (SproutReady scope) := none) : m (Except Error Accepted) :=
  finishForM .native exchange historyExchange noteExchange saplingExchange job noteJob scope receipts sprout

/-- Pure selected completion of the already bound Sprout construction. -/
def finishSprout (blake : Zcash.Primitives.Blake2b256.Interpretation) (sinsemilla : Sinsemilla)
    (pedersen : Pedersen) (scope : Prepared) (ready : SproutReady scope)
    (receipts : List Receipt) : Except Error Accepted := do
  checkSproutRefusal scope receipts
  finish blake sinsemilla pedersen scope receipts (some ready)

/-- Staged selected completion consumes exactly the same bound construction. -/
def finishSproutM [Monad m] (exchange : List Request → m (List Reply))
    (historyExchange : HashCall → Request → m (Except HistoryStaged.Error (List Reply)))
    (noteExchange : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (saplingExchange : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (scope : Prepared) (ready : SproutReady scope) (receipts : List Receipt) :
    m (Except Error Accepted) :=
  match checkSproutRefusal scope receipts with
  | .error e => pure (.error e)
  | .ok () => finishM exchange historyExchange noteExchange saplingExchange job noteJob scope receipts (some ready)

/-- Staged exact construction followed immediately by the same root, policy,
and preparation guards as `prepareFromResult`. No caller-supplied projection
or commitment result enters this route. -/
def prepareExactM [Monad m]
    (shaExchange : List Zcash.Primitives.Sha256.Batch.Request →
      m (List Zcash.Primitives.Sha256.Batch.Reply))
    (blakeExchange : List Request → m (List Reply)) (job : Nat) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat) : m (Except Error Prepared) := do
  if nu8Preflight state then
    pure (.error (.prepare (.unsupported .nu8)))
  else
    match ← MixedBlockCommitments.Staged.decodeExactM shaExchange blakeExchange job cursor with
    | .error error => pure (.error (.staged error))
    | .ok commitments => pure (prepareFromResult state commitments receivedAt)

/-- Decode original bytes once, construct both commitment trees, check their
transaction root against the original header, and only then enter preparation. -/
def prepare (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat) : Except Error Prepared := do
  if nu8Preflight state then
    .error (.prepare (.unsupported .nu8))
  let commitments ← MixedBlockCommitments.decodeExact sha blake cursor |>.mapError .commitments
  prepareFromResult state commitments receivedAt

theorem prepare_nu8 (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat)
    (boundary : nu8Preflight state = true) :
    prepare sha blake state cursor receivedAt = .error (.prepare (.unsupported .nu8)) := by
  simp [prepare, boundary]

theorem prepareExactM_nu8 [Monad m]
    (shaExchange : List Zcash.Primitives.Sha256.Batch.Request →
      m (List Zcash.Primitives.Sha256.Batch.Reply))
    (blakeExchange : List Request → m (List Reply)) (job : Nat) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat)
    (boundary : nu8Preflight state = true) :
    prepareExactM shaExchange blakeExchange job state cursor receivedAt =
      pure (.error (.prepare (.unsupported .nu8))) := by
  simp [prepareExactM, boundary]

/-- Full pure source-bound validation. Receipt jobs not related to the new
commitment are still checked by the existing completion path; their
cryptographic validity is deliberately not claimed by this endpoint. -/
def validateExact (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (sinsemilla : Sinsemilla)
    (pedersen : Pedersen) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat)
    (receipts : Zcash.Validation.Historical.Prepared → List Receipt) : Except Error Accepted := do
  let scope ← prepare sha blake state cursor receivedAt
  finish blake sinsemilla pedersen scope (receipts scope.prepared)

/-- Raw selected route. The receipt supplier receives the same original
preparation used for the construction, with no imported Sprout interpretation. -/
def validateExactSprout (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (sinsemilla : Sinsemilla)
    (pedersen : Pedersen) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat)
    (receipts : Zcash.Validation.Historical.Prepared → List Receipt) : Except Error Accepted := do
  let scope ← prepare sha blake state cursor receivedAt
  let ready ← prepareSprout scope
  finishSprout blake sinsemilla pedersen scope ready (receipts scope.prepared)

/-- The raw actor's only publication boundary. Preparation, note-tree
compression, comparison and history must all complete before a state changes. -/
def publishState (before : State) : Except ε Accepted → State
  | .error _ => before
  | .ok accepted => accepted.after

theorem publishState_error (before : State) (error : ε) :
    publishState before (.error error) = before := rfl

end Zcash.Validation.Historical.MixedBlockValidation
