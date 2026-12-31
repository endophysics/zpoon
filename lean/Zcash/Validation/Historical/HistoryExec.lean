module

public import Zcash.Block.Supported.Exec
public import Zcash.Commitments.History.CacheExec
public import Zcash.Validation.Historical.Exec
public import Zcash.Validation.Historical.HistorySpec

@[expose] public section

namespace Zcash.Validation.Historical.CheckedHistory

open Zcash.Types Zcash.Network.Historical Zcash.Upgrades.Historical
open Zcash.Primitives.Historical Zcash.Commitments.History

inductive Error where
  | rejected (reason : RejectReason)
  | history (error : Zcash.Commitments.History.Error)
  | receiptDisagreement
  | combinedReceipt
  | nativeHistoryFailure
  | nativeHistoryShape
  | constructedHistoryShape
  | policy
  | rawFraming
  | rawMismatch
  deriving DecidableEq

/-- One traversal of the candidate occurrences, no materialized count lists. -/
def countActivities {α : Type} (activity : α → Activity) (transactions : List α) : Counts :=
  transactions.foldl (init := ⟨0, 0, 0⟩) fun counts tx =>
    let pools := activity tx
    ⟨counts.sapling + (if pools.sapling then 1 else 0),
      counts.orchard + (if pools.orchard then 1 else 0),
      counts.ironwood + (if pools.ironwood then 1 else 0)⟩

def windowAt (consensus : Consensus) (height : Nat) : Option Window :=
  (eraAt consensus height).bind (window consensus.activations height)

/-- Keep the epoch used by the header distinct from the epoch selected for
installation. The existing policy governs admission and reset. -/
structure Selection where
  retained : Option Window
  next : Option Window
  deriving DecidableEq

def windowsAgree (prepared : Prepared) (chosen : Selection) : Bool :=
  prepared.effective.history.required == chosen.next.isSome &&
    match chosen.next with
    | none => chosen.retained.isNone
    | some candidate =>
      let reset := candidate.start == prepared.before.height + 1
      candidate.epoch.branch.toNat == prepared.effective.history.branch &&
        prepared.effective.history.reset == reset &&
        (reset || decide (chosen.retained = some candidate))

def selectWindows (prepared : Prepared) : Except Error Selection := do
  let consensus := prepared.before.profile.consensus
  let height := prepared.before.height + 1
  require (selectAt consensus ⟨⟨prepared.before.height⟩, height⟩ = .selected prepared.effective) .policy
  let chosen : Selection := ⟨windowAt consensus prepared.before.height, windowAt consensus height⟩
  require (windowsAgree prepared chosen) .policy
  pure chosen

private def retainedHeaderMismatch (prepared : Prepared) : Bool :=
  match prepared.effective.headerRoot with
  | .activationZero => !expectedCommitment prepared prepared.before.sapling.current.root
  | .parentHistory =>
    prepared.before.history.isSome && !expectedCommitment prepared prepared.before.sapling.current.root
  | _ => false

/-- The pinned historical adapter checks the Heartwood sentinel and the
retained V1 parent root during its history job. Preserve the existing
rejection for that mismatch against a retained accepted parent, not for other
native MMR refusals. A supplied root does not establish parent ancestry. -/
@[no_expose]
def readCompletionFor (prepared : Prepared) (jobs : List Job) (receipts : List Receipt) :
    Except Error Completion :=
  if exactFailedPrefix prepared jobs receipts then
    if receipts.getLast?.any (fun receipt => receipt.job.kind == .historyAppend) &&
        !retainedHeaderMismatch prepared then
      .error .nativeHistoryFailure
    else .error (.rejected .nativeInvalid)
  else (completeReceipts prepared jobs receipts 0).mapError .rejected

@[inline]
def readCompletion (prepared : Prepared) (receipts : List Receipt) : Except Error Completion :=
  readCompletionFor prepared prepared.jobs receipts

def retainedPlan (before : State) (retained : Option Window) : Except Error (Plan Frontier) :=
  match retained, before.history with
  | none, none => .ok (pure Frontier.empty)
  | some old, some history => .ok (importPlan old.epoch old.start before.height history)
  | _, _ => .error (.history .branch)

/-- All input-field and next-size bounds are checked before any hashing. The
roots are explicitly separated from unrelated completion fields. -/
def candidateLeafForRoots (prepared : Prepared) (roots : PoolRoots)
    (next : Option Window) : Except Error (Option (Window × Node)) := do
  let some candidate := next | return none
  let height := prepared.before.height + 1
  require (cacheCapacity (height - candidate.start + 1)) (.history .capacity)
  let fields := leafFields candidate.epoch.format height prepared.block
    (countActivities projectedActivity prepared.block.transactions) roots
  let leaf ← (makeLeaf candidate.epoch.format fields).mapError (fun e => .history (.node e))
  pure (some (candidate, leaf))

@[inline]
def candidateLeaf (prepared : Prepared) (completed : Completion)
    (next : Option Window) : Except Error (Option (Window × Node)) :=
  candidateLeafForRoots prepared (PoolRoots.ofCompletion completed) next

def nextPlan (height : Nat) (retained : Frontier) : Option (Window × Node) → Plan (Option Zcash.Commitments.Historical.History)
  | none => pure none
  | some (candidate, leaf) => do
    let base := if candidate.start = height then Frontier.empty else retained
    let advanced ← appendPlan candidate.epoch base leaf
    let root ← rootPlan candidate.epoch advanced
    let history ← Plan.ofExcept (exportHistory candidate.epoch advanced root)
    pure (some history)

/-- The native result is a redundant comparison only. Install the constructed
value through the existing acceptance checks, including old-parent commitment
validation and all unrelated state effects. -/
def install (prepared : Prepared) (completed : Completion)
    (constructed : Option Zcash.Commitments.Historical.History) : Except Error State := do
  let installation := { completed with history := constructed }
  -- Check our own invariant before interpreting an inequality as provider disagreement.
  let _ ← (completedHistory prepared installation).mapError fun _ => .constructedHistoryShape
  if completed.history = constructed then
    (acceptPrepared prepared installation).mapError .rejected
  else .error .receiptDisagreement

/-- The retained-parent commitment and both MMR phases consume the same
completion. The raw mixed route supplies its already compared note trees;
the projected compatibility route supplies the native receipt fold. -/
def planCompleted (prepared : Prepared) (selected : Selection) (completed : Completion)
    (requiredCombined : Option Hash32) : Except Error (Plan (Plan (Except Error State))) := do
  require (requiredCombined.all fun expected => completed.blockCommitment == some expected) .combinedReceipt
  require (expectedCommitment prepared completed.sapling.root completed.blockCommitment)
    (match prepared.effective.headerRoot, prepared.before.history with
     | .parentHistory, none | .historyAndAuthorization, none => .history .branch
     | _, _ => .rejected .commitment)
  let _ ← (completedHistory prepared completed).mapError fun
    | .history => .nativeHistoryShape
    | reason => .rejected reason
  let old ← retainedPlan prepared.before selected.retained
  let candidate ← candidateLeaf prepared completed selected.next
  pure (do
    let retained ← old
    pure (do
      let built ← nextPlan (prepared.before.height + 1) retained candidate
      pure (install prepared completed built)))

def planFinalization (prepared : Prepared) (receipts : List Receipt) (requiredCombined : Option Hash32) :
    Except Error (Completion × Plan (Plan (Except Error State))) := do
  let selected ← selectWindows prepared
  let completed ← readCompletion prepared receipts
  let parent ← planCompleted prepared selected completed requiredCombined
  pure (completed, parent)

/-- Reconstruct the retained cache under its own branch before starting the
candidate phase. The ordinary worker has no separate computed header value. -/
def prepareFinalization (prepared : Prepared) (receipts : List Receipt) :
    Except Error (Plan (Plan (Except Error State))) := do
  let (_, parent) ← planFinalization prepared receipts none
  pure parent

/-- Checked pure entry point for a `Prepared` produced by `prepareBlock`.
The staging counterpart consumes exactly the two plans above. -/
def finalize (hash : Zcash.Primitives.Blake2b256.Interpretation) (prepared : Prepared)
    (receipts : List Receipt) : Except Error State := do
  let old ← prepareFinalization prepared receipts
  let next ← (Plan.eval hash old).mapError .history
  let result ← (Plan.eval hash next).mapError .history
  result

def activitiesMatch : List Zcash.Transaction.Supported.View → List Transaction → Bool
  | [], [] => true
  | view :: views, tx :: txs =>
    decide (wireActivity view = projectedActivity tx) && activitiesMatch views txs
  | _, _ => false

/-- Narrow raw-source composition; no dependency on V6 TxID or authorization
semantics. The projected path may instead retain `FaithfulBlockProjection`. -/
def checkRawFields (headerId fingerprint : ByteArray → Hash32) (raw : ByteArray)
    (block : Block) : Except Error Unit := do
  let view ← (Zcash.Block.Supported.decodeExact ⟨raw, 0, raw.size⟩).mapError (fun _ => .rawFraming)
  require (RawHeaderMatches headerId fingerprint raw view.header block &&
    activitiesMatch view.transactions block.transactions) .rawMismatch

def finalizeRaw (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (headerId fingerprint : ByteArray → Hash32) (raw : ByteArray) (prepared : Prepared)
    (receipts : List Receipt) : Except Error State := do
  checkRawFields headerId fingerprint raw prepared.block
  finalize hash prepared receipts

end Zcash.Validation.Historical.CheckedHistory
