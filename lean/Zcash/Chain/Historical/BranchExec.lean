module

public import Zcash.Chain.Historical.BranchJournal
public import Zcash.Validation.Historical.ConcreteBlakeExec
public import Zcash.Validation.Historical.ConcreteEquihash
public import Zcash.Validation.Historical.SaplingGroth16.LocalFinish
public import Zcash.Validation.Historical.ScriptLocal
public import Zcash.Validation.Historical.Ironwood.LocalFinish
public import Zcash.Pools.Sapling.Recovery.Stop
public import Zcash.Pools.Orchard.Recovery.Stop

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open Zcash.Pools.Sapling.NoteTree (Pedersen)
open Zcash.Commitments.History (HashCall)

inductive SaplingFailure where
  | association | source | signature (spend : Option Nat)
  | point (role : SaplingAuthorization.PointRole) (ordinal : Nat) (issue : SaplingAuthorization.PointIssue)
  | inventory (circuit : Zcash.Pools.Sapling.SaplingCircuitKind) (ordinal : Nat)
  | proof (circuit : Zcash.Pools.Sapling.SaplingCircuitKind) (ordinal : Nat)
      (error : Zcash.Primitives.Groth16.CheckError)
  deriving DecidableEq

inductive HeaderFailure where
  | equihash | proofOfWork | merkle | mutated
  deriving DecidableEq

/-- Preserve the actual locally reached prefix at the original recovery slot. -/
inductive RecoveryFailure where
  | sapling (job : Job) (index : Nat) (stop : Zcash.Pools.Sapling.Recovery.Local.Stop)
  | orchard (job : Job) (index : Nat) (stop : Zcash.Pools.Orchard.Recovery.LocalExec.Stop)
  | ironwood (job : Job) (index : Nat) (stop : Zcash.Pools.Orchard.Recovery.LocalExec.Stop)
  deriving DecidableEq

def RecoveryFailure.contractFailure : RecoveryFailure → Bool
  | .sapling _ _ stop => stop.contractFailure
  | .orchard _ _ stop | .ironwood _ _ stop => decide (stop.stage = .transcript ∨ stop.stage = .actionWidth)

inductive Failure where
  | stale | record | unavailable | resource | attemptBudget | spool | provider | signatureDeployment
  | wire (reason : Zcash.Block.Supported.Error)
  | localHeader (reason : HeaderFailure)
  | prepare (reason : MixedBlockValidation.Error)
  | finish (reason : MixedBlockValidation.Error)
  | localSapling (job : Job) (reason : SaplingFailure)
  | localAction (reason : Ironwood.LocalAuthorization.Error)
  | localRecovery (reason : RecoveryFailure)
  | nativeActionSignature (job : Job)
  deriving DecidableEq

def localSaplingFailure : SaplingGroth16.LocalFinishError → Failure
  | .validation e => .finish e
  | .authorization (.association job) => .localSapling job .association
  | .authorization (.authorization job e) => .localSapling job (match e with
      | .signature (.invalid _ spend) => .signature spend
      | .signature (.fields _ (.pointAt role ordinal issue)) => .point role ordinal issue
      | .signature _ => .source
      | .shape circuit ordinal => .inventory circuit ordinal
      | .proof circuit ordinal error => .proof circuit ordinal error)

/-- A request for a particular retained occurrence, not an image to install.
Even a matching key never supplies the restored bytes. -/
structure Handle where
  generation : Nat
  issued : Nat
  source : Input
  parent : State
  child : State

def handle (generation : Nat) (edge : Edge) : Handle :=
  ⟨generation, edge.issued, edge.source, edge.before, edge.after⟩

def applicable (generation : Nat) (child : State) (edge : Edge) (key : Handle) : Bool :=
  key.generation == generation && key.issued == edge.issued && decide (key.source = edge.source) &&
    sameState key.parent edge.before && sameState key.child edge.after && sameState child edge.after

/-- Persistent before-image, including entries overwritten without a change of key. -/
def restore (edge : Edge) : State := edge.before

def undo (generation : Nat) (path : Path) (key : Handle) : Except Failure Path :=
  match path.records with
  | [] => .error .unavailable
  | edge :: earlier =>
    if applicable generation path.state edge key then .ok ⟨restore edge, earlier⟩
    else .error .record

def rewind (generation : Nat) (path : Path) : List Handle → Except Failure Path
  | [] => .ok path
  | key :: keys => match undo generation path key with
    | .error reason => .error reason
    | .ok parent => rewind generation parent keys

/-- Only indices into this session's active stack are accepted on the wire.
An index on another fork or in the wrong position cannot select a substitute. -/
def selectHandles (generation : Nat) (edges : List Edge) (ids : List Nat) : Except Failure (List Handle) :=
  go edges ids []
where
  go : List Edge → List Nat → List Handle → Except Failure (List Handle)
    | _, [], acc => .ok acc.reverse
    | [], _ :: _, _ => .error .unavailable
    | edge :: edges, id :: ids, acc =>
      if edge.issued = id then go edges ids (handle generation edge :: acc) else .error .record

structure Interpreters where
  sha : Sha256.Interpretation
  blake : Blake2b256.Interpretation
  sinsemilla : Sinsemilla
  pedersen : Pedersen

/-- The constructor is private. In particular there is no public continuation
`Prepared → Accepted` and no apply-supplied-poststate operation. -/
structure Checked (c : Controller) (candidate : Candidate) where private mk ::
  result : MixedBlockValidation.Accepted
  localAuthorization : Option (Ironwood.SaplingInventory result.checked.scope)
  localAction : Option (Σ check : Zcash.Primitives.Ironwood.Input → Ironwood.LocalAuthorization.Verdict,
    Ironwood.LocalAuthorization.Inventory check result.checked.scope)

private def Checked.ofLocal {keys : SaplingGroth16.Keys} {c candidate}
    (accepted : SaplingGroth16.LocalAccepted keys) : Checked c candidate :=
  ⟨accepted.result, some ⟨keys, accepted.authorization⟩, none⟩

private def Checked.ofLocalProofs {check c candidate}
    (accepted : Ironwood.Finished check) : Checked c candidate :=
  ⟨accepted.result, accepted.sapling, accepted.action.map (⟨check, ·⟩)⟩

@[no_expose]
def validate (p : Interpreters) (c : Controller) (candidate : Candidate) :
    Except Failure (Checked c candidate) :=
  let input := candidate.source
  match MixedBlockValidation.prepare p.sha p.blake c.active.state ⟨input.raw, 0, input.raw.size⟩ input.receivedAt with
  | .error e => .error (.prepare e)
  | .ok scope => match MixedBlockValidation.finish p.blake p.sinsemilla p.pedersen scope candidate.receipts with
    | .error e => .error (.finish e)
    | .ok result => .ok (Checked.mk result none none)

theorem validate_steps {p c candidate} {accepted : Checked c candidate}
    (success : validate p c candidate = .ok accepted) :
    ∃ scope, MixedBlockValidation.prepare p.sha p.blake c.active.state
        ⟨candidate.source.raw, 0, candidate.source.raw.size⟩ candidate.source.receivedAt = .ok scope ∧
      MixedBlockValidation.finish p.blake p.sinsemilla p.pedersen scope candidate.receipts = .ok accepted.result := by
  unfold validate at success
  dsimp only at success
  split at success
  · contradiction
  · rename_i scope ready
    split at success
    · contradiction
    · rename_i result finished
      cases success
      exact ⟨scope, ready, finished⟩

def equihashFailure : ConcreteEquihash.Refusal → Failure
  | .unsupportedProfile | .header (.verifier .unsupportedProfile) => .unavailable
  | .header (.verifier .budget) => .resource
  | .association => .record
  | .invalidSolution => .localHeader .equihash
  | .nativeDisagreement | .header _ | .genesis _ => .provider

/-- Selection can use the same local gate as the staged history actor. Preparation
runs first so that the original parent, receipt time and local-future classification
are unchanged. Successful results carry the very same controller generation. -/
@[no_expose]
def validateEquihash (p : Interpreters) (c : Controller) (candidate : Candidate) :
    Except Failure (Checked c candidate) :=
  let input := candidate.source
  match MixedBlockValidation.prepare p.sha p.blake c.active.state ⟨input.raw, 0, input.raw.size⟩ input.receivedAt with
  | .error e => .error (.prepare e)
  | .ok scope =>
    match ConcreteEquihash.checkCandidate scope candidate.receipts with
    | .error e => .error (equihashFailure e)
    | .ok () =>
      match MixedBlockValidation.finish p.blake p.sinsemilla p.pedersen scope candidate.receipts with
      | .error e => .error (.finish e)
      | .ok result => .ok (Checked.mk result none none)

theorem validateEquihash_steps {p c candidate} {accepted : Checked c candidate}
    (success : validateEquihash p c candidate = .ok accepted) :
    ∃ scope, MixedBlockValidation.prepare p.sha p.blake c.active.state
        ⟨candidate.source.raw, 0, candidate.source.raw.size⟩ candidate.source.receivedAt = .ok scope ∧
      ConcreteEquihash.checkCandidate scope candidate.receipts = .ok () ∧
      MixedBlockValidation.finish p.blake p.sinsemilla p.pedersen scope candidate.receipts = .ok accepted.result := by
  unfold validateEquihash at success
  dsimp only at success
  split at success
  · contradiction
  · rename_i scope ready
    split at success
    · contradiction
    · rename_i checked
      split at success
      · contradiction
      · rename_i result finished
        cases success
        exact ⟨scope, ready, checked, finished⟩

/-- The transport may attach Script transcripts and veto publication after
checking exhaustion. It cannot provide an accepted result. -/
structure Exchanges (m : Type → Type) where
  blake : List Blake2b256.Batch.Request → m (List Blake2b256.Batch.Reply)
  history : HashCall → Blake2b256.Batch.Request → m (Except HistoryStaged.Error (List Blake2b256.Batch.Reply))
  note : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply))
  sapling : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply))
  noteJob : Nat
  receipts : List Receipt
  inspect : Except MixedBlockValidation.Error MixedBlockValidation.Accepted → m Unit

structure Backend (m : Type → Type) where
  sha : List Sha256.Batch.Request → m (List Sha256.Batch.Reply)
  blake : List Blake2b256.Batch.Request → m (List Blake2b256.Batch.Reply)
  authorize : MixedBlockValidation.Prepared → List Receipt → m (Exchanges m)
  job : Nat

def prepareM [Monad m] (backend : Backend m) (c : Controller) (input : Input) :=
  MixedBlockValidation.prepareExactM backend.sha backend.blake backend.job c.active.state
    ⟨input.raw, 0, input.raw.size⟩ input.receivedAt

@[no_expose]
def validateM [Monad m] (backend : Backend m) (c : Controller) (candidate : Candidate) :
    m (Except Failure (Checked c candidate)) := do
  match ← prepareM backend c candidate.source with
  | .error e => return .error (.prepare e)
  | .ok scope =>
    let x ← backend.authorize scope candidate.receipts
    let result ← MixedBlockValidation.finishM x.blake x.history x.note x.sapling backend.job x.noteJob scope x.receipts
    x.inspect result
    match result with
    | .error e => return .error (.finish e)
    | .ok accepted => return .ok (Checked.mk accepted none none)

theorem validateM_steps {backend : Backend Id} {c candidate} {accepted : Checked c candidate}
    (success : validateM backend c candidate = .ok accepted) :
    ∃ scope, prepareM backend c candidate.source = .ok scope ∧
      let x : Exchanges Id := backend.authorize scope candidate.receipts
      MixedBlockValidation.finishM x.blake x.history x.note x.sapling backend.job x.noteJob scope x.receipts =
        .ok accepted.result := by
  simp only [validateM, bind, pure] at success
  split at success
  · contradiction
  · rename_i scope ready
    split at success
    · contradiction
    · rename_i result finished
      cases success
      exact ⟨scope, ready, finished⟩

/-- The only new stack node is made from the exact current parent, bytes
and checked result. Generation is unbounded Nat, including after a rewind. -/
def install {c : Controller} {candidate : Candidate} (accepted : Checked c candidate) : Controller :=
  let edge : Edge := ⟨c.generation + 1, candidate.source, c.active.state, accepted.result⟩
  ⟨⟨accepted.result.after, edge :: c.active.records⟩, c.generation + 1⟩

abbrev Checker (m : Type → Type) :=
  (c : Controller) → (candidate : Candidate) → m (Except Failure (Checked c candidate))

/-- Only the original preparation selects the Sapling authorization sites.
The selected finisher consumes residual receipts and returns its own state. -/
@[no_expose]
def validateLocal (keys : SaplingGroth16.Keys) (p : Interpreters) : Checker Id := fun c candidate =>
  let input := candidate.source
  match MixedBlockValidation.prepare p.sha p.blake c.active.state
      ⟨input.raw, 0, input.raw.size⟩ input.receivedAt with
  | .error e => .error (.prepare e)
  | .ok scope =>
    match SaplingGroth16.finishLocal keys p.blake p.sinsemilla p.pedersen scope candidate.receipts with
    | .error e => .error (localSaplingFailure e)
    | .ok accepted => .ok (Checked.ofLocal accepted)

@[no_expose]
def validateLocalM [Monad m] (keys : SaplingGroth16.Keys) (backend : Backend m)
    (script : ScriptLocal.Profile := {}) (localSprout : Bool := false) : Checker m := fun c candidate => do
  match ← prepareM backend c candidate.source with
  | .error e => return .error (.prepare e)
  | .ok scope =>
    let ready : Except MixedBlockValidation.Error (Option (MixedBlockValidation.SproutReady scope)) :=
      if localSprout then some <$> MixedBlockValidation.prepareSprout scope else .ok none
    match ready with
    | .error e => return .error (.finish e)
    | .ok sprout =>
      let calls ← backend.authorize scope candidate.receipts
      unless script.check calls.receipts do return .error (.finish (.scriptExecution .association))
      let result ← SaplingGroth16.finishLocalM keys calls.blake calls.history calls.note calls.sapling
        backend.job calls.noteJob scope calls.receipts sprout
      match result with
      | .error (.authorization e) => return .error (localSaplingFailure (.authorization e))
      | .error (.validation e) =>
        calls.inspect (.error e)
        return .error (.finish e)
      | .ok accepted =>
        calls.inspect (.ok accepted.result)
        return .ok (Checked.ofLocal accepted)

/-- Only the terminal negative of the actual checked schedule can carry a
native signature diagnosis. In particular this is not inferred from wire JSON
or from an earlier local or header refusal. -/
private def actionFinishFailure (mode : Ironwood.ProofMode) (localSapling : Bool)
    (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) (error : MixedBlockValidation.Error) : Failure :=
  match mode, error, receipts.getLast? with
  | .localOnly, .completion .nativeInvalid, some receipt =>
    match receipt.job.kind with
    | .orchardSignatures | .ironwoodSignatures =>
      if exactFailedPrefix scope.prepared ((mode.receiptMode localSapling).jobs scope) receipts then
        .nativeActionSignature receipt.job
      else .finish error
    | _ => .finish error
  | _, _, _ => .finish error

/-- Finish the original preparation with the selected proof route. Staged
checks and recovery still use the same parent-dependent exchanges. -/
@[no_expose]
def validateLocalProofsM [Monad m]
    (check : Zcash.Primitives.Ironwood.Input → Ironwood.LocalAuthorization.Verdict)
    (mode : Ironwood.ProofMode) (keys : Option SaplingGroth16.Keys) (backend : Backend m)
    (script : ScriptLocal.Profile := {}) (localSprout : Bool := false) : Checker m := fun c candidate => do
  match ← prepareM backend c candidate.source with
  | .error e => return .error (.prepare e)
  | .ok scope =>
    let ready : Except MixedBlockValidation.Error (Option (MixedBlockValidation.SproutReady scope)) :=
      if localSprout then some <$> MixedBlockValidation.prepareSprout scope else .ok none
    match ready with
    | .error e => return .error (.finish e)
    | .ok sprout =>
      match Ironwood.preauthorize check mode scope with
      | .error e => return .error (.localAction e)
      | .ok token =>
        let calls ← backend.authorize scope candidate.receipts
        unless script.check calls.receipts do return .error (.finish (.scriptExecution .association))
        let result ← Ironwood.finishPreauthorizedM check mode keys calls.blake calls.history calls.note calls.sapling
          backend.job calls.noteJob scope token calls.receipts sprout
        match result with
        | .error (.sapling e) => return .error (localSaplingFailure (.authorization e))
        | .error (.action e) => return .error (.localAction e)
        | .error (.validation e) =>
          calls.inspect (.error e)
          return .error (actionFinishFailure mode keys.isSome scope calls.receipts e)
        | .ok accepted =>
          calls.inspect (.ok accepted.result)
          return .ok (Checked.ofLocalProofs accepted)

theorem validateLocalProofsM_steps {check mode keys} {backend : Backend Id} {script localSprout c candidate}
    {ok : Checked c candidate}
    (success : validateLocalProofsM check mode keys backend script localSprout c candidate = .ok ok) :
    ∃ (scope : MixedBlockValidation.Prepared) (sprout : Option (MixedBlockValidation.SproutReady scope))
      (token : Ironwood.Preauthorized check mode scope) (accepted : Ironwood.Finished check),
      prepareM backend c candidate.source = .ok scope ∧ Ironwood.preauthorize check mode scope = .ok token ∧
      (let calls := backend.authorize scope candidate.receipts
       Ironwood.finishLocalProofsM (m := Id) check mode keys calls.blake calls.history calls.note
         calls.sapling backend.job calls.noteJob scope calls.receipts sprout = .ok accepted) ∧
      ∃ same : accepted.result = ok.result,
        ok.localAuthorization = same ▸ accepted.sapling ∧
        ok.localAction = same ▸ (accepted.action.map (⟨check, ·⟩)) := by
  simp only [validateLocalProofsM, bind, pure] at success
  split at success
  · contradiction
  · rename_i scope ready
    split at success
    · contradiction
    · rename_i sprout sproutReady
      split at success
      · contradiction
      · rename_i token authorized
        split at success
        · split at success
          · contradiction
          · contradiction
          · contradiction
          · rename_i accepted finished
            rw [Ironwood.finishPreauthorizedM_eq token] at finished
            cases Except.ok.inj success
            exact ⟨scope, sprout, token, accepted, ready, authorized, finished, rfl, rfl, rfl⟩
        · contradiction

theorem validateLocal_steps {keys p c candidate} {ok : Checked c candidate}
    (success : validateLocal keys p c candidate = .ok ok) :
    ∃ (scope : MixedBlockValidation.Prepared) (accepted : SaplingGroth16.LocalAccepted keys),
      MixedBlockValidation.prepare p.sha p.blake c.active.state
        ⟨candidate.source.raw, 0, candidate.source.raw.size⟩ candidate.source.receivedAt = .ok scope ∧
      SaplingGroth16.finishLocal keys p.blake p.sinsemilla p.pedersen scope candidate.receipts = .ok accepted ∧
      accepted.result = ok.result := by
  unfold validateLocal at success
  dsimp only at success
  split at success
  · contradiction
  · rename_i scope ready
    split at success
    · contradiction
    · rename_i accepted done
      cases success
      exact ⟨scope, accepted, ready, done, rfl⟩

theorem validateLocalM_steps {keys} {backend : Backend Id} {script localSprout c candidate}
    {ok : Checked c candidate}
    (success : validateLocalM keys backend script localSprout c candidate = .ok ok) :
    ∃ (scope : MixedBlockValidation.Prepared) (sprout : Option (MixedBlockValidation.SproutReady scope))
      (accepted : SaplingGroth16.LocalAccepted keys),
      prepareM backend c candidate.source = .ok scope ∧
      (let calls := backend.authorize scope candidate.receipts
       SaplingGroth16.finishLocalM (m := Id) keys calls.blake calls.history calls.note calls.sapling
         backend.job calls.noteJob scope calls.receipts sprout = .ok accepted) ∧
      accepted.result = ok.result := by
  simp only [validateLocalM, bind, pure] at success
  split at success
  · contradiction
  · rename_i scope ready
    split at success
    · contradiction
    · rename_i sprout sproutReady
      split at success
      · split at success
        · contradiction
        · contradiction
        · rename_i accepted finished
          cases success
          exact ⟨scope, sprout, accepted, ready, finished, rfl⟩
      · contradiction

structure Stop where
  reason : Failure
  progress : Nat
  /-- Last scope handed to the checker, including the failing check. -/
  issued : Nat

/-- A failed attempt carries a stage and count, never a speculative path. -/
def rebuildM [Monad m] (check : Checker m) (work : Controller) (progress : Nat) :
    List Candidate → m (Except Stop Controller)
  | [] => pure (.ok work)
  | input :: rest => do
    match ← check work input with
    | .error e => return .error ⟨e, progress, work.generation⟩
    | .ok accepted => rebuildM check (install accepted) (progress + 1) rest

structure Outcome where
  published : Controller
  failure : Option Failure
  progress : Nat

def retire (c : Controller) : Controller := ⟨c.active, c.generation + 1⟩

def settle (original : Controller) (count : Nat) : Except Stop Controller → Outcome
  | .error stop => ⟨⟨original.active, stop.issued + 1⟩, some stop.reason, stop.progress⟩
  | .ok work => ⟨if count = 0 then retire work else work, none, count⟩

def switchM [Monad m] (check : Checker m) (c : Controller) (keys : List Handle)
    (blocks : List Candidate) : m Outcome := do
  match rewind c.generation c.active keys with
  | .error reason => return ⟨retire c, some reason, 0⟩
  | .ok base => return settle c blocks.length (← rebuildM check ⟨base, c.generation⟩ 0 blocks)

def switchBranch (p : Interpreters) (c : Controller) (keys : List Handle) (blocks : List Candidate) : Outcome :=
  switchM (m := Id) (validate p) c keys blocks

def advance (p : Interpreters) (c : Controller) (candidate : Candidate) : Outcome :=
  switchBranch p c [] [candidate]

def detach (c : Controller) (keys : List Handle) : Outcome :=
  match rewind c.generation c.active keys with
  | .error e => ⟨retire c, some e, 0⟩
  | .ok base => ⟨⟨base, c.generation + 1⟩, none, 0⟩

/-- Suspension retains only identity and announced jobs, never a resumable
hash/Script continuation. Resume reconstructs and checks the full context. -/
structure Pending where
  generation : Nat
  parent : State
  source : Input
  jobs : List Job

def pending (c : Controller) (source : Input) (scope : MixedBlockValidation.Prepared)
    (mode : MixedBlockValidation.ReceiptMode := .native) : Pending :=
  ⟨c.generation, c.active.state, source, mode.jobs scope⟩

/-- Gate the pending job list at the same scope as live authorization. The
token is intentionally not retained: a later resume freshly prepares and
authorizes its original bytes against the checked parent. -/
@[no_expose]
def pendingWithLocalActions (check : Zcash.Primitives.Ironwood.Input → Ironwood.LocalAuthorization.Verdict)
    (mode : Ironwood.ProofMode) (localSapling : Bool) (c : Controller) (source : Input)
    (scope : MixedBlockValidation.Prepared) : Except Failure Pending :=
  match Ironwood.preauthorize check mode scope with
  | .error error => .error (.localAction error)
  | .ok _ => .ok (pending c source scope (mode.receiptMode localSapling))

theorem pendingWithLocalActions_success {check mode localSapling c source scope plan}
    (returned : pendingWithLocalActions check mode localSapling c source scope = .ok plan) :
    ∃ token, Ironwood.preauthorize check mode scope = .ok token ∧
      plan = pending c source scope (mode.receiptMode localSapling) := by
  unfold pendingWithLocalActions at returned
  split at returned
  · contradiction
  · rename_i token authorized
    exact ⟨token, authorized, (Except.ok.inj returned).symm⟩

def current (c : Controller) (plan : Pending) (token : Nat) (source : Input) : Bool :=
  plan.generation == c.generation && token == plan.generation && decide (source = plan.source) &&
    sameState plan.parent c.active.state

/-- The issued owner travels with the response, independently of the CAS
on the outer command. Only the retained pending scope supplies its context. -/
structure LiveCompletion where
  owner : Nat
  response : Candidate

/-- Missing work may be retried. Substitution, reordering and duplication
are not coverage gaps. A complete answer still goes through the finisher. -/
def covered : List Job → List Job → Bool
  | [], _ => true
  | _ :: _, [] => false
  | j :: jobs, expected :: rest =>
    if j == expected then covered jobs rest else covered (j :: jobs) rest

def releaseLive (c : Controller) (plan : Pending) (answer : Outcome)
    (mode : MixedBlockValidation.ReceiptMode := .native) : Outcome :=
  if answer.failure.isNone then
    match answer.published.active.records.head? with
    | some edge =>
      if mode.jobs edge.result.checked.scope == plan.jobs then answer else ⟨retire c, some .stale, 0⟩
    | none => ⟨retire c, some .stale, 0⟩
  else answer

/-- Compare only externally requested rows for a live retry. The full internal
schedule remains bound to the freshly prepared result by `releaseLive`.
A finisher error after complete coverage never reopens a spent owner. -/
def resumeM [Monad m] (check : Checker m) (c : Controller) (plan : Pending)
    (live : LiveCompletion) (mode : MixedBlockValidation.ReceiptMode := .native)
    (wire : List Job → List Job := id) : m Outcome := do
  unless current c plan live.owner live.response.source do return ⟨retire c, some .stale, 0⟩
  let supplied := live.response.receipts.map (·.job)
  let requested := wire plan.jobs
  unless covered supplied requested do
    return ⟨retire c, some (.finish (.completion .receipt)), 0⟩
  -- A terminal negative can end a complete answer before the last job.
  -- The checker classifies its prefix; only positive omissions can retry.
  if supplied.length < requested.length && live.response.receipts.all (·.ok) then
    return ⟨c, some (.finish (.completion .receipt)), 0⟩
  return releaseLive c plan (← switchM check c [] [live.response]) mode

end Zcash.Chain.Historical.Branch
