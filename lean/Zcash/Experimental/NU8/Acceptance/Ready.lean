module

public import Zcash.Experimental.NU8.Acceptance.BatchEvidence
public import Zcash.Experimental.NU8.Monetary.TransparentValue

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Primitives Zcash.Experimental.NU8.ShieldedState
open Zcash.Validation.Historical
open Zcash.Pools.Sapling.NoteTree (Pedersen)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)

structure Answers where
  scripts : Policy.Answers
  old : OldScript.Transcript
  shielded : List MixedShielded.Evidence
  recovery : Economics.Replies

/-- The provider sees only requests for the current attempt. The final
comparison can report a mismatch or withhold publication, never supply a
child or replace any computed bytes. -/
structure Backend (m : Type → Type) where
  send : Block.Staged.ShaExchange
  header : Header.Request → m Header.Reply
  build : Authorization.PQ.Build
  collect : Economics.Candidate → MixedShielded.Plan → m (Except Failure Answers)
  sapling : SaplingExchange m
  action : ActionExchange m
  treeJob : Nat
  /-- Observations flow out only; no authorization decision is read back. -/
  milestone : String → m Unit
  compare : MMR → m (Except Failure (Option MMR))

structure BatchBackend (m : Type → Type) where
  ordinary : Backend m
  session : Nat
  realization : Parallel.Realization
  limits : Parallel.Limits
  collect : (p : Parallel.Plan) → m (Except Failure (Batch.Answers p))

/-- The issued journal is separate from the state installed by the consensus
transition. Discarding a candidate does not rewind the live budget. -/
structure Assurance where
  entries : List Parallel.SpendBatch.OwnedEntry
  audited : Bool
  positive : ∀ e ∈ entries, e.trial.sample.reply.verdict = .ok true

def Assurance.individual : Assurance := ⟨[], false, by simp⟩

def Assurance.batch (a : Assurance) := a.entries.map Parallel.SpendBatch.OwnedEntry.observation

def Assurance.tickets (a : Assurance) := a.entries.map (·.row.sequence)

structure Ready (q : Scope) where private mk ::
  after : State
  charges : Policy.Charges
  assurance : Assurance
  /-- Actual locally authorized occurrences. Retained edges keep this same
      value; a replacement reruns validation before issuing its own edge. -/
  localSapling : List LocalSaplingCheck.Evidence
  localActions : List MixedShielded.ActionEvidence
  /-- Physical outputs excluded by the source eligibility rule. This is
  read at issuance from the checked resolution, not inferred from balances. -/
  skippedOutputs : Int

def Ready.batch (out : Ready q) := out.assurance.batch

def transparentError : Transparent.Failure → Failure
  | .consensusPolicy e => Economics.classify e
  | .consensusScript i j cause => .rejected (.legacyScript i j cause)
  | .providerPolicy cause => Economics.classify cause
  | .providerOld _ => .operation .association "old script association"
  | .capability _ => .unsupportedCause .mode "transparent capability"

def mixedError : MixedShielded.Failure → Failure
  | .association => .provider "shielded association"
  | .invalid tx => .rejected (.shieldedAuthorization tx)
  | .invalidSpend tx index => .rejected (.actionSpend tx .ironwood index)

def constructionError : Trees.RunError → Failure
  | .construction e => treeFailure e
  | .saplingProvider .requestLimit | .modernProvider .requestLimit =>
    .quota {resource := .checkerBudget}
  | .saplingProvider _ => .provider "Sapling compression"
  | .modernProvider _ => .provider "Action compression"

structure Authorized where
  resources : Policy.PolicyChecked
  ledger : Economics.Checked
  localSapling : List LocalSaplingCheck.Evidence
  localActions : List MixedShielded.ActionEvidence

def authorizeWith (build : Authorization.PQ.Build) (c : Economics.Candidate)
    (scripts : Policy.Answers) (old : OldScript.Transcript)
    (shielded : Except MixedShielded.Failure Unit) (recovery : Economics.Replies)
    (localSapling : Unit → List LocalSaplingCheck.Evidence)
    (localActions : Unit → List MixedShielded.ActionEvidence) : Except Failure Authorized := do
  let charged ← (Transparent.check c.prepared build scripts old).mapError transparentError
  let _ ← shielded.mapError mixedError
  let x ← Economics.finish c recovery
  return ⟨charged,x,localSapling (),localActions ()⟩

def authorize (build : Authorization.PQ.Build) (c : Economics.Candidate) (w : Work)
    (r : Answers) : Except Failure Authorized :=
  authorizeWith build c r.scripts r.old (MixedShielded.finish w.plan r.shielded) r.recovery
    (fun _ => r.shielded.filterMap MixedShielded.Evidence.local?)
    (fun _ => r.shielded.filterMap MixedShielded.Evidence.action?)

def authorizeBatch (build : Authorization.PQ.Build) (p : Parallel.Plan) (r : Batch.Answers p) :
    Except Failure Authorized :=
  authorizeWith build p.owner.candidate r.scripts r.old (Batch.finish p r.shielded) r.recovery
    (fun _ => r.shielded.filterMap Batch.Reply.local?)
    (fun _ => r.shielded.filterMap Batch.Reply.action?)

def historyFor (q : Scope) (c : Economics.Candidate) (w : Work) (trees : TreesAt) : Except Failure MMR :=
  History.construct q.before c.prepared.block w.effects.rows
    (assemble q.before.asState w.effects trees).historyRoots

/-- Internal only. No exported function accepting an arbitrary tree triple,
MMR or ledger can produce a publication ticket. -/
private def issue (q : Scope) (c : Economics.Candidate) (w : Work) (a : Authorized)
    (trees : TreesAt) (mmr : MMR) (assurance : Assurance := .individual) : Except Failure (Ready q) :=
  if q.before.sprout.valueBalance = a.ledger.balances.physical.sprout then
    let pools := assemble q.before.asState w.effects trees
    .ok ⟨child q c.prepared.block w.header pools a.ledger mmr,
      a.resources.charges,assurance,a.localSapling,a.localActions,
      Monetary.skippedOutputValue c.prepared.proposal.rows⟩
  else .error (.provider "Sprout ledger disagreement")

private def admit (q : Scope) : Except Failure Unit :=
  if Supported q then .ok () else .error (domainFailure q)

/-- Additional local checks can withhold authorization but cannot alter the
resolved work, replace any native answer or circumvent `authorize` or `issue`. -/
@[no_expose] def validateGuarded (gate : MixedShielded.Plan → Except Failure Unit)
    (sha : Sha256.Interpretation) (pedersen : Pedersen) (sinsemilla : Sinsemilla)
    (build : Authorization.PQ.Build) (q : Scope) (header : Header.Reply) (r : Answers) :
    Except Failure (Ready q) := do
  let _ ← admit q
  let c ← Economics.prepare sha q
  let w ← beginChecks q c header
  let _ ← gate w.plan
  let a ← authorize build c w r
  let trees ← (Trees.construct pedersen sinsemilla w.effects.inputs).mapError treeFailure
  let mmr ← historyFor q c w trees
  issue q c w a trees mmr

@[no_expose] def validate (sha : Sha256.Interpretation) (pedersen : Pedersen) (sinsemilla : Sinsemilla)
    (build : Authorization.PQ.Build) (q : Scope) (header : Header.Reply) (r : Answers) :
    Except Failure (Ready q) :=
  validateGuarded (fun _ => .ok ()) sha pedersen sinsemilla build q header r

def saplingContext (q : Scope) (job : Nat) (c : Economics.Candidate) : SaplingTreeStaged.Context :=
  ⟨job,c.prepared.block.headerId,q.before.tip,c.prepared.block.fingerprint⟩

def actionContext (q : Scope) (job : Nat) (c : Economics.Candidate) : NoteTreeStaged.Context :=
  ⟨job,c.prepared.block.headerId,q.before.tip,c.prepared.block.fingerprint⟩

private def comparison (mmr : MMR) : Except Failure (Option MMR) → Except Failure Unit
  | .error e => .error e
  | .ok none => .ok ()
  | .ok (some observed) => (History.compare mmr observed).map fun _ => ()

/-- Each collector supplies only the authorization inputs to one common
candidate pipeline. Issuance remains after the tree, history and comparison gates. -/
private def validateWithM [Monad m] (backend : Backend m) (q : Scope)
    (checked : (c : Economics.Candidate) → Work → m (Except Failure (Authorized × Assurance))) :
    m (Except Failure (Ready q)) := do
  let .ok () := admit q | return .error (domainFailure q)
  backend.milestone "admitted"
  match Economics.staged backend.send q with
  | .error e => return .error e
  | .ok c =>
    backend.milestone "prepared"
    let header ← Header.checkM backend.header q c.prepared.block
    match beginWithHeader q c header with
    | .error e => return .error e
    | .ok w =>
      backend.milestone "planned"
      match ← checked c w with
      | .error e => return .error e
      | .ok (a, assurance) =>
        backend.milestone "authorized"
        match ← Trees.run backend.sapling backend.action (saplingContext q backend.treeJob c)
            (actionContext q backend.treeJob c) w.effects.inputs with
        | .error e => return .error (constructionError e)
        | .ok trees =>
          backend.milestone "built"
          match historyFor q c w trees with
          | .error e => return .error e
          | .ok mmr =>
            backend.milestone "constructed"
            match comparison mmr (← backend.compare mmr) with
            | .error e => return .error e
            | .ok _ => return issue q c w a trees mmr assurance

private def readOrdinary [Monad m] (backend : Backend m) (c : Economics.Candidate) (w : Work) :
    m (Except Failure (Authorized × Assurance)) := do
  match ← backend.collect c w.plan with
  | .error e => return .error e
  | .ok r =>
    backend.milestone "collected"
    return (authorize backend.build c w r).map (·,Assurance.individual)

@[no_expose] def validateM [Monad m] (backend : Backend m) (q : Scope) :
    m (Except Failure (Ready q)) :=
  validateWithM backend q (readOrdinary backend)

private def readBatch [Monad m] (backend : BatchBackend m) (c : Economics.Candidate) (w : Work) :
    m (Except Failure (Authorized × Assurance)) := do
  let p := Parallel.Plan.ofPrepared backend.session backend.realization backend.limits c w.plan
  match ← backend.collect p with
  | .error e => return .error e
  | .ok r =>
    backend.ordinary.milestone "collected"
    return (authorizeBatch backend.ordinary.build p r).map (·,⟨r.entries,r.audited,r.entries_positive⟩)

/-- The only conditional issuance path: the collector cannot supply either a
replacement plan or candidate. Strict collection produces real receipts, so
the installed edge carries no conditional event in that mode. -/
@[no_expose] def validateBatchM [Monad m] (backend : BatchBackend m) (q : Scope) :
    m (Except Failure (Ready q)) :=
  validateWithM backend.ordinary q (readBatch backend)

end Zcash.Experimental.NU8.Acceptance
