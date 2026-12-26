module

public import Zcash.Experimental.NU8.Acceptance.Assembly
public import Zcash.Experimental.NU8.Acceptance.Transparent
public import Zcash.Experimental.NU8.Acceptance.MixedShieldedFinish
public import Zcash.Experimental.NU8.Acceptance.Digest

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

structure Ready (q : Scope) where private mk ::
  after : State
  charges : Policy.Charges

def transparentError : Transparent.Failure → Failure
  | .consensusPolicy e => Economics.classify e
  | .consensusScript i j _ => .rejected s!"legacy script {i}:{j}"
  | .providerPolicy _ => .provider "transparent association"
  | .providerOld _ => .provider "old script association"
  | .capability _ => .unsupported "transparent capability"

def mixedError : MixedShielded.Failure → Failure
  | .association => .provider "shielded association"
  | .invalid => .rejected "shielded authorization"

def constructionError : Trees.RunError → Failure
  | .construction e => treeFailure e
  | .saplingProvider .requestLimit | .modernProvider .requestLimit => .operational "tree request"
  | .saplingProvider _ => .provider "Sapling compression"
  | .modernProvider _ => .provider "Action compression"

structure Work where
  header : HeaderRecord
  effects : ShieldedState.Prepared
  plan : MixedShielded.Plan

def beginWithHeader (q : Scope) (c : Economics.Candidate)
    (header : Except Failure HeaderRecord) : Except Failure Work := do
  let h ← header
  let p ← effects q.before c.prepared
  let plan ← (MixedShielded.prepare c.prepared).mapError (.unsupported ∘ ("shielded schedule: " ++ ·))
  return ⟨h,p,plan⟩

def beginChecks (q : Scope) (c : Economics.Candidate) (reply : Header.Reply) : Except Failure Work :=
  beginWithHeader q c (Header.check q c.prepared.block reply)

structure Authorized where
  resources : Policy.PolicyChecked
  ledger : Economics.Checked

def authorize (build : Authorization.PQ.Build) (c : Economics.Candidate) (w : Work)
    (r : Answers) : Except Failure Authorized := do
  let charged ← (Transparent.check c.prepared build r.scripts r.old).mapError transparentError
  let _ ← (MixedShielded.finish w.plan r.shielded).mapError mixedError
  let x ← Economics.finish c r.recovery
  return ⟨charged,x⟩

def historyFor (q : Scope) (c : Economics.Candidate) (w : Work) (trees : TreesAt) : Except Failure MMR :=
  History.construct q.before c.prepared.block w.effects.rows
    (assemble q.before.asState w.effects trees).historyRoots

/-- Internal only. No exported function accepting an arbitrary tree triple,
MMR or ledger can produce a publication ticket. -/
private def issue (q : Scope) (c : Economics.Candidate) (w : Work) (a : Authorized)
    (trees : TreesAt) (mmr : MMR) : Except Failure (Ready q) :=
  if q.before.sprout.valueBalance = a.ledger.balances.physical.sprout then
    let pools := assemble q.before.asState w.effects trees
    .ok ⟨child q c.prepared.block w.header pools a.ledger mmr,a.resources.charges⟩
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

@[no_expose] def validateM [Monad m] (backend : Backend m) (q : Scope) :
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
      match ← backend.collect c w.plan with
      | .error e => return .error e
      | .ok r =>
        backend.milestone "collected"
        match authorize backend.build c w r with
        | .error e => return .error e
        | .ok a =>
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
              | .ok _ => return issue q c w a trees mmr

end Zcash.Experimental.NU8.Acceptance
