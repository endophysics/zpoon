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
open Zcash.Transaction.V7.Shielded.Laws (bind_ok map_ok pure_ok)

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

def beginChecks (q : Scope) (c : Economics.Candidate) (reply : Header.Reply) : Except Failure Work := do
  let h ← Header.check q c.prepared.block reply
  let p ← effects q.before c.prepared
  let plan ← (MixedShielded.prepare c.prepared).mapError (.unsupported ∘ ("shielded schedule: " ++ ·))
  return ⟨h,p,plan⟩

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
  if Supported q then .ok () else .error (.unsupported "configured NU8 interval or retained context")

@[no_expose] def validate (sha : Sha256.Interpretation) (pedersen : Pedersen) (sinsemilla : Sinsemilla)
    (build : Authorization.PQ.Build) (q : Scope) (header : Header.Reply) (r : Answers) :
    Except Failure (Ready q) := do
  let _ ← admit q
  let c ← Economics.prepare sha q
  let w ← beginChecks q c header
  let a ← authorize build c w r
  let trees ← (Trees.construct pedersen sinsemilla w.effects.inputs).mapError treeFailure
  let mmr ← historyFor q c w trees
  issue q c w a trees mmr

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
  let .ok () := admit q | return .error (.unsupported "configured NU8 interval or retained context")
  match Economics.staged backend.send q with
  | .error e => return .error e
  | .ok c =>
    let reply ← backend.header (Header.request q c.prepared.block)
    match beginChecks q c reply with
    | .error e => return .error e
    | .ok w =>
      match ← backend.collect c w.plan with
      | .error e => return .error e
      | .ok r =>
        match authorize backend.build c w r with
        | .error e => return .error e
        | .ok a =>
          match ← Trees.run backend.sapling backend.action (saplingContext q backend.treeJob c)
              (actionContext q backend.treeJob c) w.effects.inputs with
          | .error e => return .error (constructionError e)
          | .ok trees =>
            match historyFor q c w trees with
            | .error e => return .error e
            | .ok mmr =>
              match comparison mmr (← backend.compare mmr) with
              | .error e => return .error e
              | .ok _ => return issue q c w a trees mmr

/-- Operational decomposition. The independent source relation does not use
this predicate as a substitute for any of the component rules. -/
structure Execution (sha : Sha256.Interpretation) (pedersen : Pedersen) (sinsemilla : Sinsemilla)
    (build : Authorization.PQ.Build) (q : Scope) (header : Header.Reply) (r : Answers)
    (out : Ready q) (c : Economics.Candidate) (w : Work) (a : Authorized) (trees : TreesAt) (mmr : MMR) : Prop where
  domain : Supported q
  prepared : Economics.PreparedFrom sha q c
  checked : beginChecks q c header = .ok w
  authorized : authorize build c w r = .ok a
  built : Trees.construct pedersen sinsemilla w.effects.inputs = .ok trees
  history : historyFor q c w trees = .ok mmr
  unchanged : q.before.sprout.valueBalance = a.ledger.balances.physical.sprout
  result : out.after = child q c.prepared.block w.header (assemble q.before.asState w.effects trees) a.ledger mmr
  charges : out.charges = a.resources.charges

private theorem issue_exact {q c w a trees mmr out} (ok : issue q c w a trees mmr = .ok out) :
    q.before.sprout.valueBalance = a.ledger.balances.physical.sprout ∧
    out.after = child q c.prepared.block w.header (assemble q.before.asState w.effects trees) a.ledger mmr ∧
    out.charges = a.resources.charges := by
  unfold issue at ok
  split at ok
  · cases ok; exact ⟨by assumption,rfl,rfl⟩
  · contradiction

private theorem admitted {q u} (ok : admit q = .ok u) : Supported q := by
  unfold admit at ok; split at ok <;> first | assumption | contradiction

theorem validate_steps {sha pedersen sinsemilla build q header r out}
    (ok : validate sha pedersen sinsemilla build q header r = .ok out) :
    ∃ c w a trees mmr, Execution sha pedersen sinsemilla build q header r out c w a trees mmr := by
  simp only [validate, bind_ok, map_ok] at ok
  obtain ⟨_,domain,c,prepared,w,checked,a,auth,trees,built,mmr,history,issued⟩ := ok
  obtain ⟨same,result,charges⟩ := issue_exact issued
  exact ⟨c,w,a,trees,mmr,admitted domain,Economics.prepare_sound prepared,checked,auth,built,
    history,same,result,charges⟩

theorem validateM_steps {sha pedersen sinsemilla q out} {b : Backend Id}
    (hashes : Block.Batch.ShaSuccess sha (Block.Staged.shaChannel q.input.job b.send))
    (sap : SaplingTreeStaged.Truthful pedersen b.sapling)
    (act : NoteTreeStaged.Truthful sinsemilla b.action)
    (ok : validateM b q = .ok out) :
    ∃ c, ∃ w : Work, ∃ a trees mmr r, b.collect c w.plan = Except.ok r ∧
      Execution sha pedersen sinsemilla b.build q (b.header (Header.request q c.prepared.block))
        r out c w a trees mmr := by
  simp only [validateM,bind,pure] at ok
  split at ok <;> try contradiction
  rename_i domain
  split at ok <;> try contradiction
  rename_i c prepared
  split at ok <;> try contradiction
  rename_i w checked
  split at ok <;> try contradiction
  rename_i r collected
  split at ok <;> try contradiction
  rename_i a auth
  split at ok <;> try contradiction
  rename_i trees built
  split at ok <;> try contradiction
  rename_i mmr history
  split at ok <;> try contradiction
  obtain ⟨same,result,charges⟩ := issue_exact ok
  exact ⟨c,w,a,trees,mmr,r,collected,admitted domain,Economics.staged_sound hashes prepared,
    checked,auth,Trees.run_agrees pedersen sinsemilla b.sapling b.action sap act _ _ _ _ built,
    history,same,result,charges⟩

end Zcash.Experimental.NU8.Acceptance
