module
import all Zcash.Experimental.NU8.Acceptance.Ready

public import Zcash.Experimental.NU8.Acceptance.Source
public import Zcash.Primitives.Sha256.Batch.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.Digest
open Zcash.Primitives

theorem truth (sha : Sha256.Interpretation) (job : Nat) :
    Block.Batch.ShaSuccess sha (Block.Staged.shaChannel job (send sha)) := by
  intro requests digests checked
  by_cases allowed : requests.all (·.job == job)
  · have eq := Sha256.Batch.check_truthful (Sha256.Batch.ideal_truthful sha requests)
    simp only [Block.Staged.shaChannel, allowed, ↓reduceIte, send] at checked
    rw [eq] at checked
    exact Except.ok.inj checked.symm
  · simp only [Block.Staged.shaChannel, allowed, Bool.false_eq_true, ↓reduceIte] at checked
    cases requests with
    | nil => simp at allowed
    | cons request requests => simp [Sha256.Batch.check, Sha256.Batch.checkLoop] at checked

end Zcash.Experimental.NU8.Acceptance.Digest

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Primitives Zcash.Experimental.NU8.ShieldedState
open Zcash.Validation.Historical
open Zcash.Pools.Sapling.NoteTree (Pedersen)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open Zcash.Transaction.V7.Shielded.Laws (bind_ok map_ok pure_ok)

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

private theorem issue_exact {q c w a trees mmr out assurance}
    (ok : issue q c w a trees mmr assurance = .ok out) :
    q.before.sprout.valueBalance = a.ledger.balances.physical.sprout ∧
    out.after = child q c.prepared.block w.header (assemble q.before.asState w.effects trees) a.ledger mmr ∧
    out.charges = a.resources.charges := by
  unfold issue at ok
  split at ok
  · cases ok; exact ⟨by assumption,rfl,rfl⟩
  · contradiction

private theorem issue_skippedOutputs {q c w a trees mmr out assurance}
    (ok : issue q c w a trees mmr assurance = .ok out) :
    out.skippedOutputs = Monetary.skippedOutputValue c.prepared.proposal.rows := by
  unfold issue at ok
  split at ok
  · cases ok; rfl
  · contradiction

private theorem issue_assurance {q c w a trees mmr out assurance}
    (ok : issue q c w a trees mmr assurance = .ok out) : out.assurance = assurance := by
  unfold issue at ok
  split at ok
  · cases ok; rfl
  · contradiction

private theorem issue_local {q c w a trees mmr out assurance}
    (ok : issue q c w a trees mmr assurance = .ok out) : out.localSapling = a.localSapling := by
  unfold issue at ok
  split at ok
  · cases ok; rfl
  · contradiction

private theorem issue_localActions {q c w a trees mmr out assurance}
    (ok : issue q c w a trees mmr assurance = .ok out) : out.localActions = a.localActions := by
  unfold issue at ok
  split at ok
  · cases ok; rfl
  · contradiction

theorem authorize_actions {build c w r a} (ok : authorize build c w r = .ok a) :
    a.localActions = r.shielded.filterMap MixedShielded.Evidence.action? := by
  simp only [authorize,authorizeWith,bind_ok,map_ok,pure_ok] at ok
  obtain ⟨_,_,⟨⟩,_,_,_,rfl⟩ := ok
  rfl

theorem authorizeBatch_actions {build p r a} (ok : authorizeBatch build p r = .ok a) :
    a.localActions = r.shielded.filterMap Batch.Reply.action? := by
  simp only [authorizeBatch,authorizeWith,bind_ok,map_ok,pure_ok] at ok
  obtain ⟨_,_,⟨⟩,_,_,_,rfl⟩ := ok
  rfl

private theorem admitted {q u} (ok : admit q = .ok u) : Supported q := by
  unfold admit at ok; split at ok <;> first | assumption | contradiction

theorem validateGuarded_steps {gate sha pedersen sinsemilla build q header r out}
    (ok : validateGuarded gate sha pedersen sinsemilla build q header r = .ok out) :
    ∃ c w a trees mmr, gate w.plan = .ok () ∧
      Execution sha pedersen sinsemilla build q header r out c w a trees mmr := by
  simp only [validateGuarded, bind_ok, map_ok] at ok
  obtain ⟨_,domain,c,prepared,w,checked,⟨⟩,passed,a,auth,trees,built,mmr,history,issued⟩ := ok
  obtain ⟨same,result,charges⟩ := issue_exact issued
  exact ⟨c,w,a,trees,mmr,passed,admitted domain,Economics.prepare_sound prepared,checked,auth,built,
    history,same,result,charges⟩

theorem validate_steps {sha pedersen sinsemilla build q header r out}
    (ok : validate sha pedersen sinsemilla build q header r = .ok out) :
    ∃ c w a trees mmr, Execution sha pedersen sinsemilla build q header r out c w a trees mmr := by
  obtain ⟨c,w,a,trees,mmr,_,ran⟩ := validateGuarded_steps (gate := fun _ => .ok ()) ok
  exact ⟨c,w,a,trees,mmr,ran⟩

private theorem validateWithM_steps {sha pedersen sinsemilla q out} {b : Backend Id}
    {check : (c : Economics.Candidate) → Work → Except Failure (Authorized × Assurance)}
    (hashes : Block.Batch.ShaSuccess sha (Block.Staged.shaChannel q.input.job b.send))
    (sap : SaplingTreeStaged.Truthful pedersen b.sapling)
    (act : NoteTreeStaged.Truthful sinsemilla b.action)
    (ok : validateWithM b q check = .ok out) :
    ∃ c w a trees mmr, Supported q ∧ Economics.PreparedFrom sha q c ∧
      beginChecks q c (b.header (Header.request q c.prepared.block)) = .ok w ∧
      check c w = .ok (a,out.assurance) ∧
      Trees.construct pedersen sinsemilla w.effects.inputs = .ok trees ∧
      historyFor q c w trees = .ok mmr ∧
      q.before.sprout.valueBalance = a.ledger.balances.physical.sprout ∧
      out.after = child q c.prepared.block w.header (assemble q.before.asState w.effects trees) a.ledger mmr ∧
      out.charges = a.resources.charges := by
  simp only [validateWithM,bind,pure,Header.checkM_id] at ok
  split at ok <;> try contradiction
  rename_i domain
  split at ok <;> try contradiction
  rename_i c prepared
  split at ok <;> try contradiction
  rename_i w checked
  split at ok <;> try contradiction
  rename_i a assurance auth
  split at ok <;> try contradiction
  rename_i trees built
  split at ok <;> try contradiction
  rename_i mmr history
  split at ok <;> try contradiction
  obtain ⟨same,result,charges⟩ := issue_exact ok
  exact ⟨c,w,a,trees,mmr,admitted domain,Economics.staged_sound hashes prepared,checked,
    by rw [issue_assurance ok]; exact auth,
    Trees.run_agrees pedersen sinsemilla b.sapling b.action sap act _ _ _ _ built,
    history,same,result,charges⟩

private theorem mapped_ok {x : Except α β} {f : β → γ} {y : γ} (ok : x.map f = .ok y) :
    ∃ a, x = .ok a ∧ f a = y := by
  cases x with
  | error e => cases ok
  | ok a => exact ⟨a,rfl,Except.ok.inj ok⟩

theorem validateM_steps {sha pedersen sinsemilla q out} {b : Backend Id}
    (hashes : Block.Batch.ShaSuccess sha (Block.Staged.shaChannel q.input.job b.send))
    (sap : SaplingTreeStaged.Truthful pedersen b.sapling)
    (act : NoteTreeStaged.Truthful sinsemilla b.action)
    (ok : validateM b q = .ok out) :
    ∃ c, ∃ w : Work, ∃ a trees mmr r, b.collect c w.plan = Except.ok r ∧
      Execution sha pedersen sinsemilla b.build q (b.header (Header.request q c.prepared.block))
        r out c w a trees mmr := by
  obtain ⟨c,w,a,trees,mmr,domain,prepared,checked,auth,built,history,same,result,charges⟩ :=
    validateWithM_steps (check := readOrdinary b) hashes sap act ok
  cases collected : b.collect c w.plan with
  | error e => simp [readOrdinary, bind, pure, collected] at auth
  | ok r =>
    simp only [readOrdinary,bind,pure,collected] at auth
    obtain ⟨actual, authorized, eq⟩ := mapped_ok auth
    have sameAuth : actual = a := congrArg Prod.fst eq
    exact ⟨c,w,a,trees,mmr,r,collected,domain,prepared,checked,
      by rw [← sameAuth]; exact authorized,built,history,same,result,charges⟩

theorem validateBatchM_steps {sha pedersen sinsemilla q out} {b : BatchBackend Id}
    (hashes : Block.Batch.ShaSuccess sha (Block.Staged.shaChannel q.input.job b.ordinary.send))
    (sap : SaplingTreeStaged.Truthful pedersen b.ordinary.sapling)
    (act : NoteTreeStaged.Truthful sinsemilla b.ordinary.action)
    (ok : validateBatchM b q = .ok out) :
    ∃ c w a trees mmr, let p := Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan
      ∃ (r : Batch.Answers p), Supported q ∧ Economics.PreparedFrom sha q c ∧
      beginChecks q c (b.ordinary.header (Header.request q c.prepared.block)) = .ok w ∧
      b.collect p = .ok r ∧ authorizeBatch b.ordinary.build p r = .ok a ∧
      Trees.construct pedersen sinsemilla w.effects.inputs = .ok trees ∧
      historyFor q c w trees = .ok mmr ∧
      q.before.sprout.valueBalance = a.ledger.balances.physical.sprout ∧
      out.after = child q c.prepared.block w.header (assemble q.before.asState w.effects trees) a.ledger mmr ∧
      out.charges = a.resources.charges ∧ out.assurance = ⟨r.entries,r.audited,r.entries_positive⟩ := by
  obtain ⟨c,w,a,trees,mmr,domain,prepared,checked,auth,built,history,same,result,charges⟩ :=
    validateWithM_steps (check := readBatch b) hashes sap act ok
  let p := Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan
  cases collected : b.collect p with
  | error e =>
    have call : b.collect (Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan) = .error e := collected
    simp [readBatch,bind,pure,call] at auth
  | ok r =>
    have call : b.collect (Parallel.Plan.ofPrepared b.session b.realization b.limits c w.plan) = .ok r := collected
    simp only [readBatch,bind,pure,call] at auth
    obtain ⟨actual, authorized, eq⟩ := mapped_ok auth
    have sameAuth : actual = a := congrArg Prod.fst eq
    exact ⟨c,w,a,trees,mmr,r,domain,prepared,checked,collected,
      by rw [← sameAuth]; exact authorized,built,history,same,result,charges,(congrArg Prod.snd eq).symm⟩

private theorem issue_state {q c w a trees mmr} (first second : Assurance) :
    (issue q c w a trees mmr first).map Ready.after = (issue q c w a trees mmr second).map Ready.after := by
  unfold issue
  split <;> rfl

/-- All gates except authorization collection are identical. Equal completed
authorization decisions produce the same state verdict, not the same audit
or conditional journal. -/
private theorem validateM_authorization_agrees (b : BatchBackend Id) (q : Scope)
    (agrees : ∀ c w, Economics.staged b.ordinary.send q = .ok c →
      beginWithHeader q c (Header.checkM b.ordinary.header q c.prepared.block) = .ok w →
      (readBatch b c w).map Prod.fst = (readOrdinary b.ordinary c w).map Prod.fst) :
    (validateBatchM b q).map Ready.after = (validateM b.ordinary q).map Ready.after := by
  simp only [validateBatchM,validateM,validateWithM,bind,pure]
  cases domain : admit q with
  | error => rfl
  | ok admitted =>
    cases admitted
    cases prep : Economics.staged b.ordinary.send q with
    | error => rfl
    | ok c =>
      cases planned : beginWithHeader q c (Header.checkM b.ordinary.header q c.prepared.block) with
      | error => simp [planned]
      | ok w =>
        simp only [planned]
        have same := agrees c w prep planned
        cases first : readBatch b c w with
        | error f =>
          cases second : readOrdinary b.ordinary c w <;> simp_all [Except.map]
        | ok left =>
          cases second : readOrdinary b.ordinary c w with
          | error => simp_all [Except.map]
          | ok right =>
            obtain ⟨a, cert⟩ := left
            obtain ⟨other, journal⟩ := right
            simp only [first,second,Except.map,Except.ok.injEq] at same
            subst other
            simp only
            split <;> try rfl
            split <;> try rfl
            split <;> try rfl
            exact issue_state cert journal

end Zcash.Experimental.NU8.Acceptance
