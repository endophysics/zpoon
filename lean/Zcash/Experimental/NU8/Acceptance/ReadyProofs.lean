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

theorem validateM_steps {sha pedersen sinsemilla q out} {b : Backend Id}
    (hashes : Block.Batch.ShaSuccess sha (Block.Staged.shaChannel q.input.job b.send))
    (sap : SaplingTreeStaged.Truthful pedersen b.sapling)
    (act : NoteTreeStaged.Truthful sinsemilla b.action)
    (ok : validateM b q = .ok out) :
    ∃ c, ∃ w : Work, ∃ a trees mmr r, b.collect c w.plan = Except.ok r ∧
      Execution sha pedersen sinsemilla b.build q (b.header (Header.request q c.prepared.block))
        r out c w a trees mmr := by
  simp only [validateM,bind,pure,Header.checkM_id] at ok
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
