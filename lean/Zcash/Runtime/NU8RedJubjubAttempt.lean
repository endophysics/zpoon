module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Experimental.NU8.Acceptance.RedJubjub.Validation
public import Zcash.Experimental.NU8.Acceptance.ReadyIO
public import Zcash.Runtime.NU8RedJubjubCollector
import all Zcash.Runtime.NU8RedJubjubCollector
public import Zcash.Experimental.NU8.Acceptance.RedJubjub.Source
public import Zcash.Experimental.NU8.Acceptance.RedJubjub.Meaning

public section
namespace Zcash.Runtime.NU8RedJubjub

open Lean Zcash.Experimental.NU8 Acceptance Zcash.Experimental.NU8.ShieldedState

/-- The production executor; the diagnostic exchange override is not part of
this interface. It is the checker passed to the live retained command. -/
def productionAttempt (p : NU8Acceptance.Providers) (session : Nat) (traces : IO.Ref (Array Json)) :
    Retained.Checker IO := NU8Acceptance.attempt p session traces id

structure Admitted (q : Scope) (out : Ready q) where
  backend : Backend IO
  observer : Observers
  candidate : Economics.Candidate
  work : Work
  answers : Answers
  reply : Header.Reply
  authorized : Authorized
  trees : TreesAt
  mmr : MMR
  execution : ObservedValidation backend q out candidate work answers reply authorized trees mmr
  hashes : backend.send = Digest.send Digest.sha
  shielded : CheckedAnswers observer work.plan answers

private theorem skipPure {x : α} {f : α → IO β} {s value t}
    (step : (pure x >>= f) s = .ok value t) : f x s = .ok value t := step

private theorem catch_success {v : IO (Except Failure (Ready q))} {s out t}
    (ok : (try v catch _ => pure (.error (.operational "native exchange"))) s = .ok (.ok out) t) :
    v s = .ok (.ok out) t := by
  change EST.tryCatch v (fun _ => EST.pure (.error (.operational "native exchange"))) s = _ at ok
  cases h : v s with
  | error e u => simp only [EST.tryCatch,h,EST.pure] at ok; cases ok
  | ok a u => simpa only [EST.tryCatch,h] using ok

private theorem admitted_result {p session log observe} {b : Backend IO} {q out s t}
    (hashes : b.send = Digest.send Digest.sha)
    (collects : b.collect = configuredCollect p session log observe)
    (ok : validateM b q s = .ok (.ok out) t) : Nonempty (Admitted q out) := by
  obtain ⟨c,w,r,reply,a,trees,mmr,ran⟩ := validateIO_steps ok
  obtain ⟨s,t,collection⟩ := ran.collected
  rw [collects] at collection
  exact ⟨⟨b,observe,c,w,r,reply,a,trees,mmr,ran,hashes,configured_answers collection⟩⟩

/-- Success at the configured production attempt implies local signature
coverage on the exact candidate, work, returned answers and resulting child
of the validation that was really entered. Both worker modes and the local
Action-tree wrapper discharge collection obligations, not provider axioms. -/
theorem attempt_checked {p session traces q out s t} (enabled : p.localRedJubjub = true)
    (returned : productionAttempt p session traces q s = .ok (.ok out) t) : Nonempty (Admitted q out) := by
  unfold productionAttempt NU8Acceptance.attempt at returned
  dsimp only at returned
  obtain ⟨job,_,_,go⟩ := returned_bind returned
  cases job with
  | error e => obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go; cases done
  | ok job =>
    obtain ⟨paired,_,_,go⟩ := returned_bind go
    cases paired with
    | error e => obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go; cases done
    | ok paired =>
      by_cases pairedOk : (job == paired) = true
      · simp only [pairedOk,↓reduceIte] at go
        obtain ⟨_,_,_,go⟩ := returned_bind go -- Sapling operations
        obtain ⟨_,_,_,go⟩ := returned_bind go -- Action operations
        obtain ⟨_,_,_,go⟩ := returned_bind go -- stage log
        obtain ⟨log,_,_,go⟩ := returned_bind go -- attempt log
        obtain ⟨saplingOps,_,_,go⟩ := returned_bind go -- Sapling signature operations
        obtain ⟨actionOps,_,_,go⟩ := returned_bind go -- Action signature operations
        let observe : Observers :=
          ⟨fun rows => unless rows.isEmpty do saplingOps.modify (· ++ rows.toArray.map render),
           if p.localSinsemilla || p.redpallas.isSome then some (fun rows =>
             unless rows.isEmpty do actionOps.modify (· ++ rows.toArray.map NU8RedPallas.render)) else none⟩
        simp only [enabled,↓reduceIte] at go
        obtain ⟨result,_,ran,rest⟩ := returned_bind go
        obtain ⟨_,_,_,rest⟩ := returned_bind rest
        obtain ⟨_,_,_,rest⟩ := returned_bind rest
        by_cases reportActions : (p.localSinsemilla || p.redpallas.isSome) = true <;>
          simp only [reportActions,↓reduceIte] at rest
        case' pos =>
          obtain ⟨_,_,_,rest⟩ := returned_bind rest
          obtain ⟨_,_,_,rest⟩ := returned_bind rest
        all_goals
          replace rest := skipPure rest
          obtain ⟨_,_,_,rest⟩ := returned_bind rest -- completed attempt fields
          obtain ⟨_,_,_,rest⟩ := returned_bind rest -- Sapling operations
          obtain ⟨_,_,_,rest⟩ := returned_bind rest -- Action operations
          obtain ⟨_,_,_,rest⟩ := returned_bind rest -- stage names
          cases result with
          | error f =>
            obtain ⟨⟨⟩,_,_,rest⟩ := returned_bind rest
            replace rest := skipPure rest
            obtain ⟨⟨⟩,_,_,rest⟩ := returned_bind rest
            cases rest
          | ok ready =>
            replace rest := skipPure rest
            obtain ⟨⟨⟩,_,_,rest⟩ := returned_bind rest
            cases rest
            cases action : p.localSinsemilla <;>
              simp only [action,Bool.false_eq_true,↓reduceIte,id_eq,ProtocolSinsemilla.withLocalTree] at ran
            all_goals
              refine admitted_result (p := p) (session := session) (log := log) (observe := observe)
                rfl ?_ (catch_success ran)
              unfold configuredCollect
              simp only [observe,action]
              cases p.workers <;> rfl
      · simp only [pairedOk] at go
        obtain ⟨⟨⟩,_,_,done⟩ := returned_bind go
        cases done

/-- Residual semantic assumptions for this particular observed execution.
In particular nothing assumes coverage, binding coordinates or validity of
any Sapling signature provided by the native actor. -/
structure Semantics (m : Acceptance.Meaning) (q : Scope) (out : Ready q) (a : Admitted q out) : Prop where
  sha : m.sha = Digest.sha
  header : ∀ owner, a.reply = Header.Reply.result owner true → m.equihash owner
  trees : Trees.construct m.pedersen m.sinsemilla a.work.effects.inputs = .ok a.trees
  residual : RedJubjub.Residual m a.backend.build a.work.plan a.answers

theorem Admitted.installed {m q out} (a : Admitted q out)
    (prior : Fidelity (RedJubjub.meaning m) q.before) (other : Semantics m q out a) :
    RedJubjub.Installed m q out.after := by
  have hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job a.backend.send) := by
    rw [other.sha,a.hashes]
    exact Digest.truth Digest.sha q.input.job
  have ran := a.execution.execution hashes (fun _ => other.trees)
  obtain ⟨obs,_,passed⟩ := a.shielded
  exact RedJubjub.install prior other.header other.residual (congrArg RedJubjub.Report.result passed) ran

end Zcash.Runtime.NU8RedJubjub
