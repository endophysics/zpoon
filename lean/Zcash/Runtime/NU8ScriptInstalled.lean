module

public import Zcash.Experimental.NU8.Acceptance.ScriptLocalSource
public import Zcash.Experimental.NU8.Acceptance.ConcreteSha
public import Zcash.Runtime.NU8ScriptAcceptanceIO
import all Zcash.Runtime.NU8ScriptAcceptanceIO

public section

namespace Zcash.Runtime.NU8ScriptInstalled

open Zcash.Experimental.NU8 Acceptance ShieldedState
open Zcash.Experimental.NU8.Acceptance.ScriptLocal
open Zcash.Experimental.NU8.Authorization.ScriptLocal

/-- The selected production wrappers only. A host-supplied arbitrary backend
transformer could replace the collector and has no such theorem. -/
abbrev Production := NU8ScriptAcceptanceIO.ProductionObserver

/-- All indices are recovered from actual successful validation. The guard
reads the same answers as the authorization pipeline, not a supplied replay. -/
structure Checked (mode : Mode) (p : NU8Acceptance.Providers) (q : Scope) (out : Ready q) where
  backend : Backend IO
  candidate : Economics.Candidate
  work : Work
  answers : Answers
  reply : Header.Reply
  auth : Authorized
  trees : TreesAt
  mmr : MMR
  execution : ObservedValidation backend q out candidate work answers reply auth trees mmr
  build : backend.build = p.scripts.pq.identity
  hashes : backend.send = Digest.send Digest.sha
  guarded : Transparent.scriptCheck mode.profile answers.scripts answers.old = true

theorem attempt_checked {mode p session traces q out} (production : Production p)
    (profile : p.scripts.legacy.script = mode.profile)
    (ran : Returned (NU8RedJubjub.productionAttempt p session traces q) (.ok out)) :
    Nonempty (Checked mode p q out) := by
  obtain ⟨_,_,executed⟩ := ran
  obtain ⟨b,c,w,r,reply,a,trees,mmr,observed,build,hashes,guarded⟩ :=
    NU8ScriptAcceptanceIO.attempt_checked production executed
  exact ⟨⟨b,c,w,r,reply,a,trees,mmr,observed,build,hashes,profile ▸ guarded⟩⟩

/-- Other selected local families can discharge these laws. They concern the
same returned header, paths, build, and results, not a replacement backend.
Tree availability and represented-parent fidelity are not supplied by Script. -/
structure OtherLaws (m : Meaning) {mode p q out} (h : Checked mode p q out) : Prop where
  sha : m.sha = Zcash.Primitives.Sha256.Model.hash
  header : ∀ owner, h.reply = .result owner true → m.equihash owner
  trees : Returned (Trees.run h.backend.sapling h.backend.action (saplingContext q h.backend.treeJob h.candidate)
    (actionContext q h.backend.treeJob h.candidate) h.work.effects.inputs) (.ok h.trees) →
      Trees.construct m.pedersen m.sinsemilla h.work.effects.inputs = .ok h.trees
  observations : OtherEvidence m p.scripts.pq.identity h.work.plan h.answers

/-- No hypothesis about owned Script responses or VM success. The checked
collector and original finisher establish those aspects of the installed
child. An individual partial profile still needs its other primitive owner. -/
theorem Checked.installed {mode m p q out} (h : Checked mode p q out)
    (prior : Fidelity (meaning mode m) q.before) (other : OtherLaws m h)
    (script : ResidualScript mode m.transparent.script h.answers.scripts.legacy.records h.answers.old.records) :
    Transition (meaning mode m) q out.after p.scripts.pq.identity
      h.candidate h.work h.answers h.auth h.trees h.mmr := by
  have hashes : Block.Batch.ShaSuccess (meaning mode m).sha
      (Block.Staged.shaChannel q.input.job h.backend.send) := by
    change Block.Batch.ShaSuccess m.sha _
    rw [other.sha,h.hashes]
    exact Digest.concrete_truth q.input.job
  have execution := h.execution.execution (pedersen := m.pedersen) (sinsemilla := m.sinsemilla) hashes other.trees
  have residual : ResidualEvidence mode m h.backend.build h.work.plan h.answers :=
    ⟨script, h.build.symm ▸ other.observations⟩
  rw [← h.build]
  exact execution.sound prior other.header (residual.realize h.guarded)

theorem Checked.installed_combined {m p q out} (h : Checked .combined p q out)
    (prior : Fidelity (meaning .combined m) q.before) (other : OtherLaws m h) :
    Transition (meaning .combined m) q out.after p.scripts.pq.identity
      h.candidate h.work h.answers h.auth h.trees h.mmr :=
  h.installed prior other (ResidualScript.combined ..)

/-- Accepted source with its entering IO observation still available to the
caller. Use `v7_input` or `old_input` on the very returned transition. -/
theorem attempt_installed_combined {m p session traces q out} (production : Production p)
    (profile : p.scripts.legacy.script = Mode.combined.profile)
    (ran : Returned (NU8RedJubjub.productionAttempt p session traces q) (.ok out))
    (prior : Fidelity (meaning .combined m) q.before)
    (other : ∀ a : Checked .combined p q out, OtherLaws m a) :
    ∃ a : Checked .combined p q out, Transition (meaning .combined m) q out.after p.scripts.pq.identity
      a.candidate a.work a.answers a.auth a.trees a.mmr := by
  obtain ⟨h⟩ := attempt_checked production profile ran
  exact ⟨h,h.installed_combined prior (other h)⟩

end Zcash.Runtime.NU8ScriptInstalled
