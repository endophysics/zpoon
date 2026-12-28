module

public import Zcash.Experimental.NU8.Acceptance.ScriptLocalSource
public import Zcash.Experimental.NU8.Acceptance.ConcreteSha
public import Zcash.Runtime.NU8ScriptAcceptanceIO
import all Init.System.IO
import all Init.System.ST

public section

namespace Zcash.Runtime.NU8ScriptInstalled

open Zcash.Experimental.NU8 Acceptance ShieldedState
open Zcash.Experimental.NU8.Acceptance.ScriptLocal
open Zcash.Experimental.NU8.Authorization.ScriptLocal

/-- The selected production wrappers only. A host-supplied arbitrary backend
transformer could replace the collector and has no such theorem. -/
abbrev Production := NU8ScriptAcceptanceIO.ProductionObserver

/-- A witness to the particular successful attempt, including the world
transition, trace reference and configured collector. The guard reads the
same answers as the authorization pipeline, not a supplied replay. -/
structure Checked (mode : Mode) (p : NU8Acceptance.Providers) (session : Nat)
    (traces : IO.Ref (Array Lean.Json)) (q : Scope) (out : Ready q)
    extends NU8ScriptAcceptanceIO.Checked p session q out where private mk ::
  start : ST.Internal.Void IO.RealWorld
  stop : ST.Internal.Void IO.RealWorld
  returned : NU8RedJubjub.productionAttempt p session traces q start = .ok (.ok out) stop
  profile : p.scripts.legacy.script = mode.profile

theorem Checked.guarded {mode p session traces q out} (h : Checked mode p session traces q out) :
    Transparent.scriptCheck mode.profile h.answers.scripts h.answers.old = true :=
  h.profile ▸ h.scriptChecked

theorem Checked.collector_returned {mode p session traces q out} (h : Checked mode p session traces q out) :
    Returned (h.collector.run p session h.candidate h.work.plan) (.ok h.answers) :=
  h.toChecked.collector_returned

private theorem attempt_checked_at {mode p session traces q out s t} (production : Production p)
    (profile : p.scripts.legacy.script = mode.profile)
    (ran : NU8RedJubjub.productionAttempt p session traces q s = .ok (.ok out) t) :
    ∃ h : Checked mode p session traces q out, h.start = s ∧ h.stop = t := by
  obtain ⟨observation⟩ := NU8ScriptAcceptanceIO.attempt_checked production ran
  exact ⟨⟨observation,s,t,ran,profile⟩,rfl,rfl⟩

theorem attempt_checked {mode p session traces q out} (production : Production p)
    (profile : p.scripts.legacy.script = mode.profile)
    (ran : Returned (NU8RedJubjub.productionAttempt p session traces q) (.ok out)) :
    Nonempty (Checked mode p session traces q out) := by
  obtain ⟨_,_,executed⟩ := ran
  obtain ⟨h,_,_⟩ := attempt_checked_at production profile executed
  exact ⟨h⟩

/-- Name the observation for a given run so that residual laws can refer to
it directly, without quantifying over successes that share its `Ready`. -/
noncomputable def returnedChecked {mode p session traces q out s t} (production : Production p)
    (profile : p.scripts.legacy.script = mode.profile)
    (ran : NU8RedJubjub.productionAttempt p session traces q s = .ok (.ok out) t) :
    Checked mode p session traces q out :=
  (attempt_checked_at production profile ran).choose

theorem returnedChecked_worlds {mode : Mode} {p session traces q out s t} (production : Production p)
    (profile : p.scripts.legacy.script = mode.profile)
    (ran : NU8RedJubjub.productionAttempt p session traces q s = .ok (.ok out) t) :
    (returnedChecked production profile ran).start = s ∧ (returnedChecked production profile ran).stop = t :=
  (attempt_checked_at production profile ran).choose_spec

/-- Other selected local families can discharge these laws. They concern the
same returned header, paths, build, and results, not a replacement backend.
Tree availability and represented-parent fidelity are not supplied by Script. -/
structure OtherLaws (m : Meaning) {mode p session traces q out} (h : Checked mode p session traces q out) : Prop where
  sha : m.sha = Zcash.Primitives.Sha256.Model.hash
  header : ∀ owner, h.reply = .result owner true → m.equihash owner
  trees : Returned (Trees.run h.backend.sapling h.backend.action (saplingContext q h.backend.treeJob h.candidate)
    (actionContext q h.backend.treeJob h.candidate) h.work.effects.inputs) (.ok h.trees) →
      Trees.construct m.pedersen m.sinsemilla h.work.effects.inputs = .ok h.trees
  observations : OtherEvidence m p.scripts.pq.identity h.work.plan h.answers

/-- No hypothesis about owned Script responses or VM success. The checked
collector and original finisher establish those aspects of the installed
child. An individual partial profile still needs its other primitive owner. -/
theorem Checked.installed {mode m p session traces q out} (h : Checked mode p session traces q out)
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

theorem Checked.installed_combined {m p session traces q out} (h : Checked .combined p session traces q out)
    (prior : Fidelity (meaning .combined m) q.before) (other : OtherLaws m h) :
    Transition (meaning .combined m) q out.after p.scripts.pq.identity
      h.candidate h.work h.answers h.auth h.trees h.mmr :=
  h.installed prior other (ResidualScript.combined ..)

/-- Accepted source with its entering IO observation still available to the
caller. Use `v7_input` or `old_input` on the very returned transition. -/
theorem attempt_installed_combined {m p session traces q out s t} (production : Production p)
    (profile : p.scripts.legacy.script = Mode.combined.profile)
    (ran : NU8RedJubjub.productionAttempt p session traces q s = .ok (.ok out) t)
    (prior : Fidelity (meaning .combined m) q.before)
    (other : OtherLaws m (returnedChecked production profile ran)) :
    let a := returnedChecked production profile ran
    Transition (meaning .combined m) q out.after p.scripts.pq.identity
      a.candidate a.work a.answers a.auth a.trees a.mmr :=
  (returnedChecked production profile ran).installed_combined prior other

end Zcash.Runtime.NU8ScriptInstalled
