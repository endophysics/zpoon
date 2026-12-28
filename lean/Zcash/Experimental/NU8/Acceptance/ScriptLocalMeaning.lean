module

public import Zcash.Experimental.NU8.Authorization.ScriptLocalLegacy
public import Zcash.Experimental.NU8.Acceptance.ScriptLocalOld
public import Zcash.Experimental.NU8.Acceptance.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.ScriptLocal

open Zcash.Experimental.NU8.Authorization
open Zcash.Experimental.NU8.Authorization.ScriptLocal
open Zcash.Pools.Transparent.Script hiding Mode

/-- The selected interpretation only changes the Script primitives. This
commutes with updates of disjoint components such as the tree channels,
shielded signatures, recovery and header work. The PQ/Bonsai SHA field is
also preserved, even though Script's own SHA opcodes may be local. -/
def meaning (mode : Mode) (m : Meaning) : Meaning :=
  {m with transparent := {m.transparent with script := mode.primitives m.transparent.script}}

@[simp] theorem meaning_idempotent (mode : Mode) (m : Meaning) :
    meaning mode (meaning mode m) = meaning mode m := by
  cases mode <;> cases m <;> rfl

/-- The runtime check only recomputes selected operations. VM replay and
format-specific signing replay still establish shape, provenance and order. -/
theorem event_meaning {mode : Mode} {other : VM.Primitives} {event : VM.Event}
    (guarded : Legacy.scriptEventCheck mode.profile event = true)
    (residual : mode.residual other event) : VM.Meaning (mode.primitives other) event := by
  cases event with
  | attempt => trivial
  | hash site a input output =>
    cases mode with
    | hashes => exact (Zcash.Validation.Historical.ScriptHashes.hash_event_meaning_iff _ _ _ _ _).mpr guarded
    | ecdsa => simpa [Mode.residual, Mode.primitives, VM.Meaning] using residual
    | combined => exact (Zcash.Validation.Historical.ScriptHashes.hash_event_meaning_iff _ _ _ _ _).mpr guarded
  | verify trial digest b =>
    cases mode with
    | hashes =>
      simpa [Mode.residual, Mode.primitives, VM.Meaning,
        Zcash.Validation.Historical.ScriptHashes.primitives_verify] using residual
    | ecdsa =>
      change (digest.size == 32 && b == Zcash.Validation.Historical.ScriptEcdsa.verify
        trial.candidate.key trial.der digest) = true at guarded
      exact eq_of_beq ((Bool.and_eq_true ..).mp guarded).2
    | combined =>
      change (digest.size == 32 && b == Zcash.Validation.Historical.ScriptEcdsa.verify
        trial.candidate.key trial.der digest) = true at guarded
      exact eq_of_beq ((Bool.and_eq_true ..).mp guarded).2

/-- No whole-script semantic premise. Only uncovered reached primitive
operations survive (none in the combined profile), across both formats. -/
structure ResidualScript (mode : Mode) (other : VM.Primitives)
    (v7 : List Legacy.Record) (old : List OldScript.Record) : Prop where
  legacy : ∀ r ∈ v7, ∀ e ∈ r.events, mode.residual other e
  historical : ∀ r ∈ old, ∀ e ∈ r.events, mode.residual other e

theorem ResidualScript.combined (other : VM.Primitives) (v7 : List Legacy.Record)
    (old : List OldScript.Record) : ResidualScript .combined other v7 old :=
  ⟨fun _ _ e _ => combined_residual other e, fun _ _ e _ => combined_residual other e⟩

theorem legacy_truth {mode : Mode} {other : VM.Primitives} {records : List Legacy.Record}
    (checked : Legacy.scriptCheck mode.profile records = true)
    (residual : ∀ r ∈ records, ∀ e ∈ r.events, mode.residual other e) :
    Legacy.Truthful (mode.primitives other) records := by
  simp only [Legacy.scriptCheck, Mode.enabled, Bool.not_true, Bool.false_or] at checked
  intro r hr e he
  exact event_meaning (List.all_eq_true.mp (List.all_eq_true.mp checked r hr) e he) (residual r hr e he)

/-- A forged result at an otherwise well-shaped V7 position cannot become
a Script rejection. The source consumer must first establish the real prefix. -/
theorem legacy_rejected {mode : Mode} {other : VM.Primitives} {p q t j i cause}
    (rejected : (Legacy.check p q t).2 = .error (.script j i cause))
    (checked : Legacy.scriptCheck mode.profile t.records = true)
    (residual : ∀ r ∈ t.records, ∀ e ∈ r.events, mode.residual other e) :
    ∃ out before failed remaining x row v roots s bundle input,
      (Authorization.submit p q).2 = .ok out ∧ t.scope = Legacy.binding p q ∧
      t.records = before ++ [failed] ∧
      Legacy.jobs out = before.map Legacy.Record.input ++ failed.input :: remaining ∧
      before.length = Legacy.offset out j + i ∧
      (∀ r ∈ before, Legacy.Execution r (.ok ()) ∧
        ∀ e ∈ r.events, VM.Meaning (mode.primitives other) e) ∧
      Authorization.Bound p q out j x row v roots s ∧ v.transparent = some bundle ∧
      bundle.body.effects.inputs[i]? = some input ∧
      V7Input (mode.primitives other) j i x row s v bundle input failed (.error cause) := by
  obtain ⟨out,before,failed,remaining,x,row,v,roots,s,bundle,input,submitted,scope,rows,jobs,
    pos,success,bound,present,hit,origin,execution⟩ := Legacy.rejected_input rejected
  have truth := legacy_truth checked residual
  refine ⟨out,before,failed,remaining,x,row,v,roots,s,bundle,input,submitted,scope,rows,jobs,
    pos,?_,bound,present,hit,origin,execution,truth failed (by simp [rows])⟩
  intro r hr
  exact ⟨success r hr, truth r (by simp [rows, hr])⟩

/-- The check covers the same two transcript lists supplied to the finisher. -/
theorem script_truth {mode : Mode} {other : VM.Primitives} {scripts : Policy.Answers} {old : OldScript.Transcript}
    (checked : Transparent.scriptCheck mode.profile scripts old = true)
    (residual : ResidualScript mode other scripts.legacy.records old.records) :
    Legacy.Truthful (mode.primitives other) scripts.legacy.records ∧
      OldScript.Truthful (mode.primitives other) old := by
  simp only [Transparent.scriptCheck, Mode.enabled, Bool.not_true, Bool.false_or] at checked
  obtain ⟨v7, older⟩ := (Bool.and_eq_true ..).mp checked
  refine ⟨legacy_truth v7 residual.legacy, ?_⟩
  intro r hr e he
  exact event_meaning (List.all_eq_true.mp (List.all_eq_true.mp older r hr) e he) (residual.historical r hr e he)

private theorem guard_old_failure {profile scripts old result j i cause}
    (failure : Transparent.guardResult profile scripts old result = .error (.consensusScript j i cause)) :
    result = .error (.consensusScript j i cause) ∧ Transparent.scriptCheck profile scripts old = true := by
  unfold Transparent.guardResult at failure
  split at failure
  · split at failure
    · cases failure
      exact ⟨rfl,by assumption⟩
    · cases failure
  · rename_i unmatched
    split at failure
    · cases failure
    · cases failure
      exact (unmatched j i cause rfl).elim
  · split at failure <;> cases failure

/-- A selected rejection requires the matching ordinary failure and a passing
primitive readback, not merely a job's returned negative result. -/
theorem old_guarded_failure {profile p build scripts old j i cause}
    (failure : Transparent.checkLocal profile p build scripts old = .error (.consensusScript j i cause)) :
    (Policy.finish p build scripts).isOk = true ∧
    OldScript.finish Zcash.Primitives.Blake2b256.Model.hash p old = .error (.script j i cause) ∧
    Transparent.scriptCheck profile scripts old = true := by
  obtain ⟨ordinary,checked⟩ := guard_old_failure failure
  cases policy : Policy.finish p build scripts with
  | error reason =>
    simp only [Transparent.check, policy, bind, Except.bind, Except.mapError] at ordinary
    have eq := Except.error.inj ordinary
    unfold Transparent.policyFailure at eq
    split at eq <;> cases eq
  | ok result =>
    cases history : OldScript.finish Zcash.Primitives.Blake2b256.Model.hash p old with
    | ok done =>
      cases done
      simp [Transparent.check, policy, history, bind, Except.bind, Except.mapError, pure, Except.pure] at ordinary
    | error reason =>
      simp only [Transparent.check, policy, history, bind, Except.bind, Except.mapError] at ordinary
      have eq := Except.error.inj ordinary
      cases reason <;> simp [Transparent.oldFailure] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      exact ⟨rfl,rfl,checked⟩

theorem old_rejected {mode : Mode} {other : VM.Primitives} {p scripts old j i cause jobs}
    (built : OldScript.plan p = .ok jobs)
    (rejected : OldScript.finish Zcash.Primitives.Blake2b256.Model.hash p old = .error (.script j i cause))
    (checked : Transparent.scriptCheck mode.profile scripts old = true)
    (residual : ResidualScript mode other scripts.legacy.records old.records) :
    ∃ priorJobs prior failed remaining last,
      old.scope = Legacy.binding p.flight.context.profile p.request ∧
      OldScript.RowsCoverage p.request.parameters.epoch p.proposal.rows jobs ∧
      jobs = priorJobs ++ failed :: remaining ∧ old.records = prior ++ [last] ∧
      OldScript.Covered Zcash.Primitives.Blake2b256.Model.hash (mode.primitives other) priorJobs prior ∧
      failed.occurrence = j ∧ failed.input = i ∧ OldInput (mode.primitives other) failed last (.error cause) :=
  old_failed_prefix (script_truth checked residual).2 built rejected

/-- These meanings have different owners. For example, the selected PQ build
still requires refinement, and accepting an actual header still requires a
header interpretation. Other local modules may supply these laws. -/
structure OtherEvidence (m : Meaning) (build : PQ.Build) (plan : MixedShielded.Plan) (r : Answers) : Prop where
  pq : ∀ row ∈ r.scripts.pq.records, ∀ call ∈ row.calls, Transparent.CallMeaning m.transparent build row call
  refinement : PQ.Refines m.transparent.pq build m.transparent.bonsai m.sha
  shielded : MixedShielded.NativeMeaning m.shielded.meaning (MixedShielded.jobs plan) r.shielded
  binding : MixedShielded.NativeFoldMeaning m.group (MixedShielded.jobs plan) r.shielded
  encoding : MixedShielded.NativeEncodingMeaning (MixedShielded.jobs plan) r.shielded
  recovery : Economics.truthful m.recovery r.recovery

structure ResidualEvidence (mode : Mode) (m : Meaning) (build : PQ.Build)
    (plan : MixedShielded.Plan) (r : Answers) : Prop where
  script : ResidualScript mode m.transparent.script r.scripts.legacy.records r.old.records
  other : OtherEvidence m build plan r

theorem OtherEvidence.combined {m build plan r} (h : OtherEvidence m build plan r) :
    ResidualEvidence .combined m build plan r := ⟨ResidualScript.combined .., h⟩

theorem ResidualEvidence.realize {mode m build plan r} (h : ResidualEvidence mode m build plan r)
    (checked : Transparent.scriptCheck mode.profile r.scripts r.old = true) :
    Evidence (meaning mode m) build plan r := by
  obtain ⟨v7, old⟩ := script_truth checked h.script
  exact ⟨⟨v7, old, h.other.pq, h.other.refinement⟩,
    h.other.shielded, h.other.binding, h.other.encoding, h.other.recovery⟩

structure ResidualFaithful (mode : Mode) (m : Meaning) (q : Scope) (b : Backend Id) : Prop where
  hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job b.send)
  header : ∀ request owner, b.header request = Header.Reply.result owner true → m.equihash owner
  observations : ∀ c plan r, b.collect c plan = .ok r →
    Transparent.scriptCheck mode.profile r.scripts r.old = true ∧ ResidualEvidence mode m b.build plan r
  sapling : Zcash.Validation.Historical.SaplingTreeStaged.Truthful m.pedersen b.sapling
  action : Zcash.Validation.Historical.NoteTreeStaged.Truthful m.sinsemilla b.action

theorem ResidualFaithful.realize {mode m q b} (h : ResidualFaithful mode m q b) :
    Faithful (meaning mode m) q b := by
  refine ⟨h.hashes,h.header,?_,h.sapling,h.action⟩
  intro c plan r ran
  obtain ⟨checked, residual⟩ := h.observations c plan r ran
  exact residual.realize checked

theorem validate_sound {mode m q header r build out}
    (prior : Fidelity (meaning mode m) q.before)
    (honest : ∀ owner, header = Header.Reply.result owner true → m.equihash owner)
    (checked : Transparent.scriptCheck mode.profile r.scripts r.old = true)
    (obs : ∀ c w, Economics.PreparedFrom m.sha q c → beginChecks q c header = .ok w →
      ResidualEvidence mode m build w.plan r)
    (ok : validate m.sha m.pedersen m.sinsemilla build q header r = .ok out) :
    Source (meaning mode m) q out.after :=
  Acceptance.validate_sound prior honest (fun c w prepared planned => (obs c w prepared planned).realize checked) ok

theorem validateM_sound {mode m q b out}
    (prior : Fidelity (meaning mode m) q.before) (honest : ResidualFaithful mode m q b)
    (ok : validateM b q = .ok out) : Source (meaning mode m) q out.after :=
  Acceptance.validateM_sound prior honest.realize ok

end Zcash.Experimental.NU8.Acceptance.ScriptLocal
