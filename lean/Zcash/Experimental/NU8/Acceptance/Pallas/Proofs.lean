module

public import Zcash.Experimental.NU8.Authorization.Shielded.Pallas.Plan
public import Zcash.Experimental.NU8.Acceptance.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.Pallas

open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical

/-- The selected Pallas realization replaces only the Action group; the
statement of every native proof, signature, tree and recovery call is unchanged. -/
def meaning (r : Zcash.Validation.Historical.Pallas.Realization) (m : Meaning) : Meaning := {m with group := r.group}

/-- The provider sees the original resolved plan. No local key or row is
substituted into a received receipt: the compared native calls must match
completely. A contradiction is a provider failure, not a consensus verdict. -/
def collect [Monad n] (r : Zcash.Validation.Historical.Pallas.Realization)
    (native : Economics.Candidate → MixedShielded.Plan → n (Except Failure Answers))
    (c : Economics.Candidate) (plan : MixedShielded.Plan) : n (Except Failure Answers) := do
  match prepare r plan with
  | .error e => return .error e
  | .ok localPlan =>
    match ← native c plan with
    | .error e => return .error e
    | .ok answer =>
      if localPlan.check answer.shielded then return .ok answer
      else return .error (.provider "shielded concrete correspondence")

/-- Reuse the production authorization and publication barrier. In particular
`authorize` still checks the native verdicts and the full mixed inventory. -/
def backend [Monad n] (r : Zcash.Validation.Historical.Pallas.Realization) (native : Backend n) : Backend n :=
  { native with collect := collect r native.collect }

/-- A scoped shielded finisher for readers which already have the actual
resolved plan and associated native replies. It issues no publication ticket. -/
def finish {r : Zcash.Validation.Historical.Pallas.Realization} (plan : MixedShielded.Plan)
    (localPlan : PreparedJobs r (MixedShielded.jobs plan)) (es : List MixedShielded.Evidence) :
    Except Failure Unit :=
  if localPlan.check es then (MixedShielded.finish plan es).mapError mixedError
  else .error (.provider "shielded concrete correspondence")

private theorem checked_of_finish {r plan} {localPlan : PreparedJobs r (MixedShielded.jobs plan)}
    {es} (ok : finish plan localPlan es = .ok ()) :
    localPlan.check es = true ∧ MixedShielded.finish plan es = .ok () := by
  unfold finish at ok
  split at ok
  · rename_i check
    cases h : MixedShielded.finish plan es with
    | error err => simp [h, Except.mapError] at ok
    | ok result => cases result; exact ⟨check, rfl⟩
  · contradiction

/-- The receipt at the actual job index has the local key fold. No point,
key, ephemeral, or group correspondence is assumed of the provider. -/
theorem bindingFold_at {r plan} {localPlan : PreparedJobs r (MixedShielded.jobs plan)} {es}
    (ok : finish plan localPlan es = .ok ()) {i : Nat} {j : MixedShielded.Job} {e : MixedShielded.Evidence}
    (jobAt : (MixedShielded.jobs plan)[i]? = some j) (replyAt : es[i]? = some e) :
    j.BindingFold r.group e :=
  localPlan.foldMeaning (checked_of_finish ok).1 i j e jobAt replyAt

/-- The same original schedule and native call meanings are used on success,
including the unchanged V7 per-site messages and historical common digests. -/
theorem finish_verified {r plan} {localPlan : PreparedJobs r (MixedShielded.jobs plan)} {es}
    {primitives : MixedShielded.Primitives}
    (ok : finish plan localPlan es = .ok ())
    (native : MixedShielded.NativeMeaning primitives.meaning (MixedShielded.jobs plan) es) :
    MixedShielded.Verified primitives.meaning (MixedShielded.jobs plan) es ∧
      MixedShielded.NativeFoldMeaning r.group (MixedShielded.jobs plan) es ∧
      MixedShielded.NativeEncodingMeaning (MixedShielded.jobs plan) es := by
  obtain ⟨checked, original⟩ := checked_of_finish ok
  exact ⟨MixedShielded.finish_primitives original native, localPlan.foldMeaning checked,
    localPlan.encodingMeaning checked⟩

/-- The narrowed provider meaning retains every unrelated primitive premise.
Action encoding and folding are derived from the local preflight instead. -/
structure ProviderEvidence (m : Meaning) (build : Authorization.PQ.Build)
    (plan : MixedShielded.Plan) (a : Answers) : Prop where
  transparent : Transparent.Truthful m.transparent build a.scripts a.old
  shielded : MixedShielded.NativeMeaning m.shielded.meaning (MixedShielded.jobs plan) a.shielded
  recovery : Economics.truthful m.recovery a.recovery

theorem ProviderEvidence.checked {r : Zcash.Validation.Historical.Pallas.Realization} {m build plan a}
    (obs : ProviderEvidence m build plan a) {p : PreparedJobs r (MixedShielded.jobs plan)}
    (check : p.check a.shielded = true) : Evidence (meaning r m) build plan a :=
  ⟨obs.transparent, obs.shielded, p.foldMeaning check, p.encodingMeaning check, obs.recovery⟩

theorem coverage_of_checked {r : Zcash.Validation.Historical.Pallas.Realization} {m q p plan build a}
    {localPlan : PreparedJobs r (MixedShielded.jobs plan)}
    (ready : Policy.PreparedFrom m.sha q p) (schedule : MixedShielded.prepare p = .ok plan)
    (obs : ProviderEvidence m build plan a) (ok : finish plan localPlan a.shielded = .ok ()) :
    Coverage (meaning r m) p plan a.shielded := by
  obtain ⟨checked, original⟩ := checked_of_finish ok
  exact Acceptance.coverage_of_checked ready schedule (obs.checked checked) original

private theorem collect_ok {r : Zcash.Validation.Historical.Pallas.Realization}
    {native : Economics.Candidate → MixedShielded.Plan → Id (Except Failure Answers)}
    {c plan answer} (ok : collect r native c plan = .ok answer) :
    native c plan = .ok answer ∧
      ∃ localPlan : PreparedJobs r (MixedShielded.jobs plan), localPlan.check answer.shielded = true := by
  cases h : prepare r plan with
  | error e => simp [collect, h, pure] at ok
  | ok p =>
    cases hn : native c plan with
    | error e => simp [collect, h, hn, bind, pure] at ok
    | ok a =>
      by_cases check : p.check a.shielded = true
      · simp [collect, h, hn, check, bind, pure] at ok
        have same : a = answer := Except.ok.inj ok
        subst a
        exact ⟨rfl, p, check⟩
      · simp [collect, h, hn, check, bind, pure] at ok

/-- Source interpretation of the installed child, with the original
publication checks and no native Action key-fold or ephemeral premise. -/
theorem validate_sound {r : Zcash.Validation.Historical.Pallas.Realization} {m : Meaning} {q : Scope}
    {native : Backend Id} {out} (prior : Fidelity (meaning r m) q.before)
    (hashes : Block.Batch.ShaSuccess m.sha (Block.Staged.shaChannel q.input.job native.send))
    (header : ∀ request owner, native.header request = Header.Reply.result owner true → m.equihash owner)
    (obs : ∀ c plan a, native.collect c plan = .ok a → ProviderEvidence m native.build plan a)
    (sapling : SaplingTreeStaged.Truthful m.pedersen native.sapling)
    (action : NoteTreeStaged.Truthful m.sinsemilla native.action)
    (ok : validateM (backend r native) q = .ok out) : Source (meaning r m) q out.after := by
  apply validateM_sound prior _ ok
  refine ⟨hashes, header, ?_, sapling, action⟩
  intro c plan a ran
  obtain ⟨original, localPlan, checked⟩ := collect_ok ran
  exact (obs c plan a original).checked checked

end Zcash.Experimental.NU8.Acceptance.Pallas
