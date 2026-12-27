module

public import Zcash.Chain.Historical.RecoveryKeys
public import Zcash.Chain.Historical.BranchSourceProofs
import all Zcash.Chain.Historical.BranchExec
import all Zcash.Validation.Historical.MixedBlockValidationExec

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical

/-- The selected recovery decision is a postflight on the ordinary checker's
actual successful result. Neither its preparation nor its receipt vector is
reconstructed from the candidate. An ordinary refusal stays a refusal; this
adapter models the publication veto, not runtime diagnostics on failed prefixes. -/
def guardRecoveryKeys [Monad m] (check : Checker m) : Checker m := fun c x => do
  match ← check c x with
  | .error e => return .error e
  | .ok ok =>
    match RecoveryKeys.check ok.result.checked.scope ok.result.receipts with
    | .error e => return .error (.finish e)
    | .ok () => return .ok ok

/-- Check the prepared recovery claims before ordinary completion can mask
a provider contradiction. Preparation failures retain their original meaning. -/
@[no_expose]
def validateRecoveryWith (p : Interpreters) (profile : RecoveryKeys.Profile) : Checker Id := fun c x =>
  let input := x.source
  match MixedBlockValidation.prepare p.sha p.blake c.active.state ⟨input.raw, 0, input.raw.size⟩ input.receivedAt with
  | .error e => .error (.prepare e)
  | .ok scope => match RecoveryKeys.finish p.blake p.sinsemilla p.pedersen scope x.receipts profile with
    | .error e => .error (.finish e)
    | .ok result => .ok (Checked.mk result)

/-- Check the authorized receipts, not the unaugmented candidate receipts.
The inspector sees the selected finisher's verdict, including local refusals. -/
@[no_expose]
def validateRecoveryWithM [Monad m] (backend : Backend m) (profile : RecoveryKeys.Profile) : Checker m := fun c x => do
  match ← prepareM backend c x.source with
  | .error e => return .error (.prepare e)
  | .ok scope =>
    let calls ← backend.authorize scope x.receipts
    let result ← RecoveryKeys.finishM calls.blake calls.history calls.note calls.sapling backend.job calls.noteJob
      scope calls.receipts profile
    calls.inspect result
    match result with
    | .error e => return .error (.finish e)
    | .ok accepted => return .ok (Checked.mk accepted)

/-- The original key-only checkers still accept the controller and candidate
    immediately after their backend, including under partial application. -/
abbrev validateRecoveryKeys (p : Interpreters) : Checker Id := validateRecoveryWith p {}
abbrev validateRecoveryKeysM [Monad m] (backend : Backend m) : Checker m :=
  validateRecoveryWithM backend {}

def RecoveryKeyChecked (edge : Edge) (profile : RecoveryKeys.Profile := {}) : Prop :=
  RecoveryKeys.check edge.result.checked.scope edge.result.receipts profile = .ok ()

structure RecoveryKeyRefines (p : Interpreters) (check : Checker Id) (profile : RecoveryKeys.Profile := {}) : Prop where
  ordinary : Refines p check
  checked : ∀ c x ok, check c x = .ok ok → RecoveryKeyChecked (recorded ok) profile

theorem guardRecoveryKeys_decide {check : Checker Id} {c x} {ok : Checked c x}
    (ordinary : check c x = .ok ok) :
    guardRecoveryKeys check c x =
      match RecoveryKeys.check ok.result.checked.scope ok.result.receipts with
      | .error e => .error (.finish e)
      | .ok () => .ok ok := by
  simp only [guardRecoveryKeys, ordinary, bind, pure]

theorem guardRecoveryKeys_success {check : Checker Id} {c x} {ok : Checked c x}
    (success : guardRecoveryKeys check c x = .ok ok) :
    check c x = .ok ok ∧ RecoveryKeyChecked (recorded ok) := by
  cases ordinary : check c x with
  | error e => simp [guardRecoveryKeys, ordinary, bind, pure] at success
  | ok result =>
    cases keyed : RecoveryKeys.check result.result.checked.scope result.result.receipts with
    | error e => simp [guardRecoveryKeys, ordinary, keyed, bind, pure] at success
    | ok u =>
      cases u
      simp only [guardRecoveryKeys_decide ordinary, keyed] at success
      cases success
      exact ⟨rfl, keyed⟩

theorem guardRecoveryKeys_refines {p : Interpreters} {check : Checker Id} (sound : Refines p check) :
    RecoveryKeyRefines p (guardRecoveryKeys check) :=
  ⟨fun c x ok success => sound c x ok (guardRecoveryKeys_success success).1,
    fun _ _ _ success => (guardRecoveryKeys_success success).2⟩

theorem validateRecoveryKeys_steps {p c x profile} {ok : Checked c x}
    (success : validateRecoveryWith p profile c x = .ok ok) :
    ∃ scope, MixedBlockValidation.prepare p.sha p.blake c.active.state
        ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt = .ok scope ∧
      RecoveryKeys.finish p.blake p.sinsemilla p.pedersen scope x.receipts profile = .ok ok.result := by
  unfold validateRecoveryWith at success
  dsimp only at success
  split at success
  · contradiction
  · rename_i scope ready
    split at success
    · contradiction
    · rename_i result finished
      cases success
      exact ⟨scope, ready, finished⟩

theorem validateRecoveryKeys_refines (p : Interpreters) (profile : RecoveryKeys.Profile := {}) :
    RecoveryKeyRefines p (validateRecoveryWith p profile) profile := by
  constructor
  · intro c x ok success
    obtain ⟨_, ready, finished⟩ := validateRecoveryKeys_steps success
    exact .pure ready (RecoveryKeys.finish_checked finished).2
  · intro c x ok success
    obtain ⟨_, _, finished⟩ := validateRecoveryKeys_steps success
    exact RecoveryKeys.finish_success_gate finished

theorem validateRecoveryKeys_decide {p c} {x : Candidate} {scope}
    (ready : MixedBlockValidation.prepare p.sha p.blake c.active.state
      ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt = .ok scope) (profile : RecoveryKeys.Profile := {}) :
    validateRecoveryWith p profile c x =
      match RecoveryKeys.check scope x.receipts profile with
      | .error e => .error (.finish e)
      | .ok () => validate p c x := by
  cases gate : RecoveryKeys.check scope x.receipts profile with
  | error e => simp [validateRecoveryWith, ready, RecoveryKeys.finish, gate, bind, Except.bind]
  | ok u =>
    cases u
    simp [validateRecoveryWith, validate, ready, RecoveryKeys.finish, gate, bind, Except.bind]
    rfl

private theorem staged_returned {exchange history note sapling job noteJob scope receipts result}
    (done : MixedBlockValidation.finishM (m := Id) exchange history note sapling job noteJob scope receipts = .ok result) :
    result.checked.scope = scope ∧ result.receipts = receipts := by
  have mapId {α β : Type} (f : α → β) (value : Id α) : f <$> value = f value := rfl
  simp only [MixedBlockValidation.finishM, bind, ExceptT.bind, ExceptT.mk, ExceptT.run,
    ExceptT.bindCont, ExceptT.pure, pure, mapId, Except.mapError] at done
  cases checked : MixedBlockValidation.checkHeaderM (m := Id) exchange job scope with
  | error e => simp only [checked] at done; contradiction
  | ok header =>
    simp only [checked] at done
    have bound : header.scope = scope := by
      simp only [MixedBlockValidation.checkHeaderM, bind, pure] at checked
      repeat' first | contradiction | split at checked
      all_goals cases checked; rfl
    repeat' first | contradiction | split at done
    cases done
    exact ⟨bound, rfl⟩

theorem validateRecoveryKeysM_steps {backend : Backend Id} {c x profile} {ok : Checked c x}
    (success : validateRecoveryWithM backend profile c x = .ok ok) :
    ∃ scope, prepareM backend c x.source = .ok scope ∧
      let calls : Exchanges Id := backend.authorize scope x.receipts
      RecoveryKeys.finishM (m := Id) calls.blake calls.history calls.note calls.sapling backend.job calls.noteJob
        scope calls.receipts profile = .ok ok.result := by
  simp only [validateRecoveryWithM, bind, pure] at success
  split at success
  · contradiction
  · rename_i scope ready
    split at success
    · contradiction
    · rename_i result finished
      cases success
      exact ⟨scope, ready, finished⟩

/-- On the exact authorized receipt vector a provider contradiction has
precedence even if the ordinary finisher would also have rejected the block. -/
theorem validateRecoveryKeysM_decide {backend : Backend Id} {c x scope}
    (ready : prepareM backend c x.source = .ok scope) (profile : RecoveryKeys.Profile := {}) :
    validateRecoveryWithM backend profile c x =
      match RecoveryKeys.check scope (backend.authorize scope x.receipts : Exchanges Id).receipts profile with
      | .error e => .error (.finish e)
      | .ok () => validateM backend c x := by
  cases gate : RecoveryKeys.check scope (backend.authorize scope x.receipts : Exchanges Id).receipts profile with
  | error e => simp [validateRecoveryWithM, ready, RecoveryKeys.finishM, gate, bind, pure]
  | ok u =>
    cases u
    simp [validateRecoveryWithM, validateM, ready, RecoveryKeys.finishM, gate, bind, pure]
    rfl

theorem validateRecoveryKeysM_refines {p : Interpreters} {backend : Backend Id}
    (sound : Refines p (validateM backend)) (profile : RecoveryKeys.Profile := {}) :
    RecoveryKeyRefines p (validateRecoveryWithM backend profile) profile := by
  have observed : ∀ c x ok, validateRecoveryWithM backend profile c x = .ok ok →
      validateM backend c x = .ok ok ∧ RecoveryKeyChecked (recorded ok) profile := by
    intro c x ok success
    obtain ⟨scope, ready, finished⟩ := validateRecoveryKeysM_steps success
    dsimp only at finished
    obtain ⟨checked, ordinary⟩ := RecoveryKeys.finishM_checked finished
    have same := validateRecoveryKeysM_decide ready profile
    rw [success, checked] at same
    obtain ⟨binding, receipts⟩ := staged_returned ordinary
    exact ⟨same.symm, by simpa only [RecoveryKeyChecked, recorded, binding, receipts] using checked⟩
  exact ⟨fun c x ok success => sound c x ok (observed c x ok success).1,
    fun c x ok success => (observed c x ok success).2⟩

structure RecoveryKeyCertified (p : Interpreters) (path : Path) (profile : RecoveryKeys.Profile := {}) : Prop where
  history : Certified p path
  checked : ∀ ⦃edge⦄, edge ∈ path.records → RecoveryKeyChecked edge profile

theorem RecoveryKeyCertified.ofEmpty {p : Interpreters} {path : Path}
    (history : Certified p path) (empty : path.records = []) (profile : RecoveryKeys.Profile := {}) :
    RecoveryKeyCertified p path profile where
  history := history
  checked := by simp [empty]

private theorem rebuild_keys {p : Interpreters} {check : Checker Id} {profile}
    (sound : RecoveryKeyRefines p check profile)
    {base earlier progress blocks result} {work : Controller} (path : Extension p base earlier work.active)
    (success : rebuildM check work progress blocks = .ok result) :
    ∃ fresh, Extension p base (earlier ++ fresh) result.active ∧
      fresh.map Edge.source = blocks.map Candidate.source ∧ ∀ edge ∈ fresh, RecoveryKeyChecked edge profile := by
  induction blocks generalizing earlier work progress with
  | nil =>
    change Except.ok work = _ at success
    cases success
    exact ⟨[], by simpa using path, rfl, by simp⟩
  | cons x rest ih =>
    cases ordinary : check work x with
    | error e => simp [rebuildM, ordinary, pure, bind] at success
    | ok ok =>
      have tail : rebuildM check (install ok) (progress + 1) rest = .ok result := by
        simpa [rebuildM, ordinary, pure, bind] using success
      have next : Extension p base (earlier ++ [recorded ok]) (install ok).active :=
        .next path (sound.ordinary work x ok ordinary)
      obtain ⟨fresh, built, sources, checked⟩ := ih next tail
      refine ⟨recorded ok :: fresh, by simpa using built, by simp [recorded, sources], ?_⟩
      intro edge member
      rcases List.mem_cons.mp member with rfl | later
      · exact sound.checked work x ok ordinary
      · exact checked edge later

/-- The controller installs only newly guarded edges and reuses the actual
retained cut of the already certified path. No recovery premise is needed
for any edge of the replacement suffix. -/
theorem RecoveryKeyRefines.switch_success {p : Interpreters} {check : Checker Id} {profile}
    (sound : RecoveryKeyRefines p check profile)
    {c : Controller} {keys blocks} (prior : RecoveryKeyCertified p c.active profile)
    (success : (switchM check c keys blocks).failure = none) :
    let next := (switchM check c keys blocks).published
    RecoveryKeyCertified p next.active profile ∧ c.generation < next.generation ∧
      ∃ base old fresh, rewind c.generation c.active keys = .ok base ∧ RecoveryKeyCertified p base profile ∧
        Extension p base old c.active ∧ Extension p base fresh next.active ∧
        fresh.map Edge.source = blocks.map Candidate.source ∧ ∀ edge ∈ fresh, RecoveryKeyChecked edge profile := by
  have advanced := switch_fresh check c keys blocks
  cases cut : rewind c.generation c.active keys with
  | error e => simp [switchM, Retained.switchM, cut, pure] at success
  | ok base =>
    obtain ⟨history, old, discarded, _⟩ := rewind_cut prior.history cut
    have retained : RecoveryKeyCertified p base profile := by
      refine ⟨history, ?_⟩
      intro edge member
      apply prior.checked
      rw [discarded.records]
      exact List.mem_append_right old.reverse member
    cases built : rebuildM check ⟨base, c.generation⟩ 0 blocks with
    | error stop => simp [switchM, Retained.switchM, cut, built, bind, pure, settle] at success
    | ok work =>
      obtain ⟨fresh, replacement, sources, checked⟩ := rebuild_keys sound (base := base) .here built
      simp only [List.nil_append] at replacement
      have published : (switchM check c keys blocks).published.active = work.active := by
        simp only [switchM, Retained.switchM, cut, built, bind, pure, settle, Retained.settle]
        split <;> rfl
      have final : RecoveryKeyCertified p work.active profile := by
        refine ⟨replacement.history history, ?_⟩
        intro edge member
        rw [replacement.records, List.mem_append, List.mem_reverse] at member
        exact member.elim (checked edge) (fun earlier => retained.checked earlier)
      exact ⟨published ▸ final, advanced, base, old, fresh, rfl, retained, discarded,
        published ▸ replacement, sources, checked⟩

theorem switch_guardRecoveryKeys {p : Interpreters} {check : Checker Id} (sound : Refines p check)
    {c : Controller} {keys blocks} (prior : RecoveryKeyCertified p c.active)
    (success : (switchM (guardRecoveryKeys check) c keys blocks).failure = none) :
    let next := (switchM (guardRecoveryKeys check) c keys blocks).published
    RecoveryKeyCertified p next.active ∧ c.generation < next.generation ∧
      ∃ base old fresh, rewind c.generation c.active keys = .ok base ∧ RecoveryKeyCertified p base ∧
        Extension p base old c.active ∧ Extension p base fresh next.active ∧
        fresh.map Edge.source = blocks.map Candidate.source ∧ ∀ edge ∈ fresh, RecoveryKeyChecked edge :=
  (guardRecoveryKeys_refines sound).switch_success prior success

private theorem issued_stops {check : Checker Id} {work blocks scope x}
    (issued : Issued check work blocks scope x) {reason}
    (refused : check scope x = .error reason) (progress : Nat) :
    work.generation ≤ scope.generation ∧
      rebuildM check work progress blocks =
        .error ⟨reason, progress + (scope.generation - work.generation), scope.generation⟩ := by
  induction issued generalizing progress with
  | here => simp [rebuildM, refused, bind, pure]
  | next accepted _ ih =>
    obtain ⟨reached, stopped⟩ := ih refused (progress + 1)
    simp only [install] at reached
    refine ⟨by omega, ?_⟩
    unfold rebuildM at stopped
    simp only [rebuildM, Retained.rebuildM, accepted, bind, stopped]
    congr 2
    simp only [install]
    omega

private theorem switch_issued_refusal {check : Checker Id} {c : Controller} {keys blocks base scope x reason}
    (cut : rewind c.generation c.active keys = .ok base)
    (issued : Issued check ⟨base, c.generation⟩ blocks scope x)
    (refused : check scope x = .error reason) :
    switchM check c keys blocks =
      ⟨⟨c.active, scope.generation + 1⟩, some reason, scope.generation - c.generation⟩ := by
  obtain ⟨_, stopped⟩ := issued_stops issued refused 0
  simp [switchM, Retained.switchM, cut, stopped, bind, pure, settle]

/-- A local contradiction on the actual successful ordinary result is the
reason the issued check stops. The whole private prefix is discarded, and the
reported progress counts precisely the installations before that scope. -/
theorem switch_recoveryKey_veto {check : Checker Id} {c : Controller} {keys blocks base scope x}
    (cut : rewind c.generation c.active keys = .ok base)
    (issued : Issued (guardRecoveryKeys check) ⟨base, c.generation⟩ blocks scope x)
    {ok : Checked scope x} (ordinary : check scope x = .ok ok) {reason}
    (veto : RecoveryKeys.check ok.result.checked.scope ok.result.receipts = .error reason) :
    switchM (guardRecoveryKeys check) c keys blocks =
      ⟨⟨c.active, scope.generation + 1⟩, some (.finish reason), scope.generation - c.generation⟩ := by
  apply switch_issued_refusal cut issued
  simp only [guardRecoveryKeys_decide ordinary, veto]

/-- A typed staged switch stops at the local veto even when ordinary
completion would itself refuse. No private edge is published. -/
theorem switch_validateRecoveryKeysM_veto {backend : Backend Id} {c : Controller}
    {keys blocks base scope x prepared reason profile}
    (cut : rewind c.generation c.active keys = .ok base)
    (issued : Issued (validateRecoveryWithM backend profile) ⟨base, c.generation⟩ blocks scope x)
    (ready : prepareM backend scope x.source = .ok prepared)
    (veto : RecoveryKeys.check prepared (backend.authorize prepared x.receipts : Exchanges Id).receipts profile = .error reason) :
    switchM (validateRecoveryWithM backend profile) c keys blocks =
      ⟨⟨c.active, scope.generation + 1⟩, some (.finish reason), scope.generation - c.generation⟩ := by
  apply switch_issued_refusal cut issued
  simp only [validateRecoveryKeysM_decide ready profile, veto]

private theorem retry_after_stop {check : Checker Id} {c : Controller} {keys blocks scope y reason profile}
    (failed : switchM check c keys blocks =
      ⟨⟨c.active, scope + 1⟩, some (.finish reason), scope - c.generation⟩)
    {retry : Checked ⟨c.active, scope + 1⟩ y}
    (candidate : check ⟨c.active, scope + 1⟩ y =
      match RecoveryKeys.check retry.result.checked.scope retry.result.receipts profile with
      | .error e => .error (.finish e)
      | .ok () => .ok retry) :
    let stopped := switchM check c keys blocks
    stopped.published.active = c.active ∧ c.generation < stopped.published.generation ∧
      scope < stopped.published.generation ∧
      switchM check stopped.published [] [y] =
        match RecoveryKeys.check retry.result.checked.scope retry.result.receipts profile with
        | .error e => ⟨retire stopped.published, some (.finish e), 0⟩
        | .ok () => ⟨install retry, none, 1⟩ := by
  have advanced := switch_fresh check c keys blocks
  simp only [failed] at advanced ⊢
  refine ⟨trivial, advanced, Nat.lt_succ_self _, ?_⟩
  cases decision : RecoveryKeys.check retry.result.checked.scope retry.result.receipts profile with
  | error e =>
    simp [switchM, Retained.switchM, rewind, rebuildM, candidate, decision, bind, pure, settle, retire]
  | ok u =>
    cases u
    simp [switchM, Retained.switchM, rewind, rebuildM, candidate, decision, bind, pure, settle]

/-- Restart from the retained path in a strictly newer generation, even
relative to the abandoned private scope. The retry's outcome is determined
by its own local decision, not an assumed successful publication. -/
theorem retry_after_recoveryKey_veto {check : Checker Id} {c : Controller} {keys blocks base scope x y}
    (cut : rewind c.generation c.active keys = .ok base)
    (issued : Issued (guardRecoveryKeys check) ⟨base, c.generation⟩ blocks scope x)
    {ok : Checked scope x} (ordinary : check scope x = .ok ok) {reason}
    (veto : RecoveryKeys.check ok.result.checked.scope ok.result.receipts = .error reason)
    {retry : Checked ⟨c.active, scope.generation + 1⟩ y}
    (candidate : check ⟨c.active, scope.generation + 1⟩ y = .ok retry) :
    let failed := switchM (guardRecoveryKeys check) c keys blocks
    failed.published.active = c.active ∧ c.generation < failed.published.generation ∧
      scope.generation < failed.published.generation ∧
      switchM (guardRecoveryKeys check) failed.published [] [y] =
        match RecoveryKeys.check retry.result.checked.scope retry.result.receipts with
        | .error e => ⟨retire failed.published, some (.finish e), 0⟩
        | .ok () => ⟨install retry, none, 1⟩ := by
  exact retry_after_stop (switch_recoveryKey_veto cut issued ordinary veto) (guardRecoveryKeys_decide candidate)

/-- Retry the typed staged checker from the retained path, using the new
candidate's own recovery decision to determine whether it installs. -/
theorem retry_after_validateRecoveryKeysM_veto {backend : Backend Id} {c : Controller}
    {keys blocks base scope x y prepared reason profile}
    (cut : rewind c.generation c.active keys = .ok base)
    (issued : Issued (validateRecoveryWithM backend profile) ⟨base, c.generation⟩ blocks scope x)
    (ready : prepareM backend scope x.source = .ok prepared)
    (veto : RecoveryKeys.check prepared (backend.authorize prepared x.receipts : Exchanges Id).receipts profile = .error reason)
    {retry : Checked ⟨c.active, scope.generation + 1⟩ y}
    (candidate : validateM backend ⟨c.active, scope.generation + 1⟩ y = .ok retry) :
    let failed := switchM (validateRecoveryWithM backend profile) c keys blocks
    failed.published.active = c.active ∧ c.generation < failed.published.generation ∧
      scope.generation < failed.published.generation ∧
      switchM (validateRecoveryWithM backend profile) failed.published [] [y] =
        match RecoveryKeys.check retry.result.checked.scope retry.result.receipts profile with
        | .error e => ⟨retire failed.published, some (.finish e), 0⟩
        | .ok () => ⟨install retry, none, 1⟩ := by
  apply retry_after_stop (switch_validateRecoveryKeysM_veto cut issued ready veto) (retry := retry) (profile := profile)
  obtain ⟨newScope, newReady, finished⟩ := validateM_steps candidate
  dsimp only at finished
  obtain ⟨binding, receipts⟩ := staged_returned finished
  rw [validateRecoveryKeysM_decide newReady profile, binding, receipts, candidate]

end Zcash.Chain.Historical.Branch
