module

public import Zcash.Chain.Historical.RecoveryKeys
public import Zcash.Chain.Historical.BranchSourceProofs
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

abbrev validateRecoveryKeys (p : Interpreters) : Checker Id := guardRecoveryKeys (validate p)

abbrev validateRecoveryKeysM [Monad m] (backend : Backend m) : Checker m :=
  guardRecoveryKeys (validateM backend)

def RecoveryKeyChecked (edge : Edge) : Prop :=
  RecoveryKeys.check edge.result.checked.scope edge.result.receipts = .ok ()

structure RecoveryKeyRefines (p : Interpreters) (check : Checker Id) : Prop where
  ordinary : Refines p check
  checked : ∀ c x ok, check c x = .ok ok → RecoveryKeyChecked (recorded ok)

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

theorem validateRecoveryKeys_refines (p : Interpreters) : RecoveryKeyRefines p (validateRecoveryKeys p) :=
  guardRecoveryKeys_refines (validate_refines p)

/-- The same scope used for preparation is used by the pure finisher. The
ordinary finisher supplies that equality, not a separate postflight premise. -/
theorem validateRecoveryKeys_steps {p c x} {ok : Checked c x}
    (success : validateRecoveryKeys p c x = .ok ok) :
    ∃ scope, MixedBlockValidation.prepare p.sha p.blake c.active.state
        ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt = .ok scope ∧
      RecoveryKeys.finish p.blake p.sinsemilla p.pedersen scope x.receipts = .ok ok.result := by
  obtain ⟨ordinary, checked⟩ := guardRecoveryKeys_success success
  obtain ⟨scope, ready, done⟩ := validate_steps ordinary
  obtain ⟨_, _, _, _, binding, receipts, _⟩ :=
    MixedBlockValidation.finish_success_plans p.blake scope x.receipts ok.result done
  change RecoveryKeys.check ok.result.checked.scope ok.result.receipts = .ok () at checked
  rw [binding, receipts] at checked
  exact ⟨scope, ready, by simpa [RecoveryKeys.finish, checked, bind, Except.bind] using done⟩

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

/-- On a staged success the guard is the postflight on the same prepared scope
and receipts passed to the finisher. This association does not depend on the
truthfulness of the transports. The ordinary refinement still does. -/
theorem validateRecoveryKeysM_steps {backend : Backend Id} {c x} {ok : Checked c x}
    (success : validateRecoveryKeysM backend c x = .ok ok) :
    ∃ scope, prepareM backend c x.source = .ok scope ∧
      let calls : Exchanges Id := backend.authorize scope x.receipts
      RecoveryKeys.finishM (m := Id) calls.blake calls.history calls.note calls.sapling backend.job calls.noteJob
        scope calls.receipts = .ok ok.result := by
  obtain ⟨ordinary, checked⟩ := guardRecoveryKeys_success success
  obtain ⟨scope, ready, done⟩ := validateM_steps ordinary
  dsimp only at done
  obtain ⟨binding, receipts⟩ := staged_returned done
  change RecoveryKeys.check ok.result.checked.scope ok.result.receipts = .ok () at checked
  rw [binding, receipts] at checked
  exact ⟨scope, ready, by simpa [RecoveryKeys.finishM, checked] using done⟩

structure RecoveryKeyCertified (p : Interpreters) (path : Path) : Prop where
  history : Certified p path
  checked : ∀ ⦃edge⦄, edge ∈ path.records → RecoveryKeyChecked edge

theorem RecoveryKeyCertified.ofEmpty {p : Interpreters} {path : Path}
    (history : Certified p path) (empty : path.records = []) : RecoveryKeyCertified p path where
  history := history
  checked := by simp [empty]

private theorem rebuild_keys {p : Interpreters} {check : Checker Id} (sound : RecoveryKeyRefines p check)
    {base earlier progress blocks result} {work : Controller} (path : Extension p base earlier work.active)
    (success : rebuildM check work progress blocks = .ok result) :
    ∃ fresh, Extension p base (earlier ++ fresh) result.active ∧
      fresh.map Edge.source = blocks.map Candidate.source ∧ ∀ edge ∈ fresh, RecoveryKeyChecked edge := by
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
theorem switch_guardRecoveryKeys {p : Interpreters} {check : Checker Id} (sound : Refines p check)
    {c : Controller} {keys blocks} (prior : RecoveryKeyCertified p c.active)
    (success : (switchM (guardRecoveryKeys check) c keys blocks).failure = none) :
    let next := (switchM (guardRecoveryKeys check) c keys blocks).published
    RecoveryKeyCertified p next.active ∧ c.generation < next.generation ∧
      ∃ base old fresh, rewind c.generation c.active keys = .ok base ∧ RecoveryKeyCertified p base ∧
        Extension p base old c.active ∧ Extension p base fresh next.active ∧
        fresh.map Edge.source = blocks.map Candidate.source ∧ ∀ edge ∈ fresh, RecoveryKeyChecked edge := by
  have advanced := switch_fresh (guardRecoveryKeys check) c keys blocks
  cases cut : rewind c.generation c.active keys with
  | error e => simp [switchM, Retained.switchM, cut, pure] at success
  | ok base =>
    obtain ⟨history, old, discarded, _⟩ := rewind_cut prior.history cut
    have retained : RecoveryKeyCertified p base := by
      refine ⟨history, ?_⟩
      intro edge member
      apply prior.checked
      rw [discarded.records]
      exact List.mem_append_right old.reverse member
    cases built : rebuildM (guardRecoveryKeys check) ⟨base, c.generation⟩ 0 blocks with
    | error stop => simp [switchM, Retained.switchM, cut, built, bind, pure, settle] at success
    | ok work =>
      obtain ⟨fresh, replacement, sources, checked⟩ := rebuild_keys (guardRecoveryKeys_refines sound)
        (base := base) .here built
      simp only [List.nil_append] at replacement
      have published : (switchM (guardRecoveryKeys check) c keys blocks).published.active = work.active := by
        simp only [switchM, Retained.switchM, cut, built, bind, pure, settle, Retained.settle]
        split <;> rfl
      have final : RecoveryKeyCertified p work.active := by
        refine ⟨replacement.history history, ?_⟩
        intro edge member
        rw [replacement.records, List.mem_append, List.mem_reverse] at member
        exact member.elim (checked edge) (fun earlier => retained.checked earlier)
      exact ⟨published ▸ final, advanced, base, old, fresh, rfl, retained, discarded,
        published ▸ replacement, sources, checked⟩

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
  have refused : guardRecoveryKeys check scope x = .error (.finish reason) := by
    simp only [guardRecoveryKeys_decide ordinary, veto]
  obtain ⟨_, stopped⟩ := issued_stops issued refused 0
  simp [switchM, Retained.switchM, cut, stopped, bind, pure, settle]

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
  have failed := switch_recoveryKey_veto cut issued ordinary veto
  have advanced := switch_fresh (guardRecoveryKeys check) c keys blocks
  simp only [failed] at advanced ⊢
  refine ⟨trivial, advanced, Nat.lt_succ_self _, ?_⟩
  cases decision : RecoveryKeys.check retry.result.checked.scope retry.result.receipts with
  | error e =>
    simp [switchM, Retained.switchM, rewind, rebuildM, guardRecoveryKeys_decide candidate, decision,
      bind, pure, settle, retire]
  | ok u =>
    cases u
    simp [switchM, Retained.switchM, rewind, rebuildM, guardRecoveryKeys_decide candidate, decision,
      bind, pure, settle]

end Zcash.Chain.Historical.Branch
