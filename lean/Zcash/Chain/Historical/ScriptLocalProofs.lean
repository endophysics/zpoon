module

public import Zcash.Chain.Historical.ScriptLocalExec
public import Zcash.Chain.Historical.ScriptExecutionProofs
public import Zcash.Chain.Historical.RecoveryKeyBranch
public import Zcash.Validation.Historical.ScriptLocalProofs
public import Zcash.Validation.Historical.ConcreteShaProofs
import all Zcash.Chain.Historical.BranchExec
import all Zcash.Chain.Historical.RecoveryKeyBranch
import all Zcash.Chain.Historical.ScriptLocalExec

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical Zcash.Validation.Historical.ScriptLocal
open Zcash.Primitives Zcash.Primitives.Historical
open UtxoProvenance (MixedExecutionHistory HistoryDerivedContext recordedBlock)

/-- The selected runner, not the submitter, fixes the receipt vector. -/
structure ScriptRefines (p : Interpreters) (profile : Profile) (check : Checker Id) : Prop where
  ordinary : Refines p check
  checked : ∀ c x ok, check c x = .ok ok → profile.check ok.result.receipts = true

theorem validateScripts_refines (p : Interpreters) (profile : Profile) :
    ScriptRefines p profile (validateScripts p profile) := by
  have success : ∀ c x ok, validateScripts p profile c x = .ok ok →
      validate p c x = .ok ok ∧ profile.check ok.result.receipts = true := by
    intro c x ok h
    unfold validateScripts at h
    split at h <;> try contradiction
    rename_i scope ready
    split at h <;> try contradiction
    rename_i checked
    split at h <;> try contradiction
    rename_i result finished
    cases h
    have bound := (MixedBlockValidation.finish_success_steps _ _ _ _ finished).2.2.1
    exact ⟨by simp [validate,ready,finished], by simp [bound]; simpa using checked⟩
  exact ⟨fun c x ok h => validate_refines p c x ok (success c x ok h).1, fun c x ok h => (success c x ok h).2⟩

theorem validateScriptsM_decide {backend : Backend Id} {c x scope}
    (ready : prepareM backend c x.source = .ok scope) (profile : Profile) :
    validateScriptsM backend profile c x =
      if profile.check (backend.authorize scope x.receipts : Exchanges Id).receipts then validateM backend c x
      else .error scriptAssociation := by
  cases gate : profile.check (backend.authorize scope x.receipts : Exchanges Id).receipts <;>
    simp [validateScriptsM,validateM,ready,gate,bind,pure]
  rfl

/-- The ordinary transport refinement carries the plans, two tree meanings
and hash exchanges. It supplies no per-event validity hypothesis. -/
theorem validateScriptsM_refines {p : Interpreters} {backend : Backend Id}
    (sound : Refines p (validateM backend)) (profile : Profile) :
    ScriptRefines p profile (validateScriptsM backend profile) := by
  have success : ∀ c x ok, validateScriptsM backend profile c x = .ok ok →
      validateM backend c x = .ok ok ∧ profile.check ok.result.receipts = true := by
    intro c x ok h
    cases ready : prepareM backend c x.source with
    | error e => simp [validateScriptsM,ready,bind,pure] at h
    | ok scope =>
      rw [validateScriptsM_decide ready] at h
      split at h <;> try contradiction
      rename_i gate
      obtain ⟨actual,prepared,done⟩ := validateM_steps h
      obtain rfl := Except.ok.inj (ready.symm.trans prepared)
      exact ⟨h,by rw [(staged_returned done).2]; exact gate⟩
  exact ⟨fun c x ok h => sound c x ok (success c x ok h).1, fun c x ok h => (success c x ok h).2⟩

structure ScriptCertified (p : Interpreters) (profile : Profile) (path : Path) : Prop where
  history : Certified p path
  checked : ∀ edge ∈ path.records, profile.check edge.result.receipts = true

theorem ScriptCertified.ofEmpty {p : Interpreters} {path : Path} (profile : Profile)
    (history : Certified p path) (empty : path.records = []) : ScriptCertified p profile path :=
  ⟨history,by simp [empty]⟩

private theorem rebuild_scripts {p profile check} (sound : ScriptRefines p profile check)
    {work : Controller} {progress blocks result} (prior : ScriptCertified p profile work.active)
    (success : rebuildM check work progress blocks = .ok result) : ScriptCertified p profile result.active := by
  induction blocks generalizing work progress with
  | nil => change Except.ok work = _ at success; cases success; exact prior
  | cons x rest ih =>
    cases accepted : check work x with
    | error e => simp [rebuildM, Zcash.Chain.Retained.rebuildM, accepted, pure, bind] at success
    | ok ok =>
      have next : ScriptCertified p profile (install ok).active := by
        refine ⟨.step prior.history (sound.ordinary _ _ _ accepted), ?_⟩
        intro e h
        rcases List.mem_cons.mp h with rfl | earlier
        · exact sound.checked _ _ _ accepted
        · exact prior.checked e earlier
      exact ih next (progress := progress+1) (by
        simpa [rebuildM, Zcash.Chain.Retained.rebuildM, accepted, pure, bind] using success)

/-- The same controller publishes the retained prefix and freshly checked
suffix. An edge kept across a cut needs only its *prior* certification. -/
theorem ScriptRefines.publish {p profile check} (sound : ScriptRefines p profile check)
    {c : Controller} {keys blocks} (prior : ScriptCertified p profile c.active)
    (success : (switchM check c keys blocks).failure = none) :
    let next := (switchM check c keys blocks).published
    ScriptCertified p profile next.active ∧ c.generation < next.generation ∧
      ∃ base old fresh, Certified p base ∧ Extension p base old c.active ∧
        Extension p base fresh next.active ∧ fresh.map Edge.source = blocks.map Candidate.source := by
  have ordinary := switch_success sound.ordinary prior.history success
  refine ⟨?_,ordinary.2⟩
  cases cut : rewind c.generation c.active keys with
  | error e => simp [switchM, Zcash.Chain.Retained.switchM, cut, pure] at success
  | ok base =>
    obtain ⟨history, old, discarded, _⟩ := rewind_cut prior.history cut
    have retained : ScriptCertified p profile base := by
      refine ⟨history, ?_⟩
      intro e member
      apply prior.checked
      rw [discarded.records]
      exact List.mem_append_right _ member
    cases built : rebuildM check ⟨base,c.generation⟩ 0 blocks with
    | error stop =>
      simp [switchM, Zcash.Chain.Retained.switchM, cut, built, bind, pure, settle, Zcash.Chain.Retained.settle] at success
    | ok work =>
      have established := rebuild_scripts sound retained built
      simp only [switchM, Zcash.Chain.Retained.switchM, cut, built, bind, pure, settle, Zcash.Chain.Retained.settle]
      split <;> exact established

/-- Expand the conclusion to recover the exact spend and its branch-local
ancestry, including for an edge from the new replacement suffix. -/
def ScriptOccurrence (p : Interpreters) (e : Edge) (vm : Zcash.Pools.Transparent.Script.VM.Primitives)
    (n : Nat) (dto : Transaction) (view : Zcash.Transaction.Supported.View) (i : Nat)
    (wire : Zcash.Transaction.Transparent.Wire.InputView) : Prop :=
  ∃ blocks previous coin events, MixedExecutionHistory p.sha p.blake blocks e.before ∧
    ScriptExecution.AcceptedInput p.sha p.blake vm e.before e.source.raw e.source.receivedAt e.result n dto
      (ScriptDigest.TxView.ofView e.result.prepared.era view) i wire previous coin events ∧
    HistoryDerivedContext p.sha p.blake (blocks.map recordedBlock) e.before e.source.raw
      e.result.commitments.projection.block e.result.commitments.projection.view n dto previous

variable {p : Interpreters} {path : Path} {e : Edge} {n i : Nat} {dto : Transaction}
  {view : Zcash.Transaction.Supported.View} {wire : Zcash.Transaction.Transparent.Wire.InputView}

theorem ScriptCertified.hashes_input (installed : ScriptCertified p hashes path) (mem : e ∈ path.records)
    {verify : Verify} (external : OnRows (ForeignVerify verify) e.result.receipts)
    (ordinary : 0 < n) (projected : e.result.commitments.projection.block.transactions[n]? = some dto)
    (original : e.result.commitments.projection.view.transactions[n]? = some view) (found : view.inputs[i]? = some wire) :
    ScriptOccurrence p e (ScriptHashes.primitives verify) n dto view i wire :=
  ScriptExecution.retained_history installed.history mem (hashes_truth (installed.checked e mem) external)
    ordinary projected original found

theorem ScriptCertified.ecdsa_input (installed : ScriptCertified p ecdsa path) (mem : e ∈ path.records)
    {f : ForeignHashes} (external : OnRows f.required e.result.receipts)
    (ordinary : 0 < n) (projected : e.result.commitments.projection.block.transactions[n]? = some dto)
    (original : e.result.commitments.projection.view.transactions[n]? = some view) (found : view.inputs[i]? = some wire) :
    ScriptOccurrence p e f.meaning n dto view i wire :=
  ScriptExecution.retained_history installed.history mem (ecdsa_truth (installed.checked e mem) external)
    ordinary projected original found

theorem ScriptCertified.input (installed : ScriptCertified p combined path) (mem : e ∈ path.records)
    (ordinary : 0 < n) (projected : e.result.commitments.projection.block.transactions[n]? = some dto)
    (original : e.result.commitments.projection.view.transactions[n]? = some view) (found : view.inputs[i]? = some wire) :
    ScriptOccurrence p e primitives n dto view i wire :=
  ScriptExecution.retained_history installed.history mem (combined_truth (installed.checked e mem))
    ordinary projected original found

theorem published_input {backend : Backend Id} {c : Controller} {keys blocks}
    (transport : Refines p (validateM backend)) (prior : ScriptCertified p combined c.active)
    (ok : (switchM (validateScriptsM backend combined) c keys blocks).failure = none)
    (mem : e ∈ (switchM (validateScriptsM backend combined) c keys blocks).published.active.records)
    (ordinary : 0 < n) (projected : e.result.commitments.projection.block.transactions[n]? = some dto)
    (original : e.result.commitments.projection.view.transactions[n]? = some view) (found : view.inputs[i]? = some wire) :
    ScriptOccurrence p e primitives n dto view i wire :=
  ((validateScriptsM_refines transport combined).publish prior ok).1.input mem ordinary projected original found

/-- Refusal at an actually issued private call discards the whole partial
replacement. The healthy call must pass the selected checker afresh. -/
theorem script_veto_retry {backend : Backend Id} {c : Controller} {keys blocks base scope x y prepared}
    (cut : rewind c.generation c.active keys = .ok base)
    (issued : Issued (validateScriptsM backend combined) ⟨base,c.generation⟩ blocks scope x)
    (progress : c.generation < scope.generation) (ready : prepareM backend scope x.source = .ok prepared)
    (veto : combined.check (backend.authorize prepared x.receipts : Exchanges Id).receipts = false)
    {retry : Checked ⟨c.active,scope.generation + 1⟩ y}
    (healthy : validateScriptsM backend combined ⟨c.active,scope.generation + 1⟩ y = .ok retry) :
    let failed := switchM (validateScriptsM backend combined) c keys blocks
    failed.failure = some scriptAssociation ∧ 0 < failed.progress ∧ failed.published.active = c.active ∧
      scope.generation < failed.published.generation ∧
      switchM (validateScriptsM backend combined) failed.published [] [y] = ⟨install retry,none,1⟩ := by
  have rejected : validateScriptsM backend combined scope x = .error scriptAssociation := by
    rw [validateScriptsM_decide ready, veto]; rfl
  have stopped := switch_issued_refusal cut issued rejected
  dsimp only
  rw [stopped]
  refine ⟨rfl,Nat.sub_pos_of_lt progress,rfl,Nat.lt_succ_self _,?_⟩
  simp [switchM, Zcash.Chain.Retained.switchM, rewind, Zcash.Chain.Retained.rewind,
    rebuildM, Zcash.Chain.Retained.rebuildM, bind, pure, healthy, settle, Zcash.Chain.Retained.settle]

end Zcash.Chain.Historical.Branch
