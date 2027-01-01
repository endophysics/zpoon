module

public import Zcash.Runtime.Historical.TypedSelectionProofs
import all Zcash.Runtime.Historical.WorkerAttempt
import all Zcash.Runtime.Historical.WorkerAuthorization
import all Zcash.Runtime.Historical.SelectionProbe
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Chain.Historical.BranchExec
import all Zcash.Validation.Historical.Ironwood.LocalFinish
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe

open WorkerReplay WorkerPreparation WorkerAuthorization WorkerAttempt
open Zcash.Chain.Historical.Branch Zcash.Validation.Historical

private theorem bindIO (act : IO α) (next : α → IO β) (s : World) :
    (act >>= next) s = EST.bind act next s := rfl

private theorem pureIO (a : α) (s : World) : (pure a : IO α) s = .ok a s := rfl

private theorem transportBind (act : Transport α) (next : α → Transport β) (s : World) :
    (act >>= next) s = EST.bind act.run (ExceptT.bindCont next) s := rfl

/-- The selected checker distinguishes a transport-layer typed refusal from
an ordinary checker error, but `attemptWith` returns exactly the same typed
cause and neither runs success diagnostics nor catches an IO exception. -/
theorem local_refusal_at {p limit realize c x b s u v f}
    (room : c.generation < limit) (era : p.rejectsNextEra c.active.state = false)
    (issued : backend p s = .ok b u)
    (checked : (selectedChecker p (realize b) c x).run u = .ok (.error f) v ∨
      (selectedChecker p (realize b) c x).run u = .ok (.ok (.error f)) v) :
    attemptWith p limit realize c x s = .ok (.error f) v := by
  rcases checked with checked | checked <;>
    simp only [attemptWith, Nat.not_le_of_lt room, era, Bool.false_eq_true, ↓reduceIte,
      bind, instMonadEIO._aux_13, EST.bind, tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
      instMonadExceptOfEIO._aux_3, EST.tryCatch, issued, checked, EarlyReturn.runK, EarlyReturnT.return,
      EST.pure] <;> rfl

/-- Local-only dispatch up to the exact selected preauthorization gate. -/
theorem selected_action_refusal_at {p b c x scope ready s t error}
    (full : p.actionMode = .fullLocal) (sprout : p.localSprout = true)
    (prepared : (prepareM b c x.source).run s = .ok (.ok (.ok scope)) t)
    (sprouted : MixedBlockValidation.prepareSprout scope = .ok ready)
    (failed : Ironwood.preauthorize p.checkAction p.actionMode scope = .error error) :
    (selectedChecker p b c x).run s = .ok (.ok (.error (.localAction error))) t := by
  have dispatch : (p.actionMode != .native || p.localSapling.isSome) = true := by rw [full]; rfl
  simp only [selectedChecker, dispatch, ↓reduceIte]
  change prepareM b c x.source s = _ at prepared
  unfold validateLocalProofsM
  change EST.bind _ _ s = _
  simp only [transportBind, ExceptT.run, EST.bind, prepared, ExceptT.bindCont, sprout, ↓reduceIte,
    sprouted, Functor.map, Except.map, failed]
  rfl

/-- A typed refusal from the actual backend authorizer occurs before the
finisher and does not request an inspection or completion exchange. -/
theorem selected_authorizer_refusal_at {p b c x scope ready token s t v failure}
    (full : p.actionMode = .fullLocal) (sprout : p.localSprout = true)
    (prepared : (prepareM b c x.source).run s = .ok (.ok (.ok scope)) t)
    (sprouted : MixedBlockValidation.prepareSprout scope = .ok ready)
    (authorized : Ironwood.preauthorize p.checkAction p.actionMode scope = .ok token)
    (failed : (b.authorize scope x.receipts).run t = .ok (.error failure) v) :
    (selectedChecker p b c x).run s = .ok (.error failure) v := by
  have dispatch : (p.actionMode != .native || p.localSapling.isSome) = true := by rw [full]; rfl
  simp only [selectedChecker, dispatch, ↓reduceIte]
  change prepareM b c x.source s = _ at prepared
  change b.authorize scope x.receipts t = _ at failed
  unfold validateLocalProofsM
  change EST.bind _ _ s = _
  simp only [transportBind, ExceptT.run, EST.bind, prepared, ExceptT.bindCont, sprout, ↓reduceIte,
    sprouted, Functor.map, Except.map, authorized, failed]
  rfl

theorem selected_era_from_preparation {p : Providers} {sha blake parent cursor receivedAt scope}
    (prepared : MixedBlockValidation.prepare sha blake parent cursor receivedAt = .ok scope)
    (allowed : p.checkEra scope = .ok ()) : p.rejectsNextEra parent = false :=
  nextEra_of_preparation prepared allowed

theorem selected_action_ready {check scope inventory}
    (passed : Ironwood.LocalAuthorization.runFor true check scope = .ok inventory) :
    ∃ token, Ironwood.preauthorize check .fullLocal scope = .ok token := by
  unfold Ironwood.preauthorize
  split
  · rename_i refused; rw [passed] at refused; cases refused
  · exact ⟨_, rfl⟩

theorem selected_action_error {check scope error}
    (failed : Ironwood.LocalAuthorization.runFor true check scope = .error error) :
    Ironwood.preauthorize check .fullLocal scope = .error error := by
  unfold Ironwood.preauthorize
  split
  · rename_i other checked
    cases Except.error.inj (checked.symm.trans failed)
    rfl
  · rename_i checked; rw [failed] at checked; cases checked

/-- The selected state producer executes before residual authorization. -/
theorem configured_state_error {p b scope receipts reason world replay}
    (enabled : p.state.enabled = true) (checked : p.checkEra scope = .ok ())
    (hasConfig : p.config.isNone = false)
    (failed : (LocalState.Plan.mk p.state p.receiptMode scope).produce = .error reason) :
    ((configured p false replay b).authorize scope receipts).run world = .ok (.error (produceFailure reason)) world := by
  rw [configuredCall]
  change (withSelectedState p b).authorize scope (suppliedRows p replay receipts) world = _
  simp only [withSelectedState, hasConfig, ↓reduceIte, withState, enabled, Bool.not_true, Bool.false_eq_true,
    transportBind, ExceptT.run, ExceptT.mk, EST.bind, EST.pure, ExceptT.bindCont, checked, failed, Except.mapError]
  rfl

/-- The state packet is produced before normalizing the exact proof slots.
A local proof refusal stops before either tree clock or capture cell. -/
theorem configured_proof_error {p b scope receipts reason world replay}
    (issued : Returned (backend p) b)
    (enabled : p.state.enabled = true) (checkEra : p.checkEra scope = .ok ())
    (hasConfig : p.config.isNone = false)
    (produced : ∃ plan, (LocalState.Plan.mk p.state p.receiptMode scope).produce = .ok plan)
    (proofOwner : p.proofRoute.enabled = true)
    (failed : p.proofRoute.normalize scope
      (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state (p.receiptMode.jobs scope)))
      (suppliedRows p replay receipts) = .error reason) :
    ((configured p false replay b).authorize scope receipts).run world =
      .ok (.error (.finish (.joinSplitInputs reason))) world := by
  obtain ⟨plan, built⟩ := produced
  obtain ⟨base, rfl, _⟩ := backend_core issued
  rw [configuredCall]
  change (withSelectedState p (withSproutGroth16 p base)).authorize scope (suppliedRows p replay receipts) world = _
  simp only [withSelectedState, hasConfig, ↓reduceIte, withState, enabled, Bool.not_true, Bool.false_eq_true,
    withSproutGroth16, proofOwner, transportBind, ExceptT.run, ExceptT.mk, EST.bind, EST.pure, ExceptT.bindCont,
    checkEra, built, failed, Except.mapError, Function.comp_apply]
  rfl

/-- After proof normalization, the selected Ed25519 gate is still before
native job allocation, capture, or materialization. -/
theorem configured_signature_error {p b scope receipts reason world replay mode proof}
    (issued : Returned (backend p) b)
    (enabled : p.state.enabled = true) (checkEra : p.checkEra scope = .ok ())
    (hasConfig : p.config.isNone = false)
    (produced : ∃ plan, (LocalState.Plan.mk p.state p.receiptMode scope).produce = .ok plan)
    (proofOwner : p.proofRoute.enabled = true)
    (proved : p.proofRoute.normalize scope
      (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state (p.receiptMode.jobs scope)))
      (suppliedRows p replay receipts) = .ok proof)
    (signatureMode : p.joinSplitSignatures = some mode)
    (failed : MixedBlockValidation.localSignatureReceipts mode scope proof
      (externalJobs p.state (p.receiptMode.jobs scope)) = .error (.joinSplitInputs reason)) :
    ((configured p false replay b).authorize scope receipts).run world =
      .ok (.error (.finish (.joinSplitInputs reason))) world := by
  obtain ⟨plan, built⟩ := produced
  obtain ⟨base, rfl, core⟩ := backend_core issued
  have wrong : signatureRows p scope proof (externalJobs p.state (p.receiptMode.jobs scope)) =
      .error (.finish (.joinSplitInputs reason)) := by
    unfold signatureRows
    split
    · rename_i missing; rw [signatureMode] at missing; cases missing
    · rename_i actual found
      cases Option.some.inj (found.symm.trans signatureMode)
      split
      · rename_i other ran; cases Except.error.inj (ran.symm.trans failed); rfl
      · rename_i ran; rw [failed] at ran; cases ran
  have stopped : base.authorize scope proof world = .ok (.error (.finish (.joinSplitInputs reason))) world := by
    rw [core]
    simp only [authorizeCore, Functor.map, transportBind, ExceptT.mk, EST.bind, EST.pure, ExceptT.run,
      ExceptT.bindCont, wrong]
    rfl
  rw [configuredCall]
  change (withSelectedState p (withSproutGroth16 p base)).authorize scope (suppliedRows p replay receipts) world = _
  simp only [withSelectedState, hasConfig, ↓reduceIte, withState, enabled, Bool.not_true, Bool.false_eq_true,
    withSproutGroth16, proofOwner, transportBind, ExceptT.run, ExceptT.mk, EST.bind, EST.pure, ExceptT.bindCont,
    checkEra, built, proved, Except.mapError, Function.comp_apply, pureIO, stopped]
  rfl

open Zcash.Chain.Historical.Selection WorkerPublication in
/-- A real refused attempt is journaled without installing or deleting a
contender. It consumes the invocation's generation and book revision. -/
def TypedSelection.refused (run : SelectionProbe.Session) (rank : Nat) (f : Failure) : SelectionProbe.Transition :=
  let book := {run.book with
    current := retire run.book.current
    revision := run.book.revision + 1
    refusals := (rank, f) :: run.book.refusals}
  ⟨some {run with book}, classify f, some rank, 0, false, some f⟩

open Zcash.Chain.Historical.Selection WorkerPublication in
theorem TypedSelection.execute_check_stopped {p context spool failed run rank x budget parent s t f}
    (registered : checkedAt run.book rank x = .ok (parent, x))
    (notStale : classify f ≠ .stale)
    (notChecked : classify f ≠ .checked)
    (actual : persistAttempt context spool failed
      (attemptWith p (run.book.current.generation + SelectionProbe.checkAllowance budget)
        (configured p false false)) parent x s = .ok (.error f) t) :
    execute p context spool failed run (.check rank x budget) s = .ok (refused run rank f) t := by
  change persistAttempt context spool failed
    (attemptWith p (run.book.current.generation + SelectionProbe.checkAllowance budget)
      (withSelectedState p)) parent x s = _ at actual
  have fresh : (classify f == .stale) = false := by cases h : classify f <;> first | rfl | exact (notStale h).elim
  have rejected : (classify f != .checked) = true := by cases h : classify f <;> first | rfl | exact (notChecked h).elim
  have increment : (run.book.revision + 1 != run.book.revision) = true :=
    bne_iff_ne.mpr (by omega)
  simp only [execute, SelectionProbe.perform, completeM, registered, bindIO, EST.bind, actual, pureIO,
    fresh, rejected, increment, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.head?_cons, Option.map_some, refused]

open Zcash.Chain.Historical.Selection WorkerPublication in
theorem TypedSelection.execute_check_refused {p context spool failed run rank x budget parent s t f}
    (registered : checkedAt run.book rank x = .ok (parent, x))
    (consensus : classify f = .rejected)
    (actual : persistAttempt context spool failed
      (attemptWith p (run.book.current.generation + SelectionProbe.checkAllowance budget)
        (configured p false false)) parent x s = .ok (.error f) t) :
    execute p context spool failed run (.check rank x budget) s = .ok (refused run rank f) t :=
  execute_check_stopped registered (by rw [consensus]; decide) (by rw [consensus]; decide) actual

end Zcash.Runtime.Historical.BranchProbe
