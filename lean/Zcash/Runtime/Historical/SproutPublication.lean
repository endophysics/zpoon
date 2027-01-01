module

public import Zcash.Chain.Historical.SproutGroth16Installed
public import Zcash.Chain.Historical.SproutPhgrInstalled
public import Zcash.Chain.Historical.SproutLocalJoinSplit
public import Zcash.Runtime.Historical.BranchStateIO
public import Zcash.Runtime.Historical.JoinSplitSignatureIO
public import Zcash.Runtime.Historical.RetainedReplay
public import Zcash.Runtime.Historical.PedersenChecks
import all Zcash.Runtime.Historical.BranchRuntime
import Zcash.Validation.Historical.Ironwood.LocalFinishProofs

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe

open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Validation.Historical.Ironwood
open Zcash.Validation.Historical.JoinSplitPlan
open BranchStagedIO

theorem withState_sproutAuthorizer {p state authorization base} (owned : JoinSplitProofAuthorizer p base) :
    JoinSplitProofAuthorizer p (withState state authorization base) := by
  intro scope rows calls ran
  cases enabled : state.enabled with
  | false => exact owned scope rows calls (by simpa [withState, enabled] using ran)
  | true =>
    obtain ⟨actual, _, _, _, authorized, _, _, sameInspect⟩ := withState_authorize_returned enabled ran
    intro result inspected
    exact owned scope rows actual authorized result (by simpa only [sameInspect] using inspected)

theorem withPedersenChecks_sproutAuthorizer {p mode profile localSprout selection base}
    (owned : JoinSplitProofAuthorizer p base) :
    JoinSplitProofAuthorizer p (withPedersenChecks mode profile localSprout selection base) := by
  intro scope rows e ran
  obtain ⟨calls, issued, _, inspected⟩ := withPedersenChecks_authorize_returned ran
  exact fun result success => owned scope rows calls issued result (inspected (.ok result) success)

/-- Proof ownership for the branch front door's optional Equihash gate
and local state production. -/
theorem worker_sproutAuthorizer {p base} (selected : p.sproutGroth16.mode ≠ .native)
    (issued : Returned (backend p) base) (equihash : Bool) :
    JoinSplitProofAuthorizer p
      (withState p.state p.receiptMode (if equihash then withEquihash base else base)) := by
  apply withState_sproutAuthorizer
  have owned := backend_sproutAuthorizer selected issued
  cases equihash
  · exact owned
  · exact withEquihash_sproutAuthorizer owned

theorem replayBackend_sproutAuthorizer {p realize base}
    (owned : JoinSplitProofAuthorizer p (realize base)) :
    JoinSplitProofAuthorizer p (replayBackend p realize base) := by
  intro scope rows calls ran
  exact owned scope (replayReceipts p rows) calls ran

theorem withState_phgrAuthorizer {p state authorization base} (owned : PhgrProofAuthorizer p base) :
    PhgrProofAuthorizer p (withState state authorization base) := by
  intro scope rows calls ran
  cases enabled : state.enabled with
  | false => exact owned scope rows calls (by simpa [withState, enabled] using ran)
  | true =>
    obtain ⟨actual, _, _, _, authorized, _, _, sameInspect⟩ := withState_authorize_returned enabled ran
    intro result inspected
    exact owned scope rows actual authorized result (by simpa only [sameInspect] using inspected)

theorem withPedersenChecks_phgrAuthorizer {p mode profile localSprout selection base}
    (owned : PhgrProofAuthorizer p base) :
    PhgrProofAuthorizer p (withPedersenChecks mode profile localSprout selection base) := by
  intro scope rows e ran
  obtain ⟨calls, issued, _, inspected⟩ := withPedersenChecks_authorize_returned ran
  exact fun result success => owned scope rows calls issued result (inspected (.ok result) success)

/-- The actual selected-state wrapper retains the locally checked proof,
including its contextual signature deployment gate. -/
theorem worker_phgrAuthorizer {p base} (selected : p.sproutPhgr.mode ≠ .native)
    (issued : Returned (backend p) base) (equihash : Bool) :
    PhgrProofAuthorizer p
      (withSelectedState p (if equihash then withEquihash base else base)) := by
  let gated := if equihash then withEquihash base else base
  have owns : PhgrProofAuthorizer p gated := by
    have owns := backend_phgrAuthorizer selected issued
    cases equihash
    · exact owns
    · exact fun scope rows calls ran => owns scope rows calls (withEquihash_authorize_returned ran)
  have state := withState_phgrAuthorizer (state := p.state) (authorization := p.receiptMode) owns
  intro scope rows e ran
  cases config : p.config.isNone with
  | true => exact state scope rows e (by simpa only [withSelectedState, config, ↓reduceIte] using ran)
  | false =>
    simp only [withSelectedState, config, Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨passed, _, authorized⟩ := transport_bind ran
    cases passed
    exact state scope rows e authorized

theorem replayBackend_phgrAuthorizer {p realize base}
    (owned : PhgrProofAuthorizer p (realize base)) :
    PhgrProofAuthorizer p (replayBackend p realize base) := by
  intro scope rows calls ran
  exact owned scope (replayReceipts p rows) calls ran

private theorem attemptWith_mixed_finished {p providers realize limit c x} {ok : Checked c x}
    (laws : StateIOExchanges p providers realize)
    (ran : Returned (attemptWith providers limit realize c x) (.ok ok)) :
    ∃ (b : Backend Transport) (scope : MixedBlockValidation.Prepared) (e : Exchanges Transport)
      (sprout : Option (MixedBlockValidation.SproutReady scope)),
      Returned (backend providers) b ∧
      Returns ((realize b).authorize scope x.receipts) e ∧
      MixedBlockValidation.PreparedSource p.sha p.blake c.active.state
        ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt scope ∧
      prepareBlock c.active.state scope.commitments.projection.block x.source.receivedAt = .ok scope.prepared ∧
      (providers.localSprout = true → (∃ ready, sprout = some ready) ∧ providers.script.check e.receipts = true) ∧
      MixedBlockValidation.finishFor providers.receiptMode p.blake p.sinsemilla p.pedersen
        scope e.receipts sprout = .ok ok.result ∧ Returns (e.inspect (.ok ok.result)) () := by
  have prepared {b scope} (issued : Returned (backend providers) b)
      (ready : Returns (prepareM (realize b) c x.source) (.ok scope)) :
      MixedBlockValidation.PreparedSource p.sha p.blake c.active.state
        ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt scope ∧
      prepareBlock c.active.state scope.commitments.projection.block x.source.receivedAt = .ok scope.prepared := by
    obtain ⟨sha, blake⟩ := laws.preparation b issued
    have prep := BranchStagedIO.prepare blake sha (realize b).job c.active.state
      ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt scope ready
    obtain ⟨_,planned,count,bound⟩ := preparation_resources (laws.resources x.source) prep
    exact ⟨MixedBlockValidation.prepareExactM_success_source p.sha p.blake _ _
      (Sha256.Batch.ideal_truthful _) (Blake2b256.Batch.ideal_truthful _) (realize b).job c.active.state
      planned count bound x.source.receivedAt scope prep, MixedBlockValidation.prepareExactM_success_preparation prep⟩
  have reached {scope} {sprout : Option (MixedBlockValidation.SproutReady scope)}
      (made : (if providers.localSprout then some <$> MixedBlockValidation.prepareSprout scope else .ok none) = .ok sprout)
      (selected : providers.localSprout = true) : ∃ ready, sprout = some ready := by
    cases found : MixedBlockValidation.prepareSprout scope with
    | error err => simp [selected, found, Functor.map, Except.map] at made
    | ok ready => exact ⟨ready, by simpa [selected, found, Functor.map, Except.map] using made.symm⟩
  have historyTruth : ∀ call q r, historyExchange p.blake call q = .ok r → Blake2b256.Batch.Truthful p.blake [q] r := by
    intro call q r eq
    cases Except.ok.inj eq
    exact Blake2b256.Batch.ideal_truthful _ _
  by_cases localProofs : (providers.actionMode != .native || providers.localSapling.isSome) = true
  · obtain ⟨b, issued, checked⟩ := attemptWith_selectedLocal_returned localProofs ran
    obtain ⟨scope, e, sprout, _, out, ready, made, _, authorized, script, finished, inspected, same, _, _⟩ :=
      validateLocalProofsM_returned checked
    obtain ⟨source, binding⟩ := prepared issued ready
    obtain ⟨hash, history, note, sapling⟩ := laws.completion b issued scope x.receipts e authorized
    have staged := BranchStagedIO.finishLocalProofs hash history note sapling providers.checkAction
      providers.actionMode providers.localSapling (realize b).job e.noteJob scope e.receipts sprout out finished
    have pureDone := finishLocalProofsM_success_truthful (Blake2b256.Batch.ideal p.blake)
      (Blake2b256.Batch.ideal_truthful _) (historyExchange p.blake) historyTruth _ (noteIdealTruth p.sinsemilla)
      _ (saplingIdealTruth p.pedersen) staged
    exact ⟨b, scope, e, sprout, issued, authorized, source, binding,
      fun selected => ⟨reached made selected, script⟩, same ▸ (finishLocalProofs_success pureDone).1, same ▸ inspected⟩
  · have native : providers.actionMode = .native := by
      cases m : providers.actionMode with
      | native => rfl
      | localOnly | compare | fullLocal => exact False.elim (localProofs (by rw [m]; rfl))
    have saplingMode : providers.localSapling = none := by
      cases m : providers.localSapling with
      | none => rfl
      | some keys => exact False.elim (localProofs (by rw [native, m]; rfl))
    obtain ⟨b, issued, checked⟩ := attemptWith_nativeState_returned native saplingMode ran
    obtain ⟨scope, e, sprout, ready, made, authorized, script, finished, inspected⟩ := nativeStateChecker_steps checked
    obtain ⟨source, binding⟩ := prepared issued ready
    obtain ⟨hash, history, note, sapling⟩ := laws.completion b issued scope x.receipts e authorized
    have staged := BranchStagedIO.finishFor hash history note sapling .native (realize b).job e.noteJob
      scope e.receipts sprout ok.result finished
    have done := MixedBlockValidation.finishForM_success_truthful .native p.blake
      (Blake2b256.Batch.ideal p.blake) (Blake2b256.Batch.ideal_truthful _) (historyExchange p.blake) historyTruth
      _ (noteIdealTruth p.sinsemilla) _ (saplingIdealTruth p.pedersen) _ _ _ _ _ staged
    have schedule : providers.receiptMode = .native := by rw [Providers.receiptMode, native, saplingMode]; rfl
    exact ⟨b, scope, e, sprout, issued, authorized, source, binding,
      fun selected => ⟨reached made selected, script selected⟩, schedule.symm ▸ done, inspected⟩

/-- Read the actual installed source over the original returned child. Local
Sprout trees are independent of whether the proof and signature are local. -/
theorem attemptWith_sproutSource {p providers realize limit c x} {ok : Checked c x}
    (laws : StateIOExchanges p providers realize) (trees : providers.localSprout = true)
    (ran : Returned (attemptWith providers limit realize c x) (.ok ok)) :
    (let edge := recorded ok
     MixedBlockValidation.SproutAcceptedSource p.sha p.blake edge.before
       ⟨edge.source.raw, 0, edge.source.raw.size⟩ edge.source.receivedAt edge.result ∧
       providers.script.check edge.result.receipts = true) := by
  obtain ⟨_, scope, e, sprout, _, _, source, prepared, reached, done, _⟩ := attemptWith_mixed_finished laws ran
  obtain ⟨⟨ready, rfl⟩, script⟩ := reached trees
  obtain ⟨_, _, _, receipts, _, _, _, _⟩ := MixedBlockValidation.finishFor_success_steps
    providers.receiptMode p.blake scope e.receipts ok.result done
  exact ⟨MixedBlockValidation.finishFor_sprout_source source prepared done, receipts ▸ script⟩

/-- Read the actual proof check from the authorizer that delivered the
installed edge. Primitive reply laws bind the other operations; there is no
native Sprout proof meaning in these assumptions. -/
theorem attemptWith_groth16_installed {p providers realize limit c x} {ok : Checked c x}
    (laws : StateIOExchanges p providers realize)
    (owns : ∀ b, Returned (backend providers) b → JoinSplitProofAuthorizer providers (realize b))
    (ran : Returned (attemptWith providers limit realize c x) (.ok ok)) :
    LocalSproutGroth16 p (recorded ok) := by
  obtain ⟨b, scope, e, _, issued, authorized, source, _, _, done, inspected⟩ := attemptWith_mixed_finished laws ran
  obtain ⟨_, _, bound, _, _, _, _, _⟩ := MixedBlockValidation.finishFor_success_steps
    providers.receiptMode p.blake scope e.receipts ok.result done
  have checked := (owns b issued scope x.receipts e authorized ok.result inspected).2
  exact ⟨bound.symm ▸ source, bound.symm ▸ checked⟩

/-- The locally checked PHGR equation for the issued edge. External proof
truth is not among the preparation/completion laws or authorizer premises. -/
theorem attemptWith_phgr_installed {p providers realize limit c x} {ok : Checked c x}
    (laws : StateIOExchanges p providers realize)
    (owns : ∀ b, Returned (backend providers) b → PhgrProofAuthorizer providers (realize b))
    (ran : Returned (attemptWith providers limit realize c x) (.ok ok)) :
    LocalSproutPhgr p (recorded ok) := by
  obtain ⟨b, scope, e, _, issued, authorized, source, _, _, done, inspected⟩ := attemptWith_mixed_finished laws ran
  obtain ⟨_, _, bound, _, _, _, _, _⟩ := MixedBlockValidation.finishFor_success_steps
    providers.receiptMode p.blake scope e.receipts ok.result done
  have checked := (owns b issued scope x.receipts e authorized ok.result inspected).2
  exact ⟨bound.symm ▸ source, bound.symm ▸ checked⟩

theorem attemptWith_joinsplitAuthorization {p providers realize deployment limit c x} {ok : Checked c x}
    (laws : StateIOExchanges p providers realize)
    (owns : ∀ b, Returned (backend providers) b → JoinSplitSignatureAuthorizer deployment (realize b))
    (ran : Returned (attemptWith providers limit realize c x) (.ok ok)) :
    MixedBlockValidation.LocalJoinSplitAuthorization deployment p.blake (recorded ok).result := by
  obtain ⟨b, scope, e, _, issued, authorized, _, _, _, done, _⟩ := attemptWith_mixed_finished laws ran
  obtain ⟨_, _, bound, receipts, _, _, _, _⟩ := MixedBlockValidation.finishFor_success_steps
    providers.receiptMode p.blake scope e.receipts ok.result done
  intro row member observation observed
  have localChecked := owns b issued scope x.receipts e authorized row (receipts ▸ member) observation observed
  simpa only [recorded, MixedBlockValidation.Accepted.prepared, bound] using localChecked

/-- Read the freshly checked chronological suffix of successful retained
publication, not the earlier contender's proof observations. -/
theorem publishRetained_groth16 {p providers realize limit book key result}
    (laws : StateIOExchanges p providers (replayBackend providers realize))
    (owns : ∀ b, Returned (backend providers) b → JoinSplitProofAuthorizer providers (realize b))
    (ran : Returned (publishRetained providers limit realize book key) result)
    (success : result.status = .published) :
    ∃ tip base fresh, nominate book = .ok tip ∧ key = ticket book tip ∧ Matches result.book.current.active tip.path ∧
      rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
      Suffix base fresh result.book.current.active ∧ fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
      (∀ edge ∈ fresh, LocalSproutGroth16 p edge) ∧ result.progress = (replacement book tip).length :=
  publishM_returned (fun _ _ _ done => attemptWith_groth16_installed laws
    (fun b issued => replayBackend_sproutAuthorizer (owns b issued)) done) (publishRetained_returned.mp ran) success

/-- A successful replacement has fresh local PHGR equations for its actual
chronological suffix, after replay reconstructs the residual external
inventory. It cannot inherit a contender's former local positive. -/
theorem publishRetained_phgr {p providers realize limit book key result}
    (laws : StateIOExchanges p providers (replayBackend providers realize))
    (owns : ∀ b, Returned (backend providers) b → PhgrProofAuthorizer providers (realize b))
    (ran : Returned (publishRetained providers limit realize book key) result)
    (success : result.status = .published) :
    ∃ tip base fresh, nominate book = .ok tip ∧ key = ticket book tip ∧ Matches result.book.current.active tip.path ∧
      rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
      Suffix base fresh result.book.current.active ∧ fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
      (∀ edge ∈ fresh, LocalSproutPhgr p edge) ∧ result.progress = (replacement book tip).length :=
  publishM_returned (fun _ _ _ done => attemptWith_phgr_installed laws
    (fun b issued => replayBackend_phgrAuthorizer (owns b issued)) done) (publishRetained_returned.mp ran) success

/-- The selected local tree history and its script check also come from the
returned suffix, including when Sapling or Action slots were local. -/
theorem publishRetained_sproutSource {p providers realize limit book key result}
    (laws : StateIOExchanges p providers (replayBackend providers realize)) (trees : providers.localSprout = true)
    (ran : Returned (publishRetained providers limit realize book key) result)
    (success : result.status = .published) :
    ∃ tip base fresh, nominate book = .ok tip ∧ key = ticket book tip ∧ Matches result.book.current.active tip.path ∧
      rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
      Suffix base fresh result.book.current.active ∧ fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
      (∀ edge ∈ fresh, MixedBlockValidation.SproutAcceptedSource p.sha p.blake edge.before
        ⟨edge.source.raw, 0, edge.source.raw.size⟩ edge.source.receivedAt edge.result ∧
        providers.script.check edge.result.receipts = true) ∧ result.progress = (replacement book tip).length :=
  publishM_returned (fun _ _ _ done => attemptWith_sproutSource laws trees done) (publishRetained_returned.mp ran) success

end Zcash.Runtime.Historical.BranchProbe
