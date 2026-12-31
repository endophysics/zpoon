-- Legacy header for the upstream Action proof port used by the joint route.
import Zcash.Runtime.Historical.BranchState
import Zcash.Runtime.Historical.LocalAcceptanceIO
import Zcash.Runtime.Historical.RetainedReplay
import Zcash.Chain.Historical.LocalState

namespace Zcash.Runtime.Historical.BranchProbe

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open Zcash.Validation.Historical.Ironwood Zcash.Primitives BranchStagedIO

/-- The selected authorizer's real residual result is woven into the already
computed state schedule. Neither the authorizer nor an observer supplies
any covered row. -/
theorem withState_authorize_returned {state authorization base scope rows exchanges}
    (enabled : state.enabled = true)
    (ran : Returns ((withState state authorization base).authorize scope rows) exchanges) :
    ∃ (calls : Exchanges Transport) (produced : LocalState.Produced ⟨state, authorization, scope⟩)
      (packet : LocalState.Materialized ⟨state, authorization, scope⟩),
      (LocalState.Plan.produce ⟨state, authorization, scope⟩) = .ok produced ∧
      Returns (base.authorize scope rows) calls ∧
      (LocalState.Plan.materialize ⟨state, authorization, scope⟩ produced calls.receipts) = .ok packet ∧
      exchanges.receipts = packet.receipts := by
  simp only [withState, enabled, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ran
  obtain ⟨produced, production, rerun⟩ := transport_bind ran
  obtain ⟨calls, replied, rerun⟩ := transport_bind rerun
  obtain ⟨packet, woven, rerun⟩ := transport_bind rerun
  have checked {ε α : Type} {step : Except ε α} {map : ε → Failure} {out : α}
      (ran : Returns (ExceptT.mk (pure (step.mapError map)) : Transport α) out) : step = .ok out := by
    obtain ⟨s,t,ran⟩ := ran
    have ok : step.mapError map = .ok out := (EST.Out.ok.inj ran).1
    cases step with
    | error => cases ok
    | ok x => exact congrArg Except.ok (Except.ok.inj ok)
  refine ⟨calls, produced, packet, checked production, replied, checked woven, ?_⟩
  cases selected : state.trees <;> simp only [selected, ↓reduceIte] at rerun <;>
    exact (congrArg (Exchanges.receipts (m := Transport)) (pure_returns rerun)).symm

/-- Implication derived from running the production wrapper. This contract
is stable under replay input filtering, since `rows` are input only to the
residual authorizer. -/
def StateAuthorizer (state : LocalState.Mode) (authorization : MixedBlockValidation.ReceiptMode)
    (b : Backend Transport) : Prop :=
  ∀ scope rows calls, Returns (b.authorize scope rows) calls →
    ∃ (produced : LocalState.Produced ⟨state, authorization, scope⟩)
      (packet : LocalState.Materialized ⟨state, authorization, scope⟩)
      (residual : List Zcash.Primitives.Historical.Receipt),
      (LocalState.Plan.produce ⟨state, authorization, scope⟩) = .ok produced ∧
      (LocalState.Plan.materialize ⟨state, authorization, scope⟩ produced residual) = .ok packet ∧
      calls.receipts = packet.receipts

theorem withState_authorizer {state authorization base} (enabled : state.enabled = true) :
    StateAuthorizer state authorization (withState state authorization base) := by
  intro scope rows calls ran
  obtain ⟨replied, produced, packet, made, _, woven, receipts⟩ := withState_authorize_returned enabled ran
  exact ⟨produced, packet, replied.receipts, made, woven, receipts⟩

theorem replayBackend_state_authorizer {providers realize b authorization}
    (proof : StateAuthorizer providers.state authorization (realize b)) :
    StateAuthorizer providers.state authorization (replayBackend providers realize b) := by
  intro scope rows calls ran
  unfold replayBackend at ran
  split at ran
  next option =>
    split at ran <;> exact proof _ _ _ ran
  next option =>
    split at ran <;> exact proof _ _ _ ran

/-- A returned worker block can retain both the ordinary authorization
certificate and the state-operation certificate on the same installed edge. -/
theorem attemptWith_state_local {p providers realize sproutMode mode limit c x} {ok : Checked c x}
    (laws : LocalIOExchanges p providers realize mode)
    (ownsState : ∀ b, StateAuthorizer providers.state (mode.receiptMode providers.localSapling.isSome) (realize b))
    (selectSprout : providers.state.trees = true → sproutMode = true)
    (ran : Returned (attemptWith providers limit realize sproutMode (standaloneAction mode) c x) (.ok ok)) :
    LocalProofObserved p LocalDecision.check mode providers.localSapling (recorded ok) ∧
      LocalStateObserved p providers.state (mode.receiptMode providers.localSapling.isSome) (recorded ok) := by
  obtain ⟨b,issued,checked⟩ := attemptWith_local_returned (mode := mode) (check := LocalDecision.check) ran
  obtain ⟨scope, e, sprout, _, out, ready, sprouted, _, authorized, _, finished, _, same, _, _⟩ :=
    validateLocalProofsM_returned checked
  obtain ⟨produced, packet, residual, producedOK, packetOK, compatibility⟩ :=
    ownsState b scope x.receipts e authorized
  obtain ⟨sha, blake⟩ := laws.preparation b issued
  obtain ⟨hash, history, note, sapling⟩ := laws.completion b issued scope x.receipts e authorized
  have prep := BranchStagedIO.prepare blake sha (realize b).job c.active.state
    ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt scope ready
  obtain ⟨_,planned,count,bound⟩ := preparation_resources (laws.resources x.source) prep
  have staged := BranchStagedIO.finishLocalProofs hash history note sapling LocalDecision.check mode providers.localSapling
    (realize b).job e.noteJob scope e.receipts sprout out finished
  have historyTruth : ∀ call q r, historyExchange p.blake call q = .ok r → Blake2b256.Batch.Truthful p.blake [q] r := by
    intro call q r eq
    cases Except.ok.inj eq
    exact Blake2b256.Batch.ideal_truthful _ _
  have pureDone := finishLocalProofsM_success_truthful (Blake2b256.Batch.ideal p.blake)
    (Blake2b256.Batch.ideal_truthful _) (historyExchange p.blake) historyTruth _ (noteIdealTruth p.sinsemilla)
    _ (saplingIdealTruth p.pedersen) staged
  have source := MixedBlockValidation.prepareExactM_success_source p.sha p.blake _ _
    (Sha256.Batch.ideal_truthful _) (Blake2b256.Batch.ideal_truthful _) (realize b).job c.active.state
    planned count bound x.source.receivedAt scope prep
  have binding := MixedBlockValidation.prepareExactM_success_preparation prep
  have completed := finishLocalProofs_completed source binding pureDone
  have usingRows := (finishLocalProofs_success pureDone).1
  rw [compatibility, same] at usingRows
  refine ⟨⟨out,same,completed⟩, scope, packet, source, binding, ?_, sprout, usingRows⟩
  exact LocalState.install_of_finish producedOK packetOK (fun _ found =>
    LocalState.Plan.sproutBinding producedOK selectSprout sprouted found) usingRows

/-- State operations can be local even when all proof and signature roles
use the native authorization schedule. The remaining transport laws speak
only about the staged primitive replies actually used. -/
structure NativeStateExchanges (p : Interpreters) (providers : Providers)
    (realize : Backend Transport → Backend Transport) : Prop where
  saplingMode : providers.localSapling = none
  resources : ∀ (input : Input) plan,
    MixedBlockCommitments.Staged.preflight ⟨input.raw, 0, input.raw.size⟩ = .ok plan →
      MixedBlockCommitments.Staged.ResourceBound plan
  preparation : ∀ b, Returned (backend providers .native) b →
    ShaReplies p.sha (realize b).sha ∧ BlakeReplies p.blake (realize b).blake
  completion : ∀ b, Returned (backend providers .native) b → ∀ scope receipts e,
    Returns ((realize b).authorize scope receipts) e →
      BlakeReplies p.blake e.blake ∧ HistoryReplies p.blake e.history ∧
      NoteReplies p.sinsemilla e.note ∧ SaplingReplies p.pedersen e.sapling

private def nativeStateChecker (p : Providers) (sprout : Bool) (b : Backend Transport) : Checker Transport :=
  if sprout then validateSproutM b p.script
  else if p.script.enabled then validateScriptsM b p.script else validateM b

private def withoutActionChecker (p : Providers) (sprout : Bool) (b : Backend Transport) : Checker Transport :=
  match p.localSapling with
  | some keys => validateLocalM keys b p.script sprout
  | none => nativeStateChecker p sprout b

private theorem attemptWith_withoutAction_returned {providers realize sprout limit c x} {ok : Checked c x}
    (ran : Returned (attemptWith providers limit realize sprout none c x) (.ok ok)) :
    ∃ b, Returned (backend providers .native) b ∧
      Returns (withoutActionChecker providers sprout (realize b) c x) (.ok ok) := by
  obtain ⟨s,t,ran⟩ := ran
  unfold attemptWith at ran
  by_cases blocked : c.generation ≥ limit
  · simp only [blocked, ↓reduceIte] at ran
    cases ran
  · simp only [blocked, ↓reduceIte] at ran
    obtain ⟨ret,_,ran,done⟩ := returned_bind ran
    have eq : ret = .error (.ok ok) ∨ ret = .ok (.ok ok) := by
      cases ret <;> cases (EST.Out.ok.inj done).1 <;> simp
    change EST.tryCatch _ _ s = _ at ran
    unfold EST.tryCatch at ran
    split at ran
    · rename_i result w entered
      cases ran
      obtain ⟨b,u,host,after⟩ := returned_bind entered
      obtain ⟨out,v,validate,done⟩ := returned_bind after
      cases out with
      | error => cases (EST.Out.ok.inj done).1; simp at eq
      | ok result =>
        cases result with
        | error => cases (EST.Out.ok.inj done).1; simp at eq
        | ok accepted =>
          obtain ⟨⟨⟩,_,_,afterReport⟩ := returned_bind done
          have same : .error (.ok accepted) = ret := (EST.Out.ok.inj afterReport).1
          rcases eq with eq | eq
          · cases Except.ok.inj (Except.error.inj (same.trans eq))
            exact ⟨b,⟨s,u,host⟩,⟨u,v,validate⟩⟩
          · cases same.trans eq
    · obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
      obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
      obtain ⟨⟨⟩,_,_,ran⟩ := returned_bind ran
      cases (EST.Out.ok.inj ran).1
      simp at eq

private theorem attemptWith_nativeState_returned {p providers realize sprout limit c x} {ok : Checked c x}
    (laws : NativeStateExchanges p providers realize)
    (ran : Returned (attemptWith providers limit realize sprout none c x) (.ok ok)) :
    ∃ b, Returned (backend providers .native) b ∧
      Returns (nativeStateChecker providers sprout (realize b) c x) (.ok ok) := by
  obtain ⟨b, issued, checked⟩ := attemptWith_withoutAction_returned ran
  exact ⟨b, issued, by simpa only [withoutActionChecker, laws.saplingMode] using checked⟩

private theorem saplingStateChecker_steps {keys b script sproutMode c x} {ok : Checked c x}
    (checked : Returns (validateLocalM keys b script sproutMode c x) (.ok ok)) :
    ∃ (scope : MixedBlockValidation.Prepared) (e : Exchanges Transport)
      (sprout : Option (MixedBlockValidation.SproutReady scope)) (out : SaplingGroth16.LocalAccepted keys),
      Returns (prepareM b c x.source) (.ok scope) ∧
      (if sproutMode then some <$> MixedBlockValidation.prepareSprout scope else .ok none) = .ok sprout ∧
      Returns (b.authorize scope x.receipts) e ∧
      Returns (SaplingGroth16.finishLocalM keys e.blake e.history e.note e.sapling
        b.job e.noteJob scope e.receipts sprout) (.ok out) ∧ out.result = ok.result := by
  unfold validateLocalM at checked
  obtain ⟨ready, prepared, checked⟩ := transport_bind checked
  cases ready with
  | error => cases pure_returns checked
  | ok scope =>
    dsimp only at checked
    split at checked
    · cases pure_returns checked
    · rename_i sprout sprouted
      obtain ⟨e, auth, checked⟩ := transport_bind checked
      by_cases admitted : script.check e.receipts = true
      · simp only [admitted, ↓reduceIte] at checked
        obtain ⟨result, finished, checked⟩ := transport_bind checked
        cases result with
        | error err =>
          cases err with
          | authorization => cases pure_returns checked
          | validation =>
            obtain ⟨⟨⟩, _, checked⟩ := transport_bind checked
            cases pure_returns checked
        | ok out =>
          obtain ⟨⟨⟩, _, checked⟩ := transport_bind checked
          cases Except.ok.inj (pure_returns checked)
          exact ⟨scope, e, sprout, out, prepared, sprouted, auth, finished, rfl⟩
      · simp only [admitted] at checked
        cases pure_returns checked

/-- State installation with locally checked Sapling and the unchanged native
Action receipt schedule. The checked inventory is indexed by the installed
preparation, not the contender's earlier observation. -/
def SaplingStateObserved (p : Interpreters) (state : LocalState.Mode)
    (keys : SaplingGroth16.Keys) (edge : Edge) : Prop :=
  LocalStateObserved p state .localOnly edge ∧
    ∃ inventory, SaplingGroth16.checkLocal keys edge.result.checked.scope = .ok inventory

theorem attemptWith_state_sapling {p providers realize keys sproutMode limit c x} {ok : Checked c x}
    (selected : providers.localSapling = some keys)
    (laws : LocalIOExchanges p providers realize .native)
    (ownsState : ∀ b, StateAuthorizer providers.state .localOnly (realize b))
    (selectSprout : providers.state.trees = true → sproutMode = true)
    (ran : Returned (attemptWith providers limit realize sproutMode none c x) (.ok ok)) :
    SaplingStateObserved p providers.state keys (recorded ok) := by
  obtain ⟨b, issued, checked⟩ := attemptWith_withoutAction_returned ran
  have ranSapling : Returns (validateLocalM keys (realize b) providers.script sproutMode c x) (.ok ok) := by
    simpa only [withoutActionChecker, selected] using checked
  obtain ⟨scope, e, sprout, out, ready, sprouted, authorized, finished, same⟩ :=
    saplingStateChecker_steps ranSapling
  obtain ⟨produced, packet, residual, producedOK, packetOK, compatibility⟩ :=
    ownsState b scope x.receipts e authorized
  obtain ⟨sha, blake⟩ := laws.preparation b issued
  obtain ⟨hash, history, note, sapling⟩ := laws.completion b issued scope x.receipts e authorized
  have prep := BranchStagedIO.prepare blake sha (realize b).job c.active.state
    ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt scope ready
  obtain ⟨_, planned, count, bound⟩ := preparation_resources (laws.resources x.source) prep
  have source := MixedBlockValidation.prepareExactM_success_source p.sha p.blake _ _
    (Sha256.Batch.ideal_truthful _) (Blake2b256.Batch.ideal_truthful _) (realize b).job c.active.state
    planned count bound x.source.receivedAt scope prep
  have binding := MixedBlockValidation.prepareExactM_success_preparation prep
  obtain ⟨usingRows, checkedSapling⟩ := BranchStagedIO.finishSapling hash history note sapling finished
  rw [compatibility, same] at usingRows
  refine ⟨⟨scope, packet, source, binding, ?_, sprout, usingRows⟩, ?_⟩
  · exact LocalState.install_of_finish producedOK packetOK (fun _ found =>
      LocalState.Plan.sproutBinding producedOK selectSprout sprouted found) usingRows
  · change ∃ inventory, SaplingGroth16.checkLocal keys ok.result.checked.scope = .ok inventory
    rw [← same]
    exact ⟨out.authorization, checkedSapling⟩

private theorem nativeStateChecker_steps {providers sproutMode b c x} {ok : Checked c x}
    (checked : Returns (nativeStateChecker providers sproutMode b c x) (.ok ok)) :
    ∃ (scope : MixedBlockValidation.Prepared) (e : Exchanges Transport)
      (sprout : Option (MixedBlockValidation.SproutReady scope)),
      Returns (prepareM b c x.source) (.ok scope) ∧
      (if sproutMode then some <$> MixedBlockValidation.prepareSprout scope else .ok none) = .ok sprout ∧
      Returns (b.authorize scope x.receipts) e ∧
      Returns (MixedBlockValidation.finishForM .native e.blake e.history e.note e.sapling
        b.job e.noteJob scope e.receipts sprout) (.ok ok.result) := by
  unfold nativeStateChecker at checked
  cases sproutMode with
  | true =>
    simp only [↓reduceIte, validateSproutM] at checked
    obtain ⟨candidate, staged, checked⟩ := transport_bind checked
    cases candidate with
    | error err => cases pure_returns checked
    | ok scope =>
      cases ready : MixedBlockValidation.prepareSprout scope with
      | error err =>
        simp only [ready] at checked
        cases pure_returns checked
      | ok sprout =>
        simp only [ready] at checked
        obtain ⟨e, auth, checked⟩ := transport_bind checked
        by_cases allowed : providers.script.check e.receipts = true
        · simp only [allowed, ↓reduceIte] at checked
          obtain ⟨result, finished, checked⟩ := transport_bind checked
          obtain ⟨⟨⟩, _, checked⟩ := transport_bind checked
          cases result with
          | error err => cases pure_returns checked
          | ok accepted =>
            have exactResult : accepted = ok.result := congrArg Checked.result (Except.ok.inj (pure_returns checked))
            rw [exactResult] at finished
            unfold MixedBlockValidation.finishSproutM at finished
            split at finished
            · cases pure_returns finished
            · exact ⟨scope, e, some sprout, staged, by simp [ready], auth, finished⟩
        · simp only [allowed] at checked
          cases pure_returns checked
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at checked
    have invoke :
        ∃ scope e, Returns (prepareM b c x.source) (.ok scope) ∧
          Returns (b.authorize scope x.receipts) e ∧
          Returns (MixedBlockValidation.finishM e.blake e.history e.note e.sapling
            b.job e.noteJob scope e.receipts) (.ok ok.result) := by
      cases script : providers.script.enabled <;>
        simp only [script, Bool.false_eq_true, ↓reduceIte, validateScriptsM, validateM] at checked <;>
        obtain ⟨prep, staged, checked⟩ := transport_bind checked <;>
        cases prep with
        | error err => cases pure_returns checked
        | ok scope =>
          obtain ⟨e, auth, checked⟩ := transport_bind checked
          first
          | have step := transport_bind checked
            clear step
          | by_cases allowed : providers.script.check e.receipts = true <;>
              simp only [allowed, ↓reduceIte] at checked
            case neg => cases pure_returns checked
          obtain ⟨result, finished, checked⟩ := transport_bind checked
          obtain ⟨⟨⟩, _, checked⟩ := transport_bind checked
          cases result with
          | error err => cases pure_returns checked
          | ok accepted =>
            have exactResult : accepted = ok.result := congrArg Checked.result (Except.ok.inj (pure_returns checked))
            exact ⟨scope, e, staged, auth, exactResult ▸ finished⟩
    obtain ⟨scope, e, staged, auth, finished⟩ := invoke
    exact ⟨scope, e, none, staged, rfl, auth, finished⟩

/-- The state-only retained worker has the same source and local-operation
guarantees with native authorization, including pre-Orchard histories. -/
theorem attemptWith_state_native {p providers realize sproutMode limit c x} {ok : Checked c x}
    (laws : NativeStateExchanges p providers realize)
    (ownsState : ∀ b, StateAuthorizer providers.state .native (realize b))
    (selectSprout : providers.state.trees = true → sproutMode = true)
    (ran : Returned (attemptWith providers limit realize sproutMode none c x) (.ok ok)) :
    LocalStateObserved p providers.state .native (recorded ok) := by
  obtain ⟨b, issued, checked⟩ := attemptWith_nativeState_returned laws ran
  obtain ⟨scope, e, sprout, ready, sprouted, authorized, finished⟩ := nativeStateChecker_steps checked
  obtain ⟨produced, packet, residual, producedOK, packetOK, compatibility⟩ :=
    ownsState b scope x.receipts e authorized
  obtain ⟨sha, blake⟩ := laws.preparation b issued
  obtain ⟨hash, history, note, sapling⟩ := laws.completion b issued scope x.receipts e authorized
  have prep := BranchStagedIO.prepare blake sha (realize b).job c.active.state
    ⟨x.source.raw, 0, x.source.raw.size⟩ x.source.receivedAt scope ready
  obtain ⟨_,planned,count,bound⟩ := preparation_resources (laws.resources x.source) prep
  have source := MixedBlockValidation.prepareExactM_success_source p.sha p.blake _ _
    (Sha256.Batch.ideal_truthful _) (Blake2b256.Batch.ideal_truthful _) (realize b).job c.active.state
    planned count bound x.source.receivedAt scope prep
  have binding := MixedBlockValidation.prepareExactM_success_preparation prep
  have staged := BranchStagedIO.finishFor hash history note sapling .native (realize b).job e.noteJob
    scope e.receipts sprout ok.result finished
  have historyTruth : ∀ call q r, historyExchange p.blake call q = .ok r → Blake2b256.Batch.Truthful p.blake [q] r := by
    intro call q r eq
    cases Except.ok.inj eq
    exact Blake2b256.Batch.ideal_truthful _ _
  have usingRows := MixedBlockValidation.finishForM_success_truthful .native p.blake
    (Blake2b256.Batch.ideal p.blake) (Blake2b256.Batch.ideal_truthful _) (historyExchange p.blake) historyTruth
    _ (noteIdealTruth p.sinsemilla) _ (saplingIdealTruth p.pedersen) _ _ _ _ _ staged
  rw [compatibility] at usingRows
  exact ⟨scope, packet, source, binding, LocalState.install_of_finish producedOK packetOK
    (fun _ found => LocalState.Plan.sproutBinding producedOK selectSprout sprouted found) usingRows,
    sprout, usingRows⟩

end Zcash.Runtime.Historical.BranchProbe

namespace Zcash.Chain.Historical.Selection

open Branch Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Runtime.Historical.BranchProbe

private theorem publishStateReplay {providers realize sprout actions limit book key result} {observed : Edge → Prop}
    (checked : ∀ c x (ok : Checked c x),
      Returned (attemptWith providers limit (replayBackend providers realize) sprout actions c x) (.ok ok) →
        observed (recorded ok))
    (contenders : ∀ tip ∈ eligible book, SourceTotal tip.path (score tip))
    (ran : Returned (publishRetained providers limit realize sprout actions book key) result)
    (success : result.status = .published) :
    ∃ tip base fresh, key = ticket book tip ∧ Greatest book.tips book.limits book.current.active tip ∧
      Matches result.book.current.active tip.path ∧
      rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
      Suffix base fresh result.book.current.active ∧ fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
      result.progress = (replacement book tip).length ∧ ∀ edge ∈ fresh, observed edge := by
  obtain ⟨tip, base, fresh, picked, owned, agrees, cut, suffix, sources, seen, progress⟩ :=
    publishM_returned (observed := observed) checked (publishRetained_returned.mp ran) success
  have best := choose_best (work := score) (rank := Tip.rank) (xs := eligible book) (nomination picked).1
  obtain ⟨member, allowed⟩ := eligible_iff.mp best.1
  have greatest : Greatest book.tips book.limits book.current.active tip := by
    refine ⟨member, allowed, score tip, contenders tip best.1, ?_⟩
    intro u known policy w total
    have allowed := eligible_iff.mpr ⟨known, policy⟩
    rw [total_unique total (contenders u allowed)]
    exact best.2 u allowed
  exact ⟨tip, base, fresh, owned, greatest, agrees, cut, suffix, sources, progress, seen⟩

/-- The selected replay checks every replacement edge anew, from the exact
retained common ancestor. The proof inventories and state operations belong
to the same installed edges, not to an earlier stored contender. -/
theorem publishRetained_state_local_of_authorizer {p providers realize sproutMode mode limit book key result}
    (ownsState : ∀ b, StateAuthorizer providers.state (mode.receiptMode providers.localSapling.isSome) (realize b))
    (sprout : providers.state.trees = true → sproutMode = true)
    (laws : LocalIOExchanges p providers (replayBackend providers realize) mode)
    (before : RetainedProofs p LocalDecision.check mode providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book, RetainedProofs p LocalDecision.check mode providers.localSapling tip.path)
    (ran : Returned (publishRetained providers limit realize sproutMode (standaloneAction mode) book key) result)
    (success : result.status = .published) :
    RetainedProofs p LocalDecision.check mode providers.localSapling result.book.current.active ∧
      ∃ tip base fresh, key = ticket book tip ∧ Greatest book.tips book.limits book.current.active tip ∧
        Matches result.book.current.active tip.path ∧
        rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
        Suffix base fresh result.book.current.active ∧ fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
        result.progress = (replacement book tip).length ∧
        ∀ edge ∈ fresh, LocalProofObserved p LocalDecision.check mode providers.localSapling edge ∧
          LocalStateObserved p providers.state (mode.receiptMode providers.localSapling.isSome) edge := by
  obtain ⟨tip,base,fresh,owned,greatest,agrees,cut,suffix,sources,progress,seen⟩ :=
    publishStateReplay (observed := fun edge =>
      LocalProofObserved p LocalDecision.check mode providers.localSapling edge ∧
        LocalStateObserved p providers.state (mode.receiptMode providers.localSapling.isSome) edge)
      (fun _ _ _ done => attemptWith_state_local laws
        (fun b => replayBackend_state_authorizer (ownsState b)) sprout done)
      (fun tip member => (contenders tip member).work) ran success
  exact ⟨suffix.localProofs (before.rewind cut) (fun edge mem => (seen edge mem).1),
    tip,base,fresh,owned,greatest,agrees,cut,suffix,sources,progress,seen⟩

/-- Specialization to the plain branch worker, with no post-state decorator. -/
theorem publishRetained_state_local {p providers realize sproutMode mode limit book key result}
    (enabled : providers.state.enabled = true)
    (sprout : providers.state.trees = true → sproutMode = true)
    (laws : LocalIOExchanges p providers
      (replayBackend providers (withState providers.state (mode.receiptMode providers.localSapling.isSome) ∘ realize)) mode)
    (before : RetainedProofs p LocalDecision.check mode providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book, RetainedProofs p LocalDecision.check mode providers.localSapling tip.path)
    (ran : Returned (publishRetained providers limit
      (withState providers.state (mode.receiptMode providers.localSapling.isSome) ∘ realize)
      sproutMode (standaloneAction mode) book key) result)
    (success : result.status = .published) :
    RetainedProofs p LocalDecision.check mode providers.localSapling result.book.current.active ∧
      ∃ tip base fresh, key = ticket book tip ∧ Greatest book.tips book.limits book.current.active tip ∧
        Matches result.book.current.active tip.path ∧
        rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
        Suffix base fresh result.book.current.active ∧ fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
        result.progress = (replacement book tip).length ∧
        ∀ edge ∈ fresh, LocalProofObserved p LocalDecision.check mode providers.localSapling edge ∧
          LocalStateObserved p providers.state (mode.receiptMode providers.localSapling.isSome) edge :=
  publishRetained_state_local_of_authorizer (fun _ => withState_authorizer enabled)
    sprout laws before contenders ran success

/-- Independent state selection also applies to the native-authorization
branch route. Rewind restores the certified parent and every replacement
operation is derived against that parent's actual successor state. -/
theorem publishRetained_state_native_of_authorizer {p providers realize sproutMode limit book key result}
    (ownsState : ∀ b, StateAuthorizer providers.state .native (realize b))
    (sprout : providers.state.trees = true → sproutMode = true)
    (laws : NativeStateExchanges p providers (replayBackend providers realize))
    (contenders : ∀ tip ∈ eligible book, SourceTotal tip.path (score tip))
    (ran : Returned (publishRetained providers limit realize sproutMode none book key) result)
    (success : result.status = .published) :
    ∃ tip base fresh, key = ticket book tip ∧ Greatest book.tips book.limits book.current.active tip ∧
      Matches result.book.current.active tip.path ∧
      rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
      Suffix base fresh result.book.current.active ∧ fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
      result.progress = (replacement book tip).length ∧
      ∀ edge ∈ fresh, LocalStateObserved p providers.state .native edge :=
  publishStateReplay (fun _ _ _ done => attemptWith_state_native laws
    (fun b => replayBackend_state_authorizer (ownsState b)) sprout done) contenders ran success

/-- Specialization to the plain native-authorization branch worker. -/
theorem publishRetained_state_native {p providers realize sproutMode limit book key result}
    (enabled : providers.state.enabled = true)
    (sprout : providers.state.trees = true → sproutMode = true)
    (laws : NativeStateExchanges p providers (replayBackend providers (withState providers.state .native ∘ realize)))
    (contenders : ∀ tip ∈ eligible book, SourceTotal tip.path (score tip))
    (ran : Returned (publishRetained providers limit
      (withState providers.state .native ∘ realize) sproutMode none book key) result)
    (success : result.status = .published) :
    ∃ tip base fresh, key = ticket book tip ∧ Greatest book.tips book.limits book.current.active tip ∧
      Matches result.book.current.active tip.path ∧
      rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
      Suffix base fresh result.book.current.active ∧ fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
      result.progress = (replacement book tip).length ∧
      ∀ edge ∈ fresh, LocalStateObserved p providers.state .native edge :=
  publishRetained_state_native_of_authorizer (fun _ => withState_authorizer enabled)
    sprout laws contenders ran success

/-- Retained replay with local Sapling and no Action policy obtains the
Sapling inventory and local state evidence for each fresh edge. -/
theorem publishRetained_state_sapling_of_authorizer {p providers realize keys sproutMode limit book key result}
    (selected : providers.localSapling = some keys)
    (ownsState : ∀ b, StateAuthorizer providers.state .localOnly (realize b))
    (sprout : providers.state.trees = true → sproutMode = true)
    (laws : LocalIOExchanges p providers (replayBackend providers realize) .native)
    (contenders : ∀ tip ∈ eligible book, SourceTotal tip.path (score tip))
    (ran : Returned (publishRetained providers limit realize sproutMode none book key) result)
    (success : result.status = .published) :
    ∃ tip base fresh, key = ticket book tip ∧ Greatest book.tips book.limits book.current.active tip ∧
      Matches result.book.current.active tip.path ∧
      rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
      Suffix base fresh result.book.current.active ∧ fresh.map Edge.source = (replacement book tip).map Candidate.source ∧
      result.progress = (replacement book tip).length ∧
      ∀ edge ∈ fresh, SaplingStateObserved p providers.state keys edge :=
  publishStateReplay (fun _ _ _ done => attemptWith_state_sapling selected laws
    (fun b => replayBackend_state_authorizer (ownsState b)) sprout done) contenders ran success

/-- No partial computed tree or recovered recipient is installed on a
refused replay. Later work sees the identical incumbent and contenders. -/
theorem publishRetained_state_refused {providers realize sproutMode} {mode : ProofMode} {limit book key result}
    (ran : Returned (publishRetained providers limit
      (withState providers.state (mode.receiptMode providers.localSapling.isSome) ∘ realize) sproutMode (standaloneAction mode) book key) result)
    (failed : result.status ≠ .published) :
    result.book.current.active = book.current.active ∧ result.book.tips = book.tips :=
  publishRetained_refused ran failed

end Zcash.Chain.Historical.Selection