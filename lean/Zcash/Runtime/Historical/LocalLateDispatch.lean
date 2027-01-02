module

public import Zcash.Runtime.Historical.LocalRefusalDispatch
public import Zcash.Runtime.Historical.LocalCompletionSigops
import all Zcash.Runtime.Historical.LocalCompletionSigops
import all Zcash.Runtime.Historical.LocalCompletionAligned
import all Zcash.Runtime.Historical.BranchAttemptReport
import all Zcash.Validation.Historical.MixedBlockValidationExec
import all Zcash.Chain.Historical.BranchExec
import all Zcash.Validation.Historical.Ironwood.LocalFinish
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Runtime.Historical.WorkerScriptReplay
import all Zcash.Runtime.Historical.WorkerAuthorization
import all Zcash.Runtime.Historical.History
import all Zcash.Runtime.Historical.NoteTree
import Zcash.Validation.Historical.LocalCommitmentFailure
import all Zcash.Validation.Historical.LocalStateSchedule
import all Zcash.Validation.Historical.LocalStateExec
import Zcash.Validation.Historical.SourceFailureOrder
import all Zcash.Validation.Historical.JoinSplitPlan.ProofSchedule
import all Zcash.Validation.Historical.SproutConstructionProofs
public import Zcash.Validation.Historical.LocalScriptFailure
import all Zcash.Primitives.PHGR.Verifier
public import Zcash.Runtime.Historical.LocalOriginalFailuresJoinSplit
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe

open WorkerReplay WorkerPreparation WorkerAuthorization WorkerAttempt
open Zcash.Chain.Historical.Branch Zcash.Validation.Historical

private theorem transportBind (act : Transport α) (next : α → Transport β) (s : World) :
    (act >>= next) s = EST.bind act.run (ExceptT.bindCont next) s := rfl

/-- A Sprout construction error occurs before Action preauthorization or
any authorizer effect. -/
theorem selected_sprout_error_at {p b c x scope s t error}
    (full : p.actionMode = .fullLocal) (sprout : p.localSprout = true)
    (prepared : (prepareM b c x.source).run s = .ok (.ok (.ok scope)) t)
    (failed : MixedBlockValidation.prepareSprout scope = .error error) :
    (selectedChecker p b c x).run s = .ok (.ok (.error (.finish error))) t := by
  have dispatch : (p.actionMode != .native || p.localSapling.isSome) = true := by rw [full]; rfl
  change prepareM b c x.source s = _ at prepared
  simp only [selectedChecker, dispatch, ↓reduceIte, validateLocalProofsM]
  change EST.bind _ _ s = _
  simp only [EST.bind, prepared, ExceptT.bindCont, sprout, ↓reduceIte, failed, Functor.map, Except.map]
  rfl

/-- The selected Sapling failure exits before the finisher's staged work or
inspection. The exact prefix is the real prepared, woven authorization. -/
theorem selected_sapling_error_at {p b c x scope ready token calls s t v keys error}
    (full : p.actionMode = .fullLocal) (sprout : p.localSprout = true) (hasKeys : p.localSapling = some keys)
    (prepared : (prepareM b c x.source).run s = .ok (.ok (.ok scope)) t)
    (sprouted : MixedBlockValidation.prepareSprout scope = .ok ready)
    (authorized : Ironwood.preauthorize p.checkAction p.actionMode scope = .ok token)
    (supplied : (b.authorize scope x.receipts).run t = .ok (.ok calls) v)
    (script : p.script.check calls.receipts = true)
    (failed : SaplingGroth16.checkLocal keys scope = .error error) :
    (selectedChecker p b c x).run s = .ok (.ok (.error (localSaplingFailure (.authorization error)))) v := by
  have dispatch : (p.actionMode != .native || p.localSapling.isSome) = true := by rw [full]; rfl
  have finisher : (Ironwood.finishPreauthorizedM p.checkAction p.actionMode p.localSapling
      calls.blake calls.history calls.note calls.sapling b.job calls.noteJob scope token calls.receipts
      (some ready)).run v = .ok (.ok (.error (.sapling error))) v := by
    rw [Ironwood.finishPreauthorizedM_eq token]
    simp [Ironwood.finishLocalProofsM, Ironwood.finishWithActionM, Ironwood.checkSapling, hasKeys, failed,
      Except.mapError, Except.map]
    rfl
  simp only [selectedChecker, dispatch, ↓reduceIte]
  change prepareM b c x.source s = _ at prepared
  change b.authorize scope x.receipts t = _ at supplied
  change Ironwood.finishPreauthorizedM (m := Transport) _ _ _ _ _ _ _ _ _ _ _ _ _ v = _ at finisher
  unfold validateLocalProofsM
  change EST.bind _ _ s = _
  simp only [transportBind, ExceptT.run, EST.bind, prepared, ExceptT.bindCont, sprout, ↓reduceIte,
    sprouted, Functor.map, Except.map, authorized, supplied, script, Bool.not_true, Bool.false_eq_true, finisher]
  rfl

/-- A reached final state refusal still inspects the exact captured
invocation. It never uses the success diagnostic or installs a child. -/
theorem selected_completion_error_at {p b c x scope ready token calls s t v w z error}
    (full : p.actionMode = .fullLocal) (sprout : p.localSprout = true)
    (prepared : (prepareM b c x.source).run s = .ok (.ok (.ok scope)) t)
    (sprouted : MixedBlockValidation.prepareSprout scope = .ok ready)
    (authorized : Ironwood.preauthorize p.checkAction p.actionMode scope = .ok token)
    (supplied : (b.authorize scope x.receipts).run t = .ok (.ok calls) v)
    (script : p.script.check calls.receipts = true)
    (finished : (Ironwood.finishPreauthorizedM p.checkAction p.actionMode p.localSapling
      calls.blake calls.history calls.note calls.sapling b.job calls.noteJob scope token calls.receipts
      (some ready)).run v = .ok (.ok (.error (.validation error))) w)
    (inspected : (calls.inspect (.error error)).run w = .ok (.ok ()) z) :
    (selectedChecker p b c x).run s = .ok (.ok (.error (.finish error))) z := by
  have dispatch : (p.actionMode != .native || p.localSapling.isSome) = true := by rw [full]; rfl
  have mapped : actionFinishFailure p.actionMode p.localSapling.isSome scope calls.receipts error = .finish error := by
    rw [full]
    cases error <;> rfl
  simp only [selectedChecker, dispatch, ↓reduceIte]
  change prepareM b c x.source s = _ at prepared
  change b.authorize scope x.receipts t = _ at supplied
  change Ironwood.finishPreauthorizedM (m := Transport) _ _ _ _ _ _ _ _ _ _ _ _ _ v = _ at finished
  change calls.inspect (.error error) w = _ at inspected
  unfold validateLocalProofsM
  change EST.bind _ _ s = _
  simp only [transportBind, ExceptT.run, EST.bind, prepared, ExceptT.bindCont, sprout, ↓reduceIte,
    sprouted, Functor.map, Except.map, authorized, supplied, script, Bool.not_true, Bool.false_eq_true,
    finished, inspected, mapped]
  rfl

open WorkerScriptReplay WorkerScriptCapture in
/-- A final state-rule refusal checks the actual clean mismatch flag but,
unlike a successful validator or a Script fault, does not ask for a second
replay-cursor read or consume a history-service refusal. -/
theorem completion_inspected {p fallback capture rounds noteJob rows live s reason}
    (cells : HistoricalCaptureCells live) (entry : Indexed cells capture capture.replies.size s) :
    TransportAt ((callsFor p fallback capture rounds noteJob rows).inspect (.error (.completion reason))) () s live := by
  obtain ⟨bad, t, readFlag, rfl, ready, _⟩ := WorkerScriptReplay.inspect cells entry
  refine ⟨t, ?_, ready⟩
  unfold callsFor authorizeExchanges
  refine WorkerScriptReplay.bindTransport (act := liftM capture.replayMismatch) (a := false) (t := t) ?_ ?_
  · exact WorkerAuthorization.liftIO_at readFlag
  · simp only [Bool.false_eq_true, ite_false]
    rfl

namespace WorkerCompletion

open Zcash.Primitives Zcash.Primitives.Historical

set_option maxHeartbeats 1500000 in
/-- Both final installer results, with the input history coordinate fixed
by the source plans. This is not a second completion evaluator. -/
theorem BeforeHistory.boundModel_install {p mode job noteJob scope rows sprout completed}
    (prior : BeforeHistory p mode job noteJob scope rows sprout completed)
    (source : HistoryBeforeInstall p scope prior.notes.selected prior.header.combined completed)
    (abi : job < HistoryStaged.jobBound) :
    boundModel p mode job noteJob scope rows (some sprout) =
      ((acceptPrepared scope.prepared completed).mapError MixedBlockValidation.Error.completion).map
        (fun after => ⟨⟨⟨scope,prior.header.combined⟩,rows,completed,after⟩,rfl⟩) := by
  let finish (retained : Zcash.Commitments.History.Frontier) :=
    (CheckedHistory.nextPlan (scope.prepared.before.height + 1) retained source.candidate).bind
      (fun built => .done (CheckedHistory.install scope.prepared completed built))
  let parent := source.retainedPlan.bind (fun retained => .done (finish retained))
  let next := finish source.retained
  have planned : CheckedHistory.planCompleted scope.prepared prior.notes.selected completed prior.header.combined =
      .ok parent := by
    simp [CheckedHistory.planCompleted, source.agreement, source.commitment, source.shape, source.old, source.leaf,
      parent, finish, require, bind, Except.bind, pure, Except.pure, Except.mapError]
  have first : Zcash.Commitments.History.Plan.eval p.blake parent = .ok next := by
    change Zcash.Commitments.History.Plan.eval p.blake
      (source.retainedPlan >>= fun retained => .done (finish retained)) = _
    rw [Zcash.Commitments.History.Plan.eval_bind, source.oldEval]
    rfl
  have last : Zcash.Commitments.History.Plan.eval p.blake next =
      .ok ((acceptPrepared scope.prepared completed).mapError CheckedHistory.Error.rejected) := by
    change Zcash.Commitments.History.Plan.eval p.blake
      (CheckedHistory.nextPlan (scope.prepared.before.height + 1) source.retained source.candidate >>=
        fun built => .done (CheckedHistory.install scope.prepared completed built)) = _
    rw [Zcash.Commitments.History.Plan.eval_bind, source.newEval]
    change Except.ok (CheckedHistory.install _ _ _) = _
    simp [CheckedHistory.install, source.shape, bind, Except.bind, Except.mapError]
  have parentRun := HistoryStaged.run_ideal abi (source.parentGeometry parent planned)
  have nextRun := HistoryStaged.run_ideal abi (source.nextGeometry parent next planned first)
  rw [first] at parentRun
  rw [last] at nextRun
  have scheduled : MixedBlockValidation.planHistory prior.header prior.notes completed = .ok parent := by
    simp [MixedBlockValidation.planHistory, prior.scopeBound, planned, Except.mapError]
  have notePlan := prior.notesPlan
  change MixedBlockValidation.planNotesFor mode scope rows = .ok prior.notes at notePlan
  cases h : acceptPrepared scope.prepared completed <;>
    simp [boundModel, MixedBlockValidation.finishBoundM, MixedBlockValidation.withHistoryPlanM,
      MixedBlockValidation.checkModernForM, MixedBlockValidation.checkV4ForM, MixedBlockValidation.checkNoAttachment,
      prior.modernAbsent, bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont, ExceptT.pure, pure,
      prior.headerChecked, prior.saplingRun, notePlan, prior.modernRows, prior.script, prior.legacyRows,
      prior.joins, prior.noteRun, prior.compare, prior.sproutSelected, scheduled, parentRun, nextRun, h,
      Except.mapError, Except.map, MixedBlockValidation.historyFailure, mapId]

/-- At the finalization seam the same primitive alignment also carries
the successful installer result, without asking the host for it. -/
theorem Turns.finishPreauthorizedAligned {live p calls job scope} {providers : Providers}
    {token : Ironwood.Preauthorized providers.checkAction providers.actionMode scope}
    {keys} (turns : Turns live live p calls providers.receiptMode job scope)
    {ready : MixedBlockValidation.SproutReady scope}
    (full : providers.actionMode = .fullLocal) (selected : providers.localSapling = some keys)
    (mode : providers.actionMode.receiptMode providers.localSapling.isSome = providers.receiptMode)
    (scriptOk : ScriptExecution.checkM (m := Id) (Blake2b256.Batch.ideal p.blake) job scope.commitments.projection
      scope.prepared calls.receipts = .ok ())
    (noRefusal : MixedBlockValidation.checkSproutRefusalFor providers.receiptMode scope calls.receipts = .ok ())
    (accepted : ∃ checked, SaplingGroth16.checkLocal keys scope = .ok checked) :
    ∃ (finish : Except Ironwood.FinishError (Ironwood.Finished providers.checkAction)),
      Aligned live (Ironwood.finishPreauthorizedM providers.checkAction providers.actionMode providers.localSapling
        calls.blake calls.history calls.note calls.sapling job calls.noteJob scope token calls.receipts (some ready)) finish ∧
      (∀ error, boundModel p providers.receiptMode job calls.noteJob scope calls.receipts (some ready) = .error error →
        finish = .error (.validation error)) ∧
      (∀ bound, boundModel p providers.receiptMode job calls.noteJob scope calls.receipts (some ready) = .ok bound →
        ∃ out, finish = .ok out) := by
  obtain ⟨inventory, sapling⟩ := accepted
  unfold Ironwood.finishPreauthorizedM Ironwood.finishWithActionM
  have authorized {m : Ironwood.ProofMode} (tk : Ironwood.Preauthorized providers.checkAction m scope)
      (isFull : m = .fullLocal) : ∃ action, tk.action = .ok action := by
    subst m
    cases tk with
    | full inventory _ => exact ⟨some inventory,rfl⟩
    | deferred notFull => exact (notFull rfl).elim
  obtain ⟨action, actionAt⟩ := authorized token full
  have checked : Ironwood.checkSapling providers.localSapling scope = .ok (some ⟨keys,inventory⟩) := by
    simp [Ironwood.checkSapling, selected, sapling, Except.mapError, Except.map]
  have guard : Ironwood.sproutGuard providers.receiptMode scope calls.receipts (some ready) = .ok () := by
    simp [Ironwood.sproutGuard, noRefusal, Except.mapError]
  rw [checked, actionAt]
  simp only [mode, guard]
  refine ⟨_, (turns.finishBoundAligned scriptOk (some ready)).map
    (Ironwood.complete providers.actionMode (some ⟨keys,inventory⟩) action), ?_, ?_⟩
  · intro error failed
    change (Ironwood.complete _ _ _ (boundModel _ _ _ _ _ _ _)) = _
    rw [failed]
    rfl
  · intro bound passed
    change ∃ _, (Ironwood.complete _ _ _ (boundModel _ _ _ _ _ _ _)) = _
    rw [passed]
    simp [Ironwood.complete, full, Except.mapError, bind, Except.bind, pure, Except.pure]

end WorkerCompletion

/-- The legacy per-attempt stderr trace intentionally swallows write faults. -/
theorem reportAttempt_returns {p c x} (ok : Checked c x) (s : World) :
    ∃ t, reportAttempt p c ok s = .ok () t := by
  have discardReturns (write : IO Unit) :
      ∃ t, (discard (liftM write.toBaseIO) : IO Unit) s = .ok () t := by
    have lifted (t val) (ran : write.toBaseIO s = .mk val t) :
        (liftM write.toBaseIO : IO _) s = .ok val t := by
      change BaseIO.toEIO write.toBaseIO s = _
      simp [BaseIO.toEIO, ran]
    cases ran : write.toBaseIO s with
    | mk val t =>
      refine ⟨t,?_⟩
      change (Functor.mapConst () (liftM write.toBaseIO : IO _)) s = _
      simp only [Functor.mapConst, instMonadEIO._aux_3, Function.comp_apply, Function.const,
        EST.bind, lifted t val ran, EST.pure]
  unfold reportAttempt traceAttempt
  dsimp only
  repeat' first | exact ⟨s,rfl⟩ | apply discardReturns | split

namespace LocalSource

open Zcash.Primitives Zcash.Primitives.Historical

section SproutAnchor

open SproutConstruction
open SproutSource (Occurrence)

private theorem orderedSproutTransactions (projection : MixedBlockProjection.Projection) :
    (SproutSource.fromOriginal projection).Pairwise (fun a b => a.txIndex ≤ b.txIndex) := by
  rw [SproutSource.fromOriginal_ordered, SproutSource.orderedSource, List.pairwise_flatMap]
  constructor
  · intro a _
    rw [List.pairwise_map]
    exact List.pairwise_of_forall (fun _ _ => Nat.le_refl _)
  · have ordered :
        projection.view.transactions.zipIdx.Pairwise (fun a b => a.2 ≤ b.2) := by
      rw [List.pairwise_iff_getElem]
      intro i j _ _ lt
      simp only [List.getElem_zipIdx, Nat.zero_add]
      exact Nat.le_of_lt lt
    apply ordered.imp
    intro a b le x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact le

private theorem absentAfterInsert {saved : Intermediates} {row : TraceRow} {root}
    (absent : (saved.insert row.output.state.root (row.source.joinSplitIndex,row.output))[root]? = none) :
    row.output.state.root ≠ root ∧ saved[root]? = none := by
  rw [Std.TreeMap.getElem?_insert] at absent
  split at absent
  · contradiction
  · rename_i different
    refine ⟨fun eq => different ?_,absent⟩
    simp [eq]

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure Except.mapError
  throw throwThe MonadExceptOf.throw in
private theorem trace_unknown {parent : SproutState} {tx saved sources wanted ordinal}
    (read : Intermediates.Readback saved)
    (ordered : sources.Pairwise (fun a b : Occurrence => a.txIndex ≤ b.txIndex))
    (lower : ∀ i, tx = some i → ∀ source ∈ sources, i ≤ source.txIndex)
    (failed : traceGo parent tx saved sources = .error (.unknownAnchor wanted ordinal)) :
    ∃ before site after rows, sources = before ++ site :: after ∧ site.txIndex = wanted ∧
      site.joinSplitIndex = ordinal ∧ TraceSource parent tx saved before rows ∧
      parent.anchors[site.description.scalars.anchor]? = none ∧
      (tx = some wanted → saved[site.description.scalars.anchor]? = none) ∧
      ∀ row ∈ rows, row.source.txIndex = wanted → row.output.state.root ≠ site.description.scalars.anchor := by
  induction sources generalizing tx saved with
  | nil => cases failed
  | cons head tail ih =>
    let active := activeFor tx head.txIndex saved
    have readActive : active.Readback := active_readback read
    cases selected : selectInput parent active head with
    | error e =>
      have same : e = .unknownAnchor wanted ordinal := by
        simpa [traceGo, ← show active = activeFor tx head.txIndex saved from rfl, selected] using failed
      subst e
      have index : head.txIndex = wanted ∧ head.joinSplitIndex = ordinal := by
        cases found : active[head.description.scalars.anchor]? with
        | some entry => cases entry; simp [selectInput,found] at selected
        | none =>
          cases prior : parent.anchors[head.description.scalars.anchor]? with
          | none => simpa [selectInput,found,prior] using selected
          | some state =>
            by_cases root : state.root = head.description.scalars.anchor
            · cases decoded : readTree state <;> simp [selectInput,found,prior,root,decoded] at selected
            · simp [selectInput,found,prior,root] at selected
      have absent := (select_unknown_iff (parent := parent) (active := active) (source := head)).mp
        (by simpa only [index.1,index.2] using selected)
      exact ⟨[],head,tail,[],rfl,index.1,index.2,.nil,absent.2,
        fun eq => by simpa [active, activeFor, index.1, eq] using absent.1,by simp⟩
    | ok chosen =>
      obtain ⟨origin,input⟩ := chosen
      have eligible := select_sound readActive selected
      have inputRead : input.Readback := by cases eligible <;> assumption
      cases written : Zcash.Pools.Sprout.NoteTree.append input.tree head.leaves with
      | error e =>
        simp [traceGo, ← show active = activeFor tx head.txIndex saved from rfl, selected, written] at failed
      | ok next =>
        let output : TreeValue := ⟨treeState next,next⟩
        let first : TraceRow := ⟨head,origin,input,output⟩
        let inserted := active.insert output.state.root (head.joinSplitIndex,output)
        have tailFailed : traceGo parent (some head.txIndex) inserted tail =
            .error (.unknownAnchor wanted ordinal) := by
          simp [traceGo, ← show active = activeFor tx head.txIndex saved from rfl, selected, written] at failed
          cases h : traceGo parent (some head.txIndex) inserted tail <;>
            simp only [inserted,output] at h <;> rw [h] at failed
          · exact failed
          · cases failed
        have ord := List.pairwise_cons.mp ordered
        obtain ⟨before,site,after,rows,splitAt,txAt,ordinalAt,trace,prior,incoming,noOutput⟩ :=
          ih (insert_readback readActive (encoded_readback next)) ord.2
            (fun _ eq source mem => (Option.some.inj eq) ▸ ord.1 source mem) tailFailed
        have inTail : site ∈ tail := by rw [splitAt]; simp
        have firstOut (same : head.txIndex = wanted) :=
          absentAfterInsert (row := first) (saved := active) (incoming (congrArg some same))
        refine ⟨head :: before,site,after,first :: rows,congrArg (head :: ·) splitAt,txAt,ordinalAt,
          .cons eligible (extend_sound inputRead written) trace,prior,?_,?_⟩
        · intro eq
          have same : head.txIndex = wanted := by
            have low := lower _ eq head List.mem_cons_self
            have high := ord.1 site inTail
            omega
          simpa [active,activeFor,same,eq] using (firstOut same).2
        · intro row mem same
          rcases List.mem_cons.mp mem with rfl | inRows
          · exact (firstOut same).1
          · exact noOutput row inRows same

/-- The selected original JoinSplit has no earlier-block anchor and no
matching output among the reached earlier JoinSplits of that transaction.
`trace` binds those outputs by local tree extension, not by reported roots.
Other transactions' interstitial roots are deliberately ineligible. -/
def UnknownSproutAnchor (scope : MixedBlockValidation.Prepared) (tx ordinal : Nat) : Prop :=
  ∃ (before : List Occurrence) (site : Occurrence) (after : List Occurrence) (rows : List TraceRow),
    SproutSource.fromOriginal scope.commitments.projection = before ++ site :: after ∧
    site.txIndex = tx ∧ site.joinSplitIndex = ordinal ∧
    SproutSource.SourceSite scope.commitments.projection.view site ∧
    TraceSource scope.prepared.before.sprout none ∅ before rows ∧
    scope.prepared.before.sprout.anchors[site.description.scalars.anchor]? = none ∧
    ∀ row ∈ rows, row.source.txIndex = tx → row.output.state.root ≠ site.description.scalars.anchor

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure Except.mapError
  throw throwThe MonadExceptOf.throw in
theorem UnknownSproutAnchor.of_prepare {scope tx ordinal}
    (failed : MixedBlockValidation.prepareSprout scope = .error (.sproutConstruction (.unknownAnchor tx ordinal))) :
    UnknownSproutAnchor scope tx ordinal := by
  have constructed : plan scope = .error (.unknownAnchor tx ordinal) := by
    unfold MixedBlockValidation.prepareSprout ConcreteSprout.prepare at failed
    split at failed <;> simp_all
  have traced : traceGo scope.prepared.before.sprout none ∅ (SproutSource.fromOriginal scope.commitments.projection) =
      .error (.unknownAnchor tx ordinal) := by
    unfold plan construct at constructed
    dsimp only at constructed
    generalize SproutSource.fromOriginal scope.commitments.projection = sources at constructed ⊢
    have currentNotAnchor : appendCurrent scope.prepared.before.sprout.current sources ≠
        .error (.unknownAnchor tx ordinal) := by
      intro h
      cases sources with
      | nil => cases h
      | cons first tail =>
        cases read : readTree scope.prepared.before.sprout.current with
        | error e => simp [appendCurrent,read] at h
        | ok tree =>
          cases appended : Zcash.Pools.Sprout.NoteTree.append tree
              (SproutSource.leaves (first :: tail)) <;> simp [appendCurrent,read,appended] at h
    by_cases fields : SproutSource.fieldsAgree scope.commitments.projection.view.transactions
        scope.prepared.block.transactions = true
    · by_cases size : scope.prepared.sproutCommitments = sources.length * 2
      · cases h : appendCurrent scope.prepared.before.sprout.current sources with
        | error e => exact (currentNotAnchor (h.trans (by simpa [fields,size,h] using constructed))).elim
        | ok current =>
          cases done : traceGo scope.prepared.before.sprout none ∅ sources <;>
            simp [fields,size,h,done] at constructed ⊢
          exact constructed
      · simp [fields,size] at constructed
    · simp [fields] at constructed
  obtain ⟨before,site,after,rows,splitAt,txAt,ordinalAt,trace,prior,_,noOutput⟩ := trace_unknown
    (by intro key index value found; simp at found) (orderedSproutTransactions _) (by simp) traced
  have mem : site ∈ SproutSource.fromOriginal scope.commitments.projection := by rw [splitAt]; simp
  exact ⟨before,site,after,rows,splitAt,txAt,ordinalAt,SproutSource.mem_fromOriginal_iff.mp mem,trace,prior,noOutput⟩

attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure Except.mapError in
private theorem trace_refuses {parent tx saved before rows site after priorRows}
    (trace : TraceSource parent tx saved before rows) (earlier : Earlier tx saved priorRows)
    (prior : parent.anchors[site.description.scalars.anchor]? = none)
    (noOutput : ∀ row ∈ priorRows ++ rows, row.source.txIndex = site.txIndex →
      row.output.state.root ≠ site.description.scalars.anchor) :
    traceGo parent tx saved (before ++ site :: after) = .error (.unknownAnchor site.txIndex site.joinSplitIndex) := by
  induction trace generalizing priorRows with
  | @nil tx saved =>
    have absent : (activeFor tx site.txIndex saved)[site.description.scalars.anchor]? = none := by
      cases found : (activeFor tx site.txIndex saved)[site.description.scalars.anchor]? with
      | none => rfl
      | some entry =>
        obtain ⟨index,value⟩ := entry
        obtain ⟨row,mem,txAt,_,root,_⟩ := earlier.active site.txIndex _ _ _ found
        exact (noOutput row (by simpa using mem) (Option.some.inj txAt).symm root).elim
    have rejected := (select_unknown_iff (source := site)).mpr ⟨absent,prior⟩
    simp [traceGo,rejected]
  | @cons tx saved source sources input origin output rows selected step tail ih =>
    let row : TraceRow := ⟨source,origin,input,output⟩
    have earlier' := (earlier.active source.txIndex).insert row rfl
    have stopped := ih earlier' (by simpa only [List.append_assoc,List.singleton_append,row] using noOutput)
    simp [traceGo,selected.execute,step.append,← step.encoded,stopped]

/-- Independently reconstructed successful rows and both absence facts
force the trace to fail at this occurrence, not at another ordinal. -/
theorem UnknownSproutAnchor.traceError {scope tx ordinal}
    (source : UnknownSproutAnchor scope tx ordinal) :
    traceGo scope.prepared.before.sprout none ∅ (SproutSource.fromOriginal scope.commitments.projection) =
      .error (.unknownAnchor tx ordinal) := by
  obtain ⟨before,site,after,rows,ordered,txAt,ordinalAt,_,trace,prior,noOutput⟩ := source
  rw [ordered, ← txAt, ← ordinalAt]
  exact trace_refuses trace (priorRows := []) (by intro key index value found; simp at found) prior
    (by simpa [txAt] using noOutput)

theorem UnknownSproutAnchor.unique {scope tx ordinal tx' ordinal'}
    (first : UnknownSproutAnchor scope tx ordinal) (second : UnknownSproutAnchor scope tx' ordinal') :
    tx = tx' ∧ ordinal = ordinal' :=
  Error.unknownAnchor.inj (Except.error.inj (first.traceError.symm.trans second.traceError))

end SproutAnchor

inductive AuthorizerStage where
  | state | proof | signature | residual

/-- Reaching a state-producer error, reaching the proof or signature
normalizer, and stopping in the residual services are distinct events.
Only the concrete state/authorization phases are inverted here. -/
inductive AuthorizerStop (p : Providers) (scope : MixedBlockValidation.Prepared)
    (rows : List Receipt) : AuthorizerStage → Failure → Prop where
  | state {reason} : (LocalState.Plan.mk p.state p.receiptMode scope).produce = .error reason →
      AuthorizerStop p scope rows .state (produceFailure reason)
  | proof {reason} : (∃ produced, (LocalState.Plan.mk p.state p.receiptMode scope).produce = .ok produced) →
      p.proofRoute.normalize scope
        (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state (p.receiptMode.jobs scope))) rows =
          .error reason →
      AuthorizerStop p scope rows .proof (.finish (.joinSplitInputs reason))
  | signature {mode proved reason} :
      (∃ produced, (LocalState.Plan.mk p.state p.receiptMode scope).produce = .ok produced) →
      p.proofRoute.normalize scope
        (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state (p.receiptMode.jobs scope))) rows =
          .ok proved →
      p.joinSplitSignatures = some mode →
      MixedBlockValidation.localSignatureReceipts mode scope proved
        (externalJobs p.state (p.receiptMode.jobs scope)) = .error (.joinSplitInputs reason) →
      AuthorizerStop p scope rows .signature (.finish (.joinSplitInputs reason))
  | residual {f proved signed mode b s t} :
      (∃ produced, (LocalState.Plan.mk p.state p.receiptMode scope).produce = .ok produced) →
      p.proofRoute.normalize scope
        (JoinSplitSignatures.wireJobs p.joinSplitSignatures (externalJobs p.state (p.receiptMode.jobs scope))) rows =
          .ok proved →
      p.joinSplitSignatures = some mode →
      MixedBlockValidation.localSignatureReceipts mode scope proved
        (externalJobs p.state (p.receiptMode.jobs scope)) = .ok signed →
      Returned (backend p) b →
      ((configured p false false b).authorize scope rows).run s = .ok (.error f) t →
      AuthorizerStop p scope rows .residual f

/-- A residual error, or one from a different owner, cannot witness the
same normalizer stop on the same prepared scope and receipt vector. -/
theorem AuthorizerStop.stage_eq {p scope rows a b f g}
    (first : AuthorizerStop p scope rows a f) (second : AuthorizerStop p scope rows b g) : a = b := by
  cases first <;> cases second <;> grind

/-- Read the deterministic prefix of the actual selected authorizer's
return. The residual branch does not attribute its error to that prefix. -/
theorem authorizerStop_of_return {p scope b rows s t f mode}
    (issued : Returned (backend p) b) (enabled : p.state.enabled = true)
    (config : p.config.isNone = false) (owner : p.proofRoute.enabled = true)
    (era : p.checkEra scope = .ok ()) (signatureMode : p.joinSplitSignatures = some mode)
    (actual : ((configured p false false b).authorize scope rows).run s = .ok (.error f) t) :
    ∃ stage, AuthorizerStop p scope rows stage f := by
  cases state : (LocalState.Plan.mk p.state p.receiptMode scope).produce with
  | error reason =>
    have ran := configured_state_error (b := b) (world := s) (receipts := rows) (replay := false)
      enabled era config state
    cases Except.error.inj (EST.Out.ok.inj (ran.symm.trans actual)).1
    exact ⟨_, .state state⟩
  | ok produced =>
    let jobs := externalJobs p.state (p.receiptMode.jobs scope)
    cases proved : p.proofRoute.normalize scope (JoinSplitSignatures.wireJobs p.joinSplitSignatures jobs) rows with
    | error reason =>
      have ran := configured_proof_error (world := s) (receipts := rows) (replay := false)
        issued enabled era config ⟨produced,state⟩ owner proved
      cases Except.error.inj (EST.Out.ok.inj (ran.symm.trans actual)).1
      exact ⟨_, .proof ⟨produced,state⟩ proved⟩
    | ok proofs =>
      cases signed : MixedBlockValidation.localSignatureReceipts mode scope proofs jobs with
      | error error =>
        have shape : ∃ reason, error = .joinSplitInputs reason := by
          unfold MixedBlockValidation.localSignatureReceipts at signed
          cases h : JoinSplitPlan.normalizeSignatures JoinSplitPlan.Ed25519Adapter.verify mode
            scope.prepared scope.commitments.projection proofs jobs with
          | ok result => simp [h, Except.mapError] at signed
          | error r => exact ⟨r,by simpa [h, Except.mapError] using signed.symm⟩
        obtain ⟨reason,rfl⟩ := shape
        have ran := configured_signature_error (world := s) (receipts := rows) (replay := false)
          issued enabled era config ⟨produced,state⟩ owner proved signatureMode signed
        cases Except.error.inj (EST.Out.ok.inj (ran.symm.trans actual)).1
        exact ⟨_, .signature ⟨produced,state⟩ proved signatureMode signed⟩
      | ok signedRows => exact ⟨_, .residual ⟨produced,state⟩ proved signatureMode signed issued actual⟩

open JoinSplitPlan LocalOriginalFailuresJoinSplit in
/-- Only the proof normalizer's concrete proof faults count here, not
profile, key, scalar layout, or receipt association errors. -/
def joinSplitProofFault : JoinSplitPlan.Error → Bool
  | .localPhgrInvalid _ _ error => error.isInvalidProof
  | .localGroth16Invalid _ _ error => error.isInvalidProof
  | _ => false

open JoinSplitPlan in
private theorem bindProofs_empty {prepared route jobs calls} :
    match bindProofs prepared route jobs calls [] with
    | .error e => e = .receipt
    | .ok steps => jobs = calls.map ProofCall.job ∧
        (∀ call ∈ calls, route.owner call.job.kind = .standalone) ∧
        steps = calls.map (fun call => .local call none) := by
  induction jobs generalizing calls with
  | nil => cases calls <;> simp [bindProofs]
  | cons job jobs ih =>
    by_cases native : route.owner job.kind = .native
    · simp [bindProofs, native]
    · cases calls with
      | nil => simp [bindProofs, native]
      | cons call calls =>
        by_cases same : call.job = job
        · by_cases compare : route.owner job.kind = .compare
          · simp [bindProofs, same, compare]
          · have owned : route.owner call.job.kind = .standalone := by
              rw [same]
              cases h : route.owner job.kind <;> simp_all
            have tail := ih (calls := calls)
            cases bound : bindProofs prepared route jobs calls [] with
            | error e =>
              simpa [bindProofs, native, same, compare, bound, Except.map] using tail
            | ok steps =>
              rw [bound] at tail
              obtain ⟨jobsAt, owners, rfl⟩ := tail
              simp only [bindProofs, native, same, ne_self_iff_false, compare, ↓reduceIte, bound, Except.map]
              exact ⟨by simp [← same, jobsAt], fun row mem => (List.mem_cons.mp mem).elim
                (fun h => h ▸ owned) (owners row), rfl⟩
        · simp [bindProofs, native, same]

open JoinSplitPlan LocalOriginalFailuresJoinSplit in
private theorem failedStandaloneProof {phgr groth call error}
    (failed : (ProofRoute.mk (.standalone groth) (.standalone phgr)).check call none = .error error)
    (semantic : joinSplitProofFault error = true) :
    FailsProof phgr groth call ∧ ProofCause call error := by
  cases kind : call.job.kind <;> simp only [ProofRoute.check, kind] at failed
  all_goals try
    (cases Except.error.inj failed; cases semantic)
  case phgr =>
    unfold finishProof at failed
    cases checked : call.checkPhgr phgr with
    | ok u => cases u; simp [checked] at failed
    | error reason =>
      have same : error = .localPhgrInvalid call.job.txIndex call.job.joinSplitIndex reason := by
        simpa [checked] using failed.symm
      subst error
      refine ⟨?_,kind,rfl,rfl,semantic⟩
      unfold ProofCall.checkPhgr at checked
      by_cases profile : call.PhgrProfile
      · by_cases key : call.input.keySha256 = keySha256 .phgr
        · by_cases digest : call.hSig = Blake2b256.hash hSigPersonalization call.hSigMessage
          · cases proof : PHGR.checkProof phgr call.input.packed call.input.proof with
            | ok u => simp [profile, key, digest, proof, Except.mapError] at checked
            | error bad =>
              have same : reason = .verifier bad := by simpa [profile, key, digest, proof, Except.mapError] using checked.symm
              subst reason
              have arity : call.input.packed.length = PHGR.phgrArity := by
                by_contra no
                have eq : bad = .arity := by
                  simpa [PHGR.checkProof, PHGR.checkProofWith, phgr.arity, no] using proof.symm
                subst bad
                cases semantic
              have canonical : call.input.packed.all (fun n => decide (n < PHGR.r)) = true := by
                cases ok : call.input.packed.all (fun n => decide (n < PHGR.r))
                · have eq : bad = .scalar := by
                    simpa [PHGR.checkProof, PHGR.checkProofWith, phgr.arity, arity, ok] using proof.symm
                  subst bad
                  cases semantic
                · rfl
              refine .phgr kind profile key digest arity (by simpa [List.all_eq_true] using canonical) ?_
              intro h
              cases proof.symm.trans (PHGR.checkProof_iff.mpr h)
          · have eq : reason = .hSig := by simpa [profile, key, digest] using checked.symm
            subst reason
            cases semantic
        · have eq : reason = .keyIdentity := by simpa [profile, key] using checked.symm
          subst reason
          cases semantic
      · have eq : reason = .profile := by simpa [profile] using checked.symm
        subst reason
        cases semantic
  case sproutGroth16 =>
    unfold finishProof at failed
    cases checked : call.checkGroth16 groth with
    | ok u => cases u; simp [checked] at failed
    | error reason =>
      have same : error = .localGroth16Invalid call.job.txIndex call.job.joinSplitIndex reason := by
        simpa [checked] using failed.symm
      subst error
      refine ⟨?_,kind,rfl,rfl,semantic⟩
      unfold ProofCall.checkGroth16 at checked
      by_cases profile : call.format = 4 ∧ call.input.revision = .groth16
      · by_cases key : call.input.keySha256 = keySha256 .groth16
        · by_cases digest : call.hSig = Blake2b256.hash hSigPersonalization call.hSigMessage
          · cases proof : Groth16.checkSproutProof groth (groth16Scalars call.input.packed) call.input.proof with
            | ok u => simp [profile, key, digest, proof, Except.mapError] at checked
            | error bad =>
              refine .groth16 kind profile.1 profile.2 key digest ?_
              intro h
              cases proof.symm.trans (Groth16.checkSproutProof_iff.mpr h)
          · have eq : reason = .hSig := by simpa [profile, key, digest] using checked.symm
            subst reason
            cases semantic
        · have eq : reason = .keyIdentity := by simpa [profile, key] using checked.symm
          subst reason
          cases semantic
      · have eq : reason = .profile := by simpa [profile] using checked.symm
        subst reason
        cases semantic

open JoinSplitPlan LocalOriginalFailuresJoinSplit in
/-- Invert the real standalone normalizer with no external rows. A proof
fault locates the reached call of the selected original schedule, with an
independent failed verifier equation and successful earlier equations. -/
theorem joinSplitProof_of_normalize {phgr groth scope jobs inventory error}
    (planned : plan Sha256.hash Blake2b256.hash scope.prepared scope.commitments.projection = .ok inventory)
    (failed : (ProofRoute.mk (.standalone groth) (.standalone phgr)).normalize scope jobs [] = .error error)
    (semantic : joinSplitProofFault error = true) :
    ∃ call, ReachedProof phgr groth scope jobs call ∧ ProofCause call error := by
  let route := ProofRoute.mk (.standalone groth) (.standalone phgr)
  let calls := inventory.selectedProofCalls route
  have bound := bindProofs_empty (prepared := scope.prepared) (route := route) (jobs := jobs) (calls := calls)
  change route.normalize scope jobs [] = .error error at failed
  simp only [ProofRoute.normalize, show route.enabled = true from rfl, ↓reduceIte, planned, bind, Except.bind,
    ProofRoute.normalizeCalls, show inventory.selectedProofCalls route = calls from rfl] at failed
  cases h : bindProofs scope.prepared route jobs calls [] with
  | error bad =>
    rw [h] at bound
    rw [h] at failed
    change Except.error bad = Except.error error at failed
    cases Except.error.inj failed
    rw [bound] at semantic
    cases semantic
  | ok steps =>
    rw [h] at bound
    obtain ⟨jobsAt, owners, rfl⟩ := bound
    rw [h] at failed
    change (calls.map (fun call => ProofStep.local call none)).mapM (ProofStep.check route) = .error error at failed
    rw [List.mapM_map] at failed
    obtain ⟨call,before,after,ordered,earlier,stopped⟩ := SourceFailureOrder.of_mapM_error
      (positive := ProofCall.SelectedEquation) (negative := fun call reason => route.check call none = .error reason)
      (fun _ _ h => (route.check_success h).2.2) (fun _ h => h) failed
    obtain ⟨bad,cause⟩ := failedStandaloneProof stopped semantic
    exact ⟨call, ⟨inventory,planned,jobsAt,owners,before,after,ordered,earlier,bad⟩,cause⟩

/-- The selected state producer reaches a mismatched original commitment
after the successful prefix of the actual producer schedule. -/
def StateCommitmentFailure (p : LocalState.Plan) : Prop :=
  ∃ trees before job after, p.jobs = before ++ job :: after ∧
    (∀ earlier ∈ before, ∃ slot, LocalState.Slot.Source p trees earlier slot) ∧
    p.mode.owner job.kind = .commitment ∧ LocalCommitment.Bound p.scope job ∧
      ∃ parent combined, p.scope.prepared.before.history = some parent ∧
        Zcash.Commitments.HistoryAuthorization.Spec Blake2b256.hash parent.root
          p.scope.commitments.authorizationRoot combined ∧ p.scope.prepared.block.commitment ≠ combined

private theorem commitment_of_slot {p trees job failed}
    (ran : LocalState.produceSlot p trees job = .error (.commitment failed .mismatch)) :
    p.mode.owner job.kind = .commitment ∧ LocalCommitment.Mismatch p.scope job := by
  unfold LocalState.produceSlot at ran
  cases owner : p.mode.owner job.kind
  case native => simp [owner,bind,Except.bind,pure,Except.pure] at ran
  case tree =>
    cases found : trees.bind (·.receipt job) <;>
      simp [owner, found, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at ran
  case saplingRecovery =>
    cases LocalSaplingRecovery.produce p.scope.commitments.projection p.scope.prepared job <;>
      simp [owner] at ran
  case orchardRecovery => cases LocalOrchardRecovery.produce p.scope job <;> simp [owner] at ran
  case ironwoodRecovery => cases LocalIronwoodRecovery.produce p.scope job <;> simp [owner] at ran
  case header => cases LocalHeader.produce p.scope job <;> simp [owner] at ran
  case scripts => cases LocalScript.produce p.scope job <;> simp [owner] at ran
  case commitment =>
    cases h : LocalCommitment.produce p.scope job with
    | ok _ => simp [owner,h] at ran
    | error reason =>
      have same : job = failed ∧ reason = .mismatch := by simpa [owner,h] using ran
      exact ⟨rfl,LocalCommitment.produce_mismatch_iff.mp (same.2 ▸ h)⟩

theorem produceFailure_headerCommitment {reason : LocalState.Error}
    (mapped : produceFailure reason = .prepare .headerCommitment) :
    ∃ job, reason = .commitment job .mismatch := by
  unfold produceFailure at mapped
  split at mapped <;> try contradiction
  exact ⟨_,rfl⟩

theorem StateCommitmentFailure.of_produce {p job}
    (actual : p.produce = .error (.commitment job .mismatch)) :
    StateCommitmentFailure p := by
  have reached (trees : Option (LocalTrees.Result p.scope))
      (ran : (do let slots ← p.jobs.mapM (LocalState.produceSlot p trees); pure (LocalState.Produced.mk trees slots)) =
        .error (.commitment job .mismatch)) : StateCommitmentFailure p := by
    cases out : p.jobs.mapM (LocalState.produceSlot p trees) with
    | ok slots => simp [out] at ran
    | error reason =>
      have eq : reason = .commitment job .mismatch := by simpa [out] using ran
      subst reason
      obtain ⟨site,before,after,ordered,earlier,failed⟩ := SourceFailureOrder.of_mapM_error
        (positive := fun j => ∃ slot, LocalState.Slot.Source p trees j slot)
        (negative := fun j (_ : LocalState.Error) => p.mode.owner j.kind = .commitment ∧ LocalCommitment.Mismatch p.scope j)
        (fun _ slot h => ⟨slot,LocalState.produceSlot_source h⟩) (fun _ h => commitment_of_slot h) out
      exact ⟨trees,before,site,after,ordered,earlier,failed⟩
  unfold LocalState.Plan.produce at actual
  cases build : p.mode.trees with
  | false => exact reached none (by simpa [build] using actual)
  | true =>
    cases trees : LocalTrees.produce p.scope with
    | error e => simp [build, trees, bind, Except.bind] at actual
    | ok value => exact reached (some value) (by simpa [build, trees, bind, Except.bind] using actual)

/-- The exact Script job in the local state schedule. Earlier jobs reached
their source-bound slots; the failed input spent the coin at its original
ordinal and the concrete VM failed under the source signing digests. -/
def StateScriptFailure (p : LocalState.Plan) (tx input : Nat)
    (cause : Zcash.Pools.Transparent.Script.VM.Failure) : Prop :=
  ∃ (trees : Option (LocalTrees.Result p.scope)) (before : List Job) (job : Job) (after : List Job),
    p.jobs = before ++ job :: after ∧
    (∀ earlier ∈ before, ∃ slot, LocalState.Slot.Source p trees earlier slot) ∧
    job.txIndex = tx ∧ p.mode.owner job.kind = .scripts ∧ LocalScript.FailsAt p.scope job input cause

private theorem produceFailure_script {reason : LocalState.Error} {tx input cause}
    (mapped : produceFailure reason = .finish (.scriptExecution (.script tx input cause))) :
    ∃ job row, reason = .scripts job (.script tx cause row) ∧ row.index = input := by
  cases reason with
  | tree error => cases error <;> cases mapped
  | sapling job error => cases error <;> cases mapped
  | orchard job error => cases error <;> cases mapped
  | ironwood job error => cases error <;> cases mapped
  | header job error =>
    cases error with
    | equihash e => cases e <;> cases mapped
    | _ => cases mapped
  | commitment job error => cases error <;> cases mapped
  | localAssociation | residualAssociation => cases mapped
  | scripts job error =>
    cases error with
    | script tx' cause' row =>
      simp only [produceFailure, LocalState.Error.validation, LocalScript.Error.toHistorical,
        Failure.finish.injEq, MixedBlockValidation.Error.scriptExecution.injEq, ScriptExecution.Error.script.injEq] at mapped
      obtain ⟨rfl,atInput,rfl⟩ := mapped
      exact ⟨job,row,rfl,atInput⟩
    | _ => cases mapped

private theorem script_of_slot {p trees job failed tx cause row}
    (ran : LocalState.produceSlot p trees job = .error (.scripts failed (.script tx cause row))) :
    p.mode.owner job.kind = .scripts ∧ LocalScript.produce p.scope job = .error (.script tx cause row) := by
  unfold LocalState.produceSlot at ran
  cases owner : p.mode.owner job.kind
  case native => simp [owner,bind,Except.bind,pure,Except.pure] at ran
  case tree =>
    cases found : trees.bind (·.receipt job) <;>
      simp [owner,found,throw,throwThe,MonadExceptOf.throw,bind,Except.bind,pure,Except.pure] at ran
  case saplingRecovery =>
    cases LocalSaplingRecovery.produce p.scope.commitments.projection p.scope.prepared job <;> simp [owner] at ran
  case orchardRecovery => cases LocalOrchardRecovery.produce p.scope job <;> simp [owner] at ran
  case ironwoodRecovery => cases LocalIronwoodRecovery.produce p.scope job <;> simp [owner] at ran
  case header => cases LocalHeader.produce p.scope job <;> simp [owner] at ran
  case commitment => cases LocalCommitment.produce p.scope job <;> simp [owner] at ran
  case scripts =>
    cases h : LocalScript.produce p.scope job with
    | ok w => simp [owner,h] at ran
    | error e =>
      obtain ⟨_,rfl⟩ : job = failed ∧ e = .script tx cause row := by simpa [owner,h] using ran
      exact ⟨rfl,rfl⟩

theorem StateScriptFailure.of_produce {p reason tx input cause sha blake parent raw time}
    (source : MixedBlockValidation.PreparedSource sha blake parent raw time p.scope)
    (actual : p.produce = .error reason)
    (mapped : produceFailure reason = .finish (.scriptExecution (.script tx input cause))) :
    StateScriptFailure p tx input cause := by
  obtain ⟨faultJob,row,rfl,rfl⟩ := produceFailure_script mapped
  have reached (trees : Option (LocalTrees.Result p.scope))
      (ran : (do let slots ← p.jobs.mapM (LocalState.produceSlot p trees); pure (LocalState.Produced.mk trees slots)) =
        .error (.scripts faultJob (.script tx cause row))) : StateScriptFailure p tx row.index cause := by
    cases out : p.jobs.mapM (LocalState.produceSlot p trees) with
    | ok slots => simp [out] at ran
    | error e =>
      have eq : e = .scripts faultJob (.script tx cause row) := by simpa [out] using ran
      subst e
      obtain ⟨site,before,after,ordered,earlier,owner,bad⟩ := SourceFailureOrder.of_mapM_error
        (positive := fun j => ∃ slot, LocalState.Slot.Source p trees j slot)
        (negative := fun j (_ : LocalState.Error) =>
          p.mode.owner j.kind = .scripts ∧ LocalScript.produce p.scope j = .error (.script tx cause row))
        (fun _ slot h => ⟨slot,LocalState.produceSlot_source h⟩) (fun _ h => script_of_slot h) out
      obtain ⟨atTx,failed⟩ := LocalScript.FailsAt.of_produce source bad
      exact ⟨trees,before,site,after,ordered,earlier,atTx.symm,owner,failed⟩
  unfold LocalState.Plan.produce at actual
  cases build : p.mode.trees with
  | false => exact reached none (by simpa [build] using actual)
  | true =>
    cases trees : LocalTrees.produce p.scope with
    | error e => simp [build,trees,bind,Except.bind] at actual
    | ok value => exact reached (some value) (by simpa [build,trees,bind,Except.bind] using actual)

/-- The selected finisher returns an ordinary validation diagnostic only
after inspection of that result. A typed inspection failure supersedes it. -/
inductive FinishStop (p : Providers) (calls : Exchanges Transport) (s : World) :
    Except Failure (Except Ironwood.FinishError (Ironwood.Finished p.checkAction)) → Failure → Prop where
  | transport {f} : FinishStop p calls s (.error f) f
  | sapling {e} : FinishStop p calls s (.ok (.error (.sapling e))) (localSaplingFailure (.authorization e))
  | action {e} : FinishStop p calls s (.ok (.error (.action e))) (.localAction e)
  | validation {e t} : (calls.inspect (.error e)).run s = .ok (.ok ()) t →
      FinishStop p calls s (.ok (.error (.validation e))) (.finish e)
  | inspectValidation {e f t} : (calls.inspect (.error e)).run s = .ok (.error f) t →
      FinishStop p calls s (.ok (.error (.validation e))) f
  | inspectSuccess {a f t} : (calls.inspect (.ok a.result)).run s = .ok (.error f) t →
      FinishStop p calls s (.ok (.ok a)) f

/-- Provenance of a typed refusal, independent of the diagnostic payload. -/
inductive PreparedStage where
  | sprout | action | authorize | script | finish

/-- After a successful preparation, the next refusal comes from a reached
selected gate. The transport result of an exchange is distinct from a
negative answer by the local checker. -/
inductive PreparedGate (p : Providers) (b : Backend Transport) (x : Candidate)
    (scope : MixedBlockValidation.Prepared) (s : World) : PreparedStage → Failure → Prop where
  | sprout {e} : MixedBlockValidation.prepareSprout scope = .error e →
      PreparedGate p b x scope s .sprout (.finish e)
  | action {ready e} : MixedBlockValidation.prepareSprout scope = .ok ready →
      Ironwood.preauthorize p.checkAction p.actionMode scope = .error e →
      PreparedGate p b x scope s .action (.localAction e)
  | authorize {ready token f t} : MixedBlockValidation.prepareSprout scope = .ok ready →
      Ironwood.preauthorize p.checkAction p.actionMode scope = .ok token →
      (b.authorize scope x.receipts).run s = .ok (.error f) t →
      PreparedGate p b x scope s .authorize f
  | script {ready token calls t} : MixedBlockValidation.prepareSprout scope = .ok ready →
      Ironwood.preauthorize p.checkAction p.actionMode scope = .ok token →
      (b.authorize scope x.receipts).run s = .ok (.ok calls) t →
      p.script.check calls.receipts = false →
      PreparedGate p b x scope s .script (.finish (.scriptExecution .association))
  | finish {ready token calls t u result f} :
      MixedBlockValidation.prepareSprout scope = .ok ready →
      Ironwood.preauthorize p.checkAction p.actionMode scope = .ok token →
      (b.authorize scope x.receipts).run s = .ok (.ok calls) t →
      p.script.check calls.receipts = true →
      (Ironwood.finishPreauthorizedM p.checkAction p.actionMode p.localSapling
        calls.blake calls.history calls.note calls.sapling b.job calls.noteJob scope token calls.receipts
        (some ready)).run t = .ok result u →
      FinishStop p calls u result f →
      PreparedGate p b x scope s .finish f

/-- A later transport or inspection result cannot serve as evidence of an
earlier refusal of this same prepared checker invocation. -/
theorem PreparedGate.stage_eq {p b x scope s a d f g}
    (first : PreparedGate p b x scope s a f) (second : PreparedGate p b x scope s d g) : a = d := by
  cases first <;> cases second <;> grind

set_option maxHeartbeats 1200000 in
/-- Invert a typed return, including the actual prefix and inspection, of
the original full-local checker on the already prepared scope. -/
theorem preparedGate_of_return {p b c x scope s t u f}
    (full : p.actionMode = .fullLocal) (sprout : p.localSprout = true)
    (prepared : (prepareM b c x.source).run s = .ok (.ok (.ok scope)) t)
    (stopped : (selectedChecker p b c x).run s = .ok (.error f) u ∨
      (selectedChecker p b c x).run s = .ok (.ok (.error f)) u) :
    ∃ stage, PreparedGate p b x scope t stage f := by
  have dispatch : (p.actionMode != .native || p.localSapling.isSome) = true := by rw [full]; rfl
  change prepareM b c x.source s = _ at prepared
  simp only [selectedChecker, dispatch, ↓reduceIte, validateLocalProofsM] at stopped
  change EST.bind _ _ s = _ ∨ EST.bind _ _ s = _ at stopped
  simp only [EST.bind, prepared, ExceptT.bindCont, sprout, ↓reduceIte] at stopped
  cases hs : MixedBlockValidation.prepareSprout scope with
  | error e =>
    rcases stopped with h | h <;> simp only [Functor.map, Except.map, hs] at h
    · cases h
    · cases h
      exact ⟨_, .sprout hs⟩
  | ok ready =>
    simp only [Functor.map, Except.map, hs] at stopped
    cases ha : Ironwood.preauthorize p.checkAction p.actionMode scope with
    | error e =>
      rcases stopped with h | h <;> simp only [ha] at h
      · cases h
      · cases h
        exact ⟨_, .action hs ha⟩
    | ok token =>
      cases hc : b.authorize scope x.receipts t with
      | error e w =>
        rcases stopped with h | h <;> simp only [ha, transportBind, ExceptT.run, EST.bind, hc] at h <;> cases h
      | ok result w =>
        cases result with
        | error f' =>
          rcases stopped with h | h <;> simp only [ha, transportBind, ExceptT.run, EST.bind, hc,
            ExceptT.bindCont] at h
          · cases h
            exact ⟨_, .authorize hs ha hc⟩
          · cases h
        | ok calls =>
          cases script : p.script.check calls.receipts with
          | false =>
            rcases stopped with h | h <;> simp only [ha, transportBind, ExceptT.run, EST.bind, hc,
              ExceptT.bindCont, script] at h
            · cases h
            · cases h
              exact ⟨_, .script hs ha hc script⟩
          | true =>
            simp only [ha, transportBind, ExceptT.run, EST.bind, hc, ExceptT.bindCont, script, ↓reduceIte] at stopped
            cases hf : Ironwood.finishPreauthorizedM p.checkAction p.actionMode p.localSapling
                calls.blake calls.history calls.note calls.sapling b.job calls.noteJob scope token calls.receipts
                (some ready) w with
            | error e v =>
              rcases stopped with h | h <;> simp only [hf] at h <;> cases h
            | ok result v =>
              simp only [hf] at stopped
              cases result with
              | error f' =>
                rcases stopped with h | h <;> cases h
                exact ⟨_, .finish hs ha hc script hf .transport⟩
              | ok result =>
                cases result with
                | error f' =>
                  cases f' with
                  | sapling e =>
                    rcases stopped with h | h <;> cases h
                    exact ⟨_, .finish hs ha hc script hf .sapling⟩
                  | action e =>
                    rcases stopped with h | h <;> cases h
                    exact ⟨_, .finish hs ha hc script hf .action⟩
                  | validation e =>
                    have mapped : actionFinishFailure p.actionMode p.localSapling.isSome scope calls.receipts e = .finish e := by
                      rw [full]
                      cases e <;> rfl
                    cases hi : calls.inspect (.error e) v with
                    | error e w =>
                      rcases stopped with h | h <;> simp only [transportBind, ExceptT.run, EST.bind, hi] at h <;> cases h
                    | ok inspected w =>
                      cases inspected with
                      | error f' =>
                        rcases stopped with h | h <;> simp only [transportBind, ExceptT.run, EST.bind, hi,
                          ExceptT.bindCont] at h
                        · cases h
                          exact ⟨_, .finish hs ha hc script hf (.inspectValidation hi)⟩
                        · cases h
                      | ok _ =>
                        rcases stopped with h | h <;> simp only [transportBind, ExceptT.run, EST.bind, hi,
                          ExceptT.bindCont, mapped] at h
                        · cases h
                        · cases h
                          exact ⟨_, .finish hs ha hc script hf (.validation hi)⟩
                | ok a =>
                  cases hi : calls.inspect (.ok a.result) v with
                  | error e w =>
                    rcases stopped with h | h <;> simp only [transportBind, ExceptT.run, EST.bind, hi] at h <;> cases h
                  | ok inspected w =>
                    cases inspected with
                    | error f' =>
                      rcases stopped with h | h <;> simp only [transportBind, ExceptT.run, EST.bind, hi,
                        ExceptT.bindCont] at h
                      · cases h
                        exact ⟨_, .finish hs ha hc script hf (.inspectSuccess hi)⟩
                      · cases h
                    | ok _ =>
                      rcases stopped with h | h <;> simp only [transportBind, ExceptT.run, EST.bind, hi,
                        ExceptT.bindCont] at h <;> cases h

/-- The exception-handler entry is determined by the actual dispatch.
In particular, a modeled refusal is a successful IO return, not a fault
requiring cleanup. This relation does not specify any semantic outcome. -/
inductive DispatchFault (p : Providers) (realize : Backend Transport → Backend Transport)
    (c : Controller) (x : Candidate) (s : World) : World → Prop where
  | issue {error u} : backend p s = .error error u → DispatchFault p realize c x s u
  | check {b t error u} : backend p s = .ok b t →
      (selectedChecker p (realize b) c x).run t = .error error u → DispatchFault p realize c x s u
  | report {b t v checked error u} : backend p s = .ok b t →
      (selectedChecker p (realize b) c x).run t = .ok (.ok (.ok checked)) v →
      reportAttempt p c checked v = .error error u → DispatchFault p realize c x s u

/-- History cleanup is the only escaping IO operation in the worker's
exception handler. Capacity and other modeled failures remain typed returns.
No successful issue, authorizer, checker, or diagnostic is assumed. -/
def DispatchCleanup (p : Providers) (realize : Backend Transport → Backend Transport)
    (c : Controller) (x : Candidate) (s : World) : Prop :=
  ∀ u, DispatchFault p realize c x s u → ∃ v, p.history.stop u = .ok () v

/-- A wholly local history owner can supply cleanup via one empty-session
swap. It need not assume any process operation or worker result succeeds. -/
theorem DispatchCleanup.ofEmptyHistory {p realize c x s}
    (empty : ∀ u, DispatchFault p realize c x s u →
      ∃ v, (p.history.session.swap none : BaseIO (Option History.Session)) u = .mk none v) :
    DispatchCleanup p realize c x s := by
  intro u reached
  obtain ⟨v, swapped⟩ := empty u reached
  have lifted : (p.history.session.swap none : IO (Option History.Session)) u = .ok none v := by
    change BaseIO.toEIO (p.history.session.swap none : BaseIO (Option History.Session)) u = _
    unfold BaseIO.toEIO
    rw [swapped]
  refine ⟨v, ?_⟩
  simp only [History.Backend.stop, bind, instMonadEIO._aux_13, EST.bind, lifted]
  rfl

private theorem treeRetires (p : NoteTree.Backend) (s : World) :
    ∃ t, p.retire s = .ok () t := by
  unfold NoteTree.Backend.retire
  cases h : p.stop s with
  | ok _ t => exact ⟨t, by simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
      instMonadExceptOfEIO._aux_3, EST.tryCatch, h]⟩
  | error _ t => exact ⟨t, by simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
      instMonadExceptOfEIO._aux_3, EST.tryCatch, h]; rfl⟩

/-- The gate reached by the real dispatch, including operational stops.
Provider recovery is indexed by a witnessed IO exception and does not
classify an arbitrary failure as a checker refusal. -/
inductive DispatchReturn (p : Providers) (limit : Nat) (realize : Backend Transport → Backend Transport)
    (c : Controller) (x : Candidate) (s : World) : Except Failure (Checked c x) → Prop where
  | budget : limit ≤ c.generation → DispatchReturn p limit realize c x s (.error .attemptBudget)
  | era : p.rejectsNextEra c.active.state = true →
      DispatchReturn p limit realize c x s (.error .signatureDeployment)
  | refused {b t u f} : backend p s = .ok b t →
      ((selectedChecker p (realize b) c x).run t = .ok (.error f) u ∨
        (selectedChecker p (realize b) c x).run t = .ok (.ok (.error f)) u) →
      DispatchReturn p limit realize c x s (.error f)
  | fault {u} : DispatchFault p realize c x s u → DispatchReturn p limit realize c x s (.error .provider)
  | checked {ok} : DispatchReturn p limit realize c x s (.ok ok)

set_option maxHeartbeats 600000 in
/-- Totality and the actual reached dispatch gate, with only cleanup
of reached IO exceptions as a host premise. -/
theorem attempt_returns_reached {p limit realize c x s}
    (cleanup : DispatchCleanup p realize c x s) :
    ∃ out t, attemptWith p limit realize c x s = .ok out t ∧ DispatchReturn p limit realize c x s out := by
  by_cases room : c.generation < limit
  · cases era : p.rejectsNextEra c.active.state with
    | true => exact ⟨_, s, by simp only [attemptWith_unsupportedEra room era]; rfl, .era era⟩
    | false =>
      have recovered (u : World) (fault : DispatchFault p realize c x s u) :
          ∃ v w z, p.history.stop u = .ok () v ∧ p.note.retire v = .ok () w ∧
            p.sapling.retire w = .ok () z := by
        obtain ⟨v,a⟩ := cleanup u fault
        obtain ⟨w,b⟩ := treeRetires p.note v
        obtain ⟨z,d⟩ := treeRetires p.sapling w
        exact ⟨v,w,z,a,b,d⟩
      cases issued : backend p s with
      | error e u =>
        obtain ⟨v,w,z,a,b,d⟩ := recovered u (.issue issued)
        exact ⟨.error .provider,z,by
          simp only [attemptWith, Nat.not_le_of_lt room, era, Bool.false_eq_true, ↓reduceIte,
            bind, instMonadEIO._aux_13, EST.bind, tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
            instMonadExceptOfEIO._aux_3, EST.tryCatch, issued, a,b,d, EarlyReturn.runK, EarlyReturnT.return]
          rfl, .fault (.issue issued)⟩
      | ok backend u =>
        cases checked : (selectedChecker p (realize backend) c x).run u with
        | error e v =>
          obtain ⟨w,y,z,a,b,d⟩ := recovered v (.check issued checked)
          exact ⟨.error .provider,z,by
            simp only [attemptWith, Nat.not_le_of_lt room, era, Bool.false_eq_true, ↓reduceIte,
              bind, instMonadEIO._aux_13, EST.bind, tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
              instMonadExceptOfEIO._aux_3, EST.tryCatch, issued, checked, a,b,d,
              EarlyReturn.runK, EarlyReturnT.return]
            rfl, .fault (.check issued checked)⟩
        | ok result v =>
          cases result with
          | error f =>
            exact ⟨.error f,v,local_refusal_at room era issued (.inl checked),.refused issued (.inl checked)⟩
          | ok result =>
            cases result with
            | error f =>
              exact ⟨.error f,v,local_refusal_at room era issued (.inr checked),.refused issued (.inr checked)⟩
            | ok result =>
              cases reported : reportAttempt p c result v with
              | ok _ w => exact ⟨.ok result,w,attempt_at room era issued checked reported,.checked⟩
              | error e w =>
                obtain ⟨y,z,last,a,b,d⟩ := recovered w (.report issued checked reported)
                exact ⟨.error .provider,last,by
                  simp only [attemptWith, Nat.not_le_of_lt room, era, Bool.false_eq_true, ↓reduceIte,
                    bind, instMonadEIO._aux_13, EST.bind, tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
                    instMonadExceptOfEIO._aux_3, EST.tryCatch, issued, checked, reported, a,b,d,
                    EarlyReturn.runK, EarlyReturnT.return]
                  rfl,.fault (.report issued checked reported)⟩
  · exact ⟨.error .attemptBudget,s,by simp only [attemptWith, Nat.le_of_not_gt room, ↓reduceIte]; rfl,
      .budget (Nat.le_of_not_gt room)⟩

/-- A stop on a supported, issued, and prepared dispatch: either a named
gate of the selected checker or an actual IO exception. -/
inductive PreparedDispatchFailure (p : Providers) (realize : Backend Transport → Backend Transport)
    (c : Controller) (x : Candidate) (scope : MixedBlockValidation.Prepared) (s : World) : Failure → Prop where
  | gate {b t u stage f} : backend p s = .ok b t →
      (prepareM (realize b) c x.source).run t = .ok (.ok (.ok scope)) u →
      PreparedGate p (realize b) x scope u stage f → PreparedDispatchFailure p realize c x scope s f
  | fault {b t u error} : backend p s = .ok b t →
      (prepareM (realize b) c x.source).run t = .ok (.ok (.ok scope)) t →
      (selectedChecker p (realize b) c x).run t = .error error u →
      PreparedDispatchFailure p realize c x scope s .provider

theorem DispatchReturn.preparedFailure {p limit realize c x s b t f scope}
    (reached : DispatchReturn p limit realize c x s (.error f))
    (room : c.generation < limit) (era : p.rejectsNextEra c.active.state = false)
    (full : p.actionMode = .fullLocal) (sprout : p.localSprout = true)
    (issued : backend p s = .ok b t)
    (prepared : (prepareM (realize b) c x.source).run t = .ok (.ok (.ok scope)) t) :
    PreparedDispatchFailure p realize c x scope s f := by
  cases reached with
  | budget bound => exact (Nat.not_lt_of_ge bound room).elim
  | era failed => rw [era] at failed; cases failed
  | refused opened stopped =>
    obtain ⟨rfl,rfl⟩ := EST.Out.ok.inj (issued.symm.trans opened)
    obtain ⟨_,gate⟩ := preparedGate_of_return full sprout prepared stopped
    exact .gate issued prepared gate
  | fault fault =>
    cases fault with
    | issue failed => rw [issued] at failed; cases failed
    | check opened failed =>
      obtain ⟨rfl,rfl⟩ := EST.Out.ok.inj (issued.symm.trans opened)
      exact .fault issued prepared failed
    | report _ _ failed =>
      obtain ⟨_,reported⟩ := reportAttempt_returns (p := p) _ _
      rw [reported] at failed
      cases failed

theorem attempt_returns {p limit realize c x s}
    (cleanup : DispatchCleanup p realize c x s) :
    ∃ out t, attemptWith p limit realize c x s = .ok out t := by
  obtain ⟨out,t,run,_⟩ := attempt_returns_reached cleanup
  exact ⟨out,t,run⟩

end LocalSource

end Zcash.Runtime.Historical.BranchProbe
