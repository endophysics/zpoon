module

public import Zcash.Runtime.Historical.LocalLateDispatch
public import Zcash.Runtime.Historical.LocalIndexedRejectionRecovery
public import Zcash.Validation.Historical.LocalOriginalFailuresState
import all Zcash.Validation.Historical.LocalStateExec
import all Zcash.Validation.Historical.LocalStateSchedule
import all Zcash.Validation.Historical.LocalHeaderProofs

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical Zcash.Primitives.Historical

/-- The noncontextual rule on the original header and transaction tree. A
missing verifier is not an invalid Equihash solution. -/
inductive HeaderObligation (scope : MixedBlockValidation.Prepared) : HeaderFailure → Prop where
  | equihash : (∃ p, ConcreteEquihash.selected scope.prepared.before.profile = some p) →
      ¬ LocalHeader.ViewSolution scope.prepared.before.profile scope.commitments.projection.view.header →
      HeaderObligation scope .equihash
  | proofOfWork : (¬ ∃ t, LocalHeader.TargetSource scope.prepared.before.profile.consensus.pow.powLimit
      scope.prepared.block.nBits scope.prepared.block.hash t) → HeaderObligation scope .proofOfWork
  | merkle : scope.commitments.transactionTree.root ≠ scope.prepared.block.merkleRoot →
      HeaderObligation scope .merkle
  | mutated : scope.commitments.transactionTree.root = scope.prepared.block.merkleRoot →
      scope.commitments.transactionTree.mutated = true → HeaderObligation scope .mutated

private theorem headerFault {scope job err r}
    (failed : LocalHeader.produce scope job = .error err)
    (mapped : produceFailure (.header job err) = .localHeader r) :
    LocalHeader.Bound scope job ∧ HeaderObligation scope r := by
  have bound : LocalHeader.Bound scope job := by
    by_contra no
    have same : LocalHeader.Error.association = err := by
      simpa [LocalHeader.produce, no, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] using failed
    subst err
    cases mapped
  refine ⟨bound,?_⟩
  have observed : LocalHeader.observe scope.prepared.before.profile scope.prepared.block
      scope.commitments.projection.view scope.commitments.transactionTree = .error err := by
    cases made : LocalHeader.observe scope.prepared.before.profile scope.prepared.block
        scope.commitments.projection.view scope.commitments.transactionTree with
    | error e =>
      have same : e = err := by
        simpa [LocalHeader.produce, bound, made, bind, Except.bind] using failed
      exact congrArg Except.error same
    | ok w => simp [LocalHeader.produce, bound, made, bind, Except.bind, pure, Except.pure] at failed
  unfold LocalHeader.observe at observed
  cases solution : ConcreteEquihash.checkView scope.prepared.before.profile scope.commitments.projection.view.header with
  | error bad =>
    have same : err = .equihash bad := by simpa [solution, bind, Except.bind, Except.mapError] using observed.symm
    subst err
    cases bad with
    | unsupportedProfile => cases mapped
    | invalidSolution =>
      cases mapped
      refine .equihash ?_ (fun good => ?_)
      · cases q : ConcreteEquihash.selected scope.prepared.before.profile with
        | none => simp [ConcreteEquihash.checkView, q, throw, throwThe, MonadExceptOf.throw] at solution
        | some p => exact ⟨p,rfl⟩
      · obtain ⟨contradiction, ok⟩ := LocalHeader.checkView_iff.mpr good
        cases solution.symm.trans ok
    | _ => cases mapped
  | ok p =>
    cases target : LocalHeader.checkTarget scope.prepared.before.profile.consensus.pow.powLimit
        scope.prepared.block.nBits scope.prepared.block.hash with
    | error bad =>
      have same : bad = err := by simpa [solution, target, bind, Except.bind, Except.mapError] using observed
      subst bad
      have kind : err = .proofOfWork := by
        unfold LocalHeader.checkTarget at target
        split at target
        · exact (Except.error.inj target).symm
        · split at target
          · cases target
          · exact (Except.error.inj target).symm
      subst err
      cases mapped
      exact .proofOfWork (fun ⟨_,good⟩ => by cases target.symm.trans (LocalHeader.checkTarget_iff.mpr good))
    | ok targetValue =>
      cases root : LocalHeader.checkMerkle scope.prepared.block.merkleRoot scope.commitments.transactionTree with
      | ok u => cases u; simp [root, solution, target, bind, Except.bind, pure, Except.pure, Except.mapError] at observed
      | error bad =>
        have same : bad = err := by simpa [root, solution, target, bind, Except.bind, Except.mapError] using observed
        subst bad
        unfold LocalHeader.checkMerkle at root
        split at root
        · cases Except.error.inj root
          cases mapped
          exact .merkle (by assumption)
        · rename_i same
          split at root
          · cases Except.error.inj root
            cases mapped
            exact .mutated (Classical.not_not.mp same) (by assumption)
          · cases root

private theorem mappedHeader {reason r} (mapped : produceFailure reason = .localHeader r) :
    ∃ job err, reason = .header job err := by
  unfold produceFailure at mapped
  split at mapped <;> try contradiction
  all_goals exact ⟨_,_,rfl⟩

/-- The physical state-owner schedule points to the exact original header
job and source obligation, not just the adapter's diagnostic. -/
def IndexedHeaderFailure (p : LocalState.Plan) (r : HeaderFailure) : Prop :=
  ∃ (trees : Option (LocalTrees.Result p.scope)) (before : List Job) (job : Job) (after : List Job),
    p.jobs = before ++ job :: after ∧
    (∀ earlier ∈ before, ∃ slot, LocalState.Slot.Source p trees earlier slot) ∧
    p.mode.owner job.kind = .header ∧ LocalHeader.Bound p.scope job ∧ HeaderObligation p.scope r

private theorem headerSlot {p trees job failed err}
    (error : LocalState.produceSlot p trees job = .error (.header failed err)) :
    job = failed ∧ p.mode.owner job.kind = .header ∧ LocalHeader.produce p.scope job = .error err := by
  unfold LocalState.produceSlot at error
  cases owner : p.mode.owner job.kind
  case native => simp [owner,bind,Except.bind,pure,Except.pure] at error
  case tree =>
    cases found : trees.bind (·.receipt job) <;>
      simp [owner,found,throw,throwThe,MonadExceptOf.throw,bind,Except.bind,pure,Except.pure] at error
  case saplingRecovery => cases LocalSaplingRecovery.produce p.scope.commitments.projection p.scope.prepared job <;> simp [owner] at error
  case orchardRecovery => cases LocalOrchardRecovery.produce p.scope job <;> simp [owner] at error
  case ironwoodRecovery => cases LocalIronwoodRecovery.produce p.scope job <;> simp [owner] at error
  case commitment => cases LocalCommitment.produce p.scope job <;> simp [owner] at error
  case scripts => cases LocalScript.produce p.scope job <;> simp [owner] at error
  case header =>
    cases ran : LocalHeader.produce p.scope job with
    | ok w => simp [owner,ran] at error
    | error e =>
      obtain ⟨rfl,rfl⟩ : job = failed ∧ e = err := by simpa [owner,ran] using error
      exact ⟨rfl,rfl,rfl⟩

theorem IndexedHeaderFailure.of_produce {p reason r} (actual : p.produce = .error reason)
    (mapped : produceFailure reason = .localHeader r) : IndexedHeaderFailure p r := by
  obtain ⟨faultJob,e,rfl⟩ := mappedHeader mapped
  have reached (trees : Option (LocalTrees.Result p.scope))
      (ran : (do let slots ← p.jobs.mapM (LocalState.produceSlot p trees); pure (LocalState.Produced.mk trees slots)) =
        .error (.header faultJob e)) : IndexedHeaderFailure p r := by
    cases out : p.jobs.mapM (LocalState.produceSlot p trees) with
    | ok slots => simp [out, bind, Except.bind, pure, Except.pure] at ran
    | error reason =>
      have eq : reason = .header faultJob e := by simpa [out, bind, Except.bind] using ran
      subst reason
      obtain ⟨site,before,after,ordered,earlier,rfl,owner,bad⟩ := SourceFailureOrder.of_mapM_error
        (positive := fun j => ∃ slot, LocalState.Slot.Source p trees j slot)
        (negative := fun j (_ : LocalState.Error) => j = faultJob ∧ p.mode.owner j.kind = .header ∧
          LocalHeader.produce p.scope j = .error e)
        (fun _ slot h => ⟨slot,LocalState.produceSlot_source h⟩) (fun _ h => headerSlot h) out
      exact ⟨trees,before,site,after,ordered,earlier,owner,headerFault bad mapped⟩
  unfold LocalState.Plan.produce at actual
  cases build : p.mode.trees with
  | false => exact reached none (by simpa [build] using actual)
  | true =>
    cases trees : LocalTrees.produce p.scope with
    | error err => simp [build,trees,bind,Except.bind,Except.mapError] at actual
    | ok value => exact reached (some value) (by simpa [build,trees,bind,Except.bind] using actual)

private theorem reachedSlot {p : LocalState.Plan} {reason : LocalState.Error}
    (actual : p.produce = .error reason) (notTree : ∀ e, reason ≠ .tree e) :
    ∃ (trees : Option (LocalTrees.Result p.scope)) (before : List Job) (job : Job) (after : List Job),
      p.jobs = before ++ job :: after ∧
      (∀ j ∈ before, ∃ slot, LocalState.Slot.Source p trees j slot) ∧
      LocalState.produceSlot p trees job = .error reason := by
  have reached (trees : Option (LocalTrees.Result p.scope))
      (ran : (do let slots ← p.jobs.mapM (LocalState.produceSlot p trees); pure (LocalState.Produced.mk trees slots)) =
        .error reason) :
      ∃ (before : List Job) (job : Job) (after : List Job), p.jobs = before ++ job :: after ∧
        (∀ j ∈ before, ∃ slot, LocalState.Slot.Source p trees j slot) ∧
        LocalState.produceSlot p trees job = .error reason := by
    cases out : p.jobs.mapM (LocalState.produceSlot p trees) with
    | ok slots => simp [out, bind, Except.bind, pure, Except.pure] at ran
    | error err =>
      have same : err = reason := by simpa [out, bind, Except.bind] using ran
      subst err
      obtain ⟨site,before,after,ordered,prior,failed⟩ := SourceFailureOrder.of_mapM_error
        (positive := fun j => ∃ slot, LocalState.Slot.Source p trees j slot)
        (negative := fun j e => LocalState.produceSlot p trees j = .error e)
        (fun _ slot h => ⟨slot,LocalState.produceSlot_source h⟩) (fun _ h => h) out
      exact ⟨before,site,after,ordered,prior,failed⟩
  unfold LocalState.Plan.produce at actual
  cases build : p.mode.trees with
  | false => exact ⟨none,reached none (by simpa [build] using actual)⟩
  | true =>
    cases trees : LocalTrees.produce p.scope with
    | error err =>
      have same : .tree err = reason := by simpa [build,trees,bind,Except.bind,Except.mapError] using actual
      exact (notTree err same.symm).elim
    | ok value => exact ⟨some value,reached (some value) (by simpa [build,trees,bind,Except.bind] using actual)⟩

theorem noGenesisInStateProducer {p : LocalState.Plan} {job reason}
    (failed : p.produce = .error (.header job (.genesis reason))) : False := by
  obtain ⟨trees,_,site,_,_,_,wrong⟩ := reachedSlot failed (fun _ h => by cases h)
  obtain ⟨_,_,header⟩ := headerSlot wrong
  unfold LocalHeader.produce at header
  by_cases bound : LocalHeader.Bound p.scope site
  · simp only [bound, bind, Except.bind, pure, Except.pure] at header
    cases checked : LocalHeader.observe p.scope.prepared.before.profile p.scope.prepared.block
        p.scope.commitments.projection.view p.scope.commitments.transactionTree with
    | ok _ => simp [checked] at header
    | error e =>
      have same : e = .genesis reason := by simpa [checked] using header
      rw [same] at checked
      let scope := p.scope
      cases solution : ConcreteEquihash.checkView scope.prepared.before.profile scope.commitments.projection.view.header with
      | error e => simp [scope, LocalHeader.observe, solution, bind, Except.bind, Except.mapError] at checked
      | ok s =>
        cases target : LocalHeader.checkTarget scope.prepared.before.profile.consensus.pow.powLimit
            scope.prepared.block.nBits scope.prepared.block.hash with
        | error e =>
          have same : e = .genesis reason := by
            simpa [scope, LocalHeader.observe, solution, target, bind, Except.bind, Except.mapError] using checked
          rw [same] at target
          unfold LocalHeader.checkTarget at target
          split at target
          · cases Except.error.inj target
          · split at target
            · cases target
            · cases Except.error.inj target
        | ok pow =>
          cases merkle : LocalHeader.checkMerkle scope.prepared.block.merkleRoot scope.commitments.transactionTree with
          | ok _ => simp [scope,LocalHeader.observe,solution,target,merkle,bind,Except.bind,pure,Except.pure,Except.mapError] at checked
          | error e =>
            have same : e = .genesis reason := by
              simpa [scope,LocalHeader.observe,solution,target,merkle,bind,Except.bind,Except.mapError] using checked
            rw [same] at merkle
            unfold LocalHeader.checkMerkle at merkle
            split at merkle
            · cases Except.error.inj merkle
            · split at merkle
              · cases Except.error.inj merkle
              · cases merkle
  · simp [bound, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at header

private theorem slotRecovery {p trees job reason stop}
    (found : LocalState.produceSlot p trees job = .error reason)
    (mapped : produceFailure reason = .localRecovery stop)
    (semantic : stop.contractFailure = false) :
    LocalOriginalFailuresState.AtSlot p job (.localRecovery stop) := by
  unfold LocalState.produceSlot at found
  cases owner : p.mode.owner job.kind
  case native => simp [owner,bind,Except.bind,pure,Except.pure] at found
  case tree =>
    cases row : trees.bind (·.receipt job) with
    | some row => simp [owner,row,bind,Except.bind,pure,Except.pure] at found
    | none =>
      have same : reason = .localAssociation job := by
        simpa [owner,row,throw,throwThe,MonadExceptOf.throw,bind,Except.bind,pure,Except.pure] using found.symm
      subst reason
      cases mapped
  case saplingRecovery =>
    cases made : LocalSaplingRecovery.produce p.scope.commitments.projection p.scope.prepared job with
    | ok _ => simp [owner,made] at found
    | error e =>
      have same : reason = .sapling job e := by simpa [owner,made] using found.symm
      subst reason
      cases e with
      | source => cases mapped
      | note index bad => cases mapped; exact .sapling owner (.of_produce made) semantic
  case orchardRecovery =>
    cases made : LocalOrchardRecovery.produce p.scope job with
    | ok _ => simp [owner,made] at found
    | error e =>
      have same : reason = .orchard job e := by simpa [owner,made] using found.symm
      subst reason
      cases e with
      | source => cases mapped
      | note index bad => cases mapped; exact .orchard owner (.of_produce made) semantic
  case ironwoodRecovery =>
    cases made : LocalIronwoodRecovery.produce p.scope job with
    | ok _ => simp [owner,made] at found
    | error e =>
      have same : reason = .ironwood job e := by simpa [owner,made] using found.symm
      subst reason
      cases e with
      | source => cases mapped
      | note index bad => cases mapped; exact .ironwood owner (.of_produce made) semantic
  case header =>
    cases made : LocalHeader.produce p.scope job with
    | ok _ => simp [owner,made] at found
    | error e =>
      have same : reason = .header job e := by simpa [owner,made] using found.symm
      subst reason
      cases e with
      | equihash e => cases e <;> cases mapped
      | _ => cases mapped
  case scripts =>
    cases made : LocalScript.produce p.scope job with
    | ok _ => simp [owner,made] at found
    | error e =>
      have same : reason = .scripts job e := by simpa [owner,made] using found.symm
      subst reason
      cases mapped
  case commitment =>
    cases made : LocalCommitment.produce p.scope job with
    | ok _ => simp [owner,made] at found
    | error e =>
      have same : reason = .commitment job e := by simpa [owner,made] using found.symm
      subst reason
      cases e <;> cases mapped

/-- Exact failed recovery at the selected state job, preserving the original
output/Action ordinal and primitive stop, with only the strictly earlier
state slots interpreted. -/
def IndexedRecoveryFailure (p : LocalState.Plan) (stop : RecoveryFailure) : Prop :=
  ∃ (trees : Option (LocalTrees.Result p.scope)) (before : List Job) (job : Job) (after : List Job),
    p.jobs = before ++ job :: after ∧
    (∀ earlier ∈ before, ∃ slot, LocalState.Slot.Source p trees earlier slot) ∧
    LocalOriginalFailuresState.AtSlot p job (.localRecovery stop)

theorem IndexedRecoveryFailure.of_produce {p reason stop} (actual : LocalState.Plan.produce p = .error reason)
    (mapped : produceFailure reason = .localRecovery stop) (semantic : stop.contractFailure = false) :
    IndexedRecoveryFailure p stop := by
  obtain ⟨trees,before,job,after,order,prior,bad⟩ := reachedSlot actual (fun e h => by rw [h] at mapped; cases mapped)
  exact ⟨trees,before,job,after,order,prior,slotRecovery bad mapped semantic⟩

private theorem notTreeSlot {p trees job e}
    (failed : LocalState.produceSlot p trees job = .error (.tree e)) : False := by
  unfold LocalState.produceSlot at failed
  cases owner : p.mode.owner job.kind
  case native => simp [owner,bind,Except.bind,pure,Except.pure] at failed
  case tree =>
    cases found : trees.bind (·.receipt job) <;>
      simp [owner,found,throw,throwThe,MonadExceptOf.throw,bind,Except.bind,pure,Except.pure] at failed
  case saplingRecovery => cases LocalSaplingRecovery.produce p.scope.commitments.projection p.scope.prepared job <;> simp [owner] at failed
  case orchardRecovery => cases LocalOrchardRecovery.produce p.scope job <;> simp [owner] at failed
  case ironwoodRecovery => cases LocalIronwoodRecovery.produce p.scope job <;> simp [owner] at failed
  case commitment => cases LocalCommitment.produce p.scope job <;> simp [owner] at failed
  case scripts => cases LocalScript.produce p.scope job <;> simp [owner] at failed
  case header => cases LocalHeader.produce p.scope job <;> simp [owner] at failed

private theorem treeProducerFault {p : LocalState.Plan} {e} (failed : p.produce = .error (.tree e)) :
    LocalTrees.produce p.scope = .error e := by
  have notFromSlots (trees : Option (LocalTrees.Result p.scope))
      (bad : (do let slots ← p.jobs.mapM (LocalState.produceSlot p trees); pure (LocalState.Produced.mk trees slots)) =
        .error (.tree e)) : False := by
    cases h : p.jobs.mapM (LocalState.produceSlot p trees) with
    | ok _ => simp [h,bind,Except.bind,pure,Except.pure] at bad
    | error err =>
      have same : err = .tree e := by simpa [h,bind,Except.bind] using bad
      obtain ⟨_,_,_,_,_,found⟩ := SourceFailureOrder.of_mapM_error
        (positive := fun _ => True) (negative := fun j e => LocalState.produceSlot p trees j = .error e)
        (fun _ _ _ => trivial) (fun _ h => h) (same ▸ h)
      exact notTreeSlot found
  unfold LocalState.Plan.produce at failed
  cases trees : p.mode.trees with
  | false => exact (notFromSlots none (by simpa [trees] using failed)).elim
  | true =>
    cases actual : LocalTrees.produce p.scope with
    | error err =>
      have same : err = e := by simpa [trees,actual,bind,Except.bind,Except.mapError] using failed
      exact congrArg Except.error same
    | ok value =>
      exact (notFromSlots (some value) (by simpa [trees,actual,bind,Except.bind,Except.mapError] using failed)).elim

private theorem treeHistoryNoSprout {prepared roots e}
    (failed : LocalTrees.buildHistory prepared roots = .error (.sprout e)) : False := by
  unfold LocalTrees.buildHistory at failed
  simp only [bind,Except.bind,Except.mapError] at failed
  repeat' first
    | (cases failed; done)
    | (rename_i e h; split at h <;> cases h; cases Except.error.inj failed)
    | split at failed

private theorem treeSproutFault {scope tx js}
    (failed : LocalTrees.produce scope = .error (.sprout (.unknownAnchor tx js))) :
    ConcreteSprout.prepare scope = .error (.unknownAnchor tx js) := by
  unfold LocalTrees.produce at failed
  cases prepare : ConcreteSprout.prepare scope with
  | error e => simpa [prepare,bind,Except.bind,Except.mapError] using failed
  | ok ready =>
    simp only [prepare, Except.mapError,bind,Except.bind,pure,Except.pure] at failed
    have impossible : False := by
      repeat' first
        | contradiction
        | (cases Except.error.inj failed; done)
        | (rename_i e h; have actual := h; rw [Except.error.inj failed] at actual; exact treeHistoryNoSprout actual)
        | (rename_i e h; split at h <;> cases h; cases Except.error.inj failed)
        | split at failed
    exact impossible.elim

theorem unknownSprout_of_state_produce {p : LocalState.Plan} {tx js}
    (failed : p.produce = .error (.tree (.sprout (.unknownAnchor tx js)))) :
    UnknownSproutAnchor p.scope tx js :=
  UnknownSproutAnchor.of_prepare (by simp [MixedBlockValidation.prepareSprout, treeSproutFault (treeProducerFault failed), Except.mapError])

end Zcash.Runtime.Historical.BranchProbe.LocalSource
