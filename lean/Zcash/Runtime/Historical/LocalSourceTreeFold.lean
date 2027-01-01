module

public import Zcash.Runtime.Historical.WorkerCompletionReceiptSource
public import Zcash.Validation.Historical.LocalStateVerdicts
import all Zcash.Validation.Historical.LocalTrees

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Primitives.Historical Zcash.Validation.Historical Zcash.Validation.Historical.LocalState

private def seen (kind : JobKind) (jobs : List Job) : Bool := jobs.any fun job => job.kind == kind

private theorem jobKindBEq (a b : JobKind) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-- The selected compatibility payload is never available to a party
  supplying residual rows. It belongs to the exact tree producer. -/
theorem treeSlots {p : Plan} {out : Produced p} {tree : LocalTrees.Result p.scope} {rows residual}
    (produced : Produced.Source p out) (picked : out.trees = some tree)
    (aligned : Aligned out.slots residual rows) (shapes : ExactNativeReceiptShapes p.scope.prepared p.jobs rows)
    (trees : p.mode.trees = true) :
    ∀ row ∈ rows, LocalTrees.owns row.job.kind = true → tree.receipt row.job = some row := by
  intro row mem owned
  obtain ⟨index, hit⟩ := List.getElem?_of_mem mem
  have atJob : p.jobs[index]? = some row.job := by
    rw [← receipt_jobs_eq shapes]
    simp [List.getElem?_map, hit]
  obtain ⟨slot, atSlot, _, source⟩ := produced.slots.at atJob
  have mode : p.mode.owner row.job.kind = .tree := by
    cases k : row.job.kind <;> simp_all [LocalTrees.owns, Mode.owner]
  rw [mode] at source
  obtain ⟨other, value, eqTree, observation, localRow⟩ := source
  have sameTree : other = tree := Option.some.inj (eqTree.symm.trans picked)
  subst other
  have same := Option.some.inj (hit.symm.trans (aligned.localAt atSlot localRow))
  exact same.symm ▸ observation

private def fileTree (old : TreeState) (added : Nat) (tree : TreeState) : TreeState :=
  ⟨tree.root, tree.frontier, old.leafCount + added⟩

set_option maxHeartbeats 1000000 in
/-- Compatibility writes only the tree fields belonging to the chronological
  slots; counts still come from the original prepared source, not a row. -/
private theorem treeFold {scope : MixedBlockValidation.Prepared} {tree : LocalTrees.Result scope}
    {jobs rows sigops fold}
    (source : SourceReceiptCompletion scope.prepared jobs rows sigops fold)
    (owned : ∀ row ∈ rows, LocalTrees.owns row.job.kind = true → tree.receipt row.job = some row) :
    fold.sprout = (if seen .sproutAppend jobs then
      fileTree scope.prepared.before.sprout.current scope.prepared.sproutCommitments tree.sproutWriter
      else scope.prepared.before.sprout.current) ∧
    fold.trace = (if seen .sproutAnchorTrace jobs then tree.sprout.nativeTrace else []) ∧
    fold.sapling = (if seen .saplingAppend jobs then
      fileTree scope.prepared.before.sapling.current scope.prepared.saplingCommitments tree.sapling
      else scope.prepared.before.sapling.current) ∧
    fold.orchard = (if seen .orchardAppend jobs then
      fileTree scope.prepared.before.orchard.current scope.prepared.orchardCommitments tree.orchard
      else scope.prepared.before.orchard.current) ∧
    fold.ironwood = (if seen .ironwoodAppend jobs then
      fileTree scope.prepared.before.ironwood.current scope.prepared.ironwoodCommitments tree.ironwood
      else scope.prepared.before.ironwood.current) ∧
    fold.history = (if seen .historyAppend jobs then tree.history else none) := by
  induction jobs generalizing rows sigops fold with
  | nil =>
    cases rows with
    | nil => rw [source]; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    | cons => exact source.elim
  | cons job rest ih =>
    cases rows with
    | nil => exact source.elim
    | cons row later =>
      obtain ⟨shape, tail, laterFold, update⟩ := source
      obtain ⟨s, t, p, o, i, h⟩ := ih laterFold (fun r mem => owned r (List.mem_cons_of_mem _ mem))
      have rowAt := shape.1.1
      have read (kind : LocalTrees.owns job.kind = true) : tree.receipt job = some row :=
        rowAt ▸ owned row (List.mem_cons_self ..) (rowAt.symm ▸ kind)
      cases kind : job.kind <;>
        simp only [kind] at update <;>
        simp only [seen, List.any_cons, kind]
      all_goals first
        | have only := read (by simp [kind, LocalTrees.owns])
          simp only [LocalTrees.Result.receipt, kind, Option.some.injEq] at only
          first
          | obtain ⟨root, frontier, rootEq, bytesEq, rfl⟩ := update
            rw [← only] at rootEq bytesEq
            cases Option.some.inj rootEq
            cases Option.some.inj bytesEq
            simp [seen, jobKindBEq, fileTree, LocalTrees.baseRow, s, t, p, o, i, h]
          | obtain ⟨history, historyEq, rfl⟩ := update
            cases treeHistory : tree.history with
            | none => simp [treeHistory] at only
            | some h =>
              simp [treeHistory] at only
              rw [← only] at historyEq
              have same : h = history := Option.some.inj historyEq
              subst history
              simp [seen, jobKindBEq, s, t, p, o, i, treeHistory]
          | subst fold
            rw [← only]
            simp [seen, jobKindBEq, LocalTrees.baseRow, s, p, o, i, h]
        | subst fold
          simp [seen, jobKindBEq, s, t, p, o, i, h]

private def isStateSlot (kind : JobKind) : Bool :=
  LocalTrees.owns kind || kind == .historyAuthCommitment

private theorem proofQuiet {era tx i state block} (splits : List Zcash.Pools.Sprout.JoinSplit) :
    ((semanticJoinSplitProofJobs state block era tx i splits).filter (isStateSlot ∘ Job.kind)) = [] := by
  induction splits generalizing i with
  | nil => rfl
  | cons _ rest ih =>
    cases era <;>
      simp only [semanticJoinSplitProofJobs, List.filter_cons, Function.comp_apply, semanticBaseJob,
        show isStateSlot .phgr = false from rfl, show isStateSlot .sproutGroth16 = false from rfl,
        Bool.false_eq_true, ↓reduceIte, ih]

private theorem joinQuiet {state block era tx} (transaction : Transaction) :
    ((semanticJoinSplitJobs state block era tx transaction).filter (isStateSlot ∘ Job.kind)) = [] := by
  cases h : transaction.joinSplits <;>
    simp only [semanticJoinSplitJobs, h, List.filter_cons, Function.comp_apply, semanticBaseJob,
      show isStateSlot .joinSplitSignature = false from rfl, Bool.false_eq_true, ↓reduceIte, proofQuiet,
      List.filter_nil]

private theorem conditionalFilter (job : Job) (condition : Prop) [Decidable condition] :
    ((if condition then [job] else []).filter (isStateSlot ∘ Job.kind)) =
      (if condition ∧ isStateSlot job.kind = true then [job] else []) := by
  by_cases h : condition <;> simp [h, List.filter_cons, Function.comp_apply]

private theorem txQuiet {state block era index contexts} (txs : List Transaction) :
    (semanticTransactionJobs state block era contexts index txs).filter (isStateSlot ∘ Job.kind) = [] := by
  induction txs generalizing contexts index with
  | nil => rfl
  | cons tx rest ih =>
    simp only [semanticTransactionJobs, List.filter_cons, List.filter_append, joinQuiet, ih, Function.comp_apply,
      conditionalFilter, semanticBaseJob, show isStateSlot .scripts = false from rfl,
      show isStateSlot .sapling = false from rfl, show isStateSlot .orchardVerify = false from rfl,
      show isStateSlot .ironwoodVerify = false from rfl, show isStateSlot .coinbaseRecovery = false from rfl,
      show isStateSlot .orchardCoinbaseRecovery = false from rfl,
      show isStateSlot .ironwoodCoinbaseRecovery = false from rfl,
      Bool.false_eq_true, and_false, ↓reduceIte, List.nil_append]

private theorem seen_filter {kind jobs} (selected : isStateSlot kind = true) :
    seen kind (jobs.filter (isStateSlot ∘ Job.kind)) = seen kind jobs := by
  induction jobs with
  | nil => rfl
  | cons head rest ih =>
    cases how : head.kind == kind
    · cases keep : isStateSlot head.kind <;>
        simp only [List.filter_cons, Function.comp_apply, keep, Bool.false_eq_true, ↓reduceIte,
          show ∀ xs, seen kind (head :: xs) = ((head.kind == kind) || seen kind xs) from fun _ => rfl,
          how, Bool.false_or, ih]
    · have eq : head.kind = kind := decide_eq_true_eq.mp (by simpa only [jobKindBEq] using how)
      simp only [List.filter_cons, Function.comp_apply, eq, selected, ↓reduceIte,
        show ∀ xs, seen kind (head :: xs) = ((head.kind == kind) || seen kind xs) from fun _ => rfl,
        show (kind == kind) = true by simp [jobKindBEq], Bool.true_or]

private theorem seenSource (p : Plan) {kind} (canonical : CanonicalPlan p.scope.prepared)
    (selected : isStateSlot kind = true) :
    seen kind p.jobs = seen kind (CanonicalNativePlan p.scope.prepared.before p.scope.prepared.block
      p.scope.prepared.era p.scope.prepared.scriptContexts) := by
  rw [← seen_filter selected (jobs := p.jobs), p.filterState isStateSlot rfl rfl rfl rfl rfl,
    seen_filter selected, canonical]

private theorem no_tx_slot {state block era contexts kind} (selected : isStateSlot kind = true) :
    seen kind (semanticTransactionJobs state block era contexts 0 block.transactions) = false := by
  rw [← seen_filter selected, txQuiet]
  rfl

private theorem seen_cons (kind : JobKind) (job : Job) (jobs : List Job) :
    seen kind (job :: jobs) = ((job.kind == kind) || seen kind jobs) := rfl

private theorem seen_append (kind : JobKind) (a b : List Job) :
    seen kind (a ++ b) = (seen kind a || seen kind b) := List.any_append

private theorem seen_if (cond : Prop) [Decidable cond] (job : Job) (kind : JobKind) :
    seen kind (if cond then [job] else []) = (decide cond && (job.kind == kind)) := by
  by_cases h : cond <;> simp [seen, h]

private theorem seen_unless (cond : Prop) [Decidable cond] (job : Job) (kind : JobKind) :
    seen kind (if cond then [] else [job]) = (!decide cond && (job.kind == kind)) := by
  by_cases h : cond <;> simp [seen, h]

private theorem nilDecide {α : Type} (xs : List α) : decide (xs = []) = xs.isEmpty := by
  cases xs <;> rfl

private theorem seen_by_policy {p : Plan} (canonical : CanonicalPlan p.scope.prepared) :
    seen .sproutAppend p.jobs = true ∧
    seen .sproutAnchorTrace p.jobs = !(semanticAllJoinSplits p.scope.prepared.block.transactions).isEmpty ∧
    seen .saplingAppend p.jobs = p.scope.prepared.effective.sapling.active ∧
    seen .orchardAppend p.jobs = p.scope.prepared.era.hasOrchard ∧
    seen .ironwoodAppend p.jobs = p.scope.prepared.era.hasIronwood ∧
    seen .historyAppend p.jobs = p.scope.prepared.effective.history.required ∧
    seen .historyAuthCommitment p.jobs =
      decide (p.scope.prepared.effective.headerRoot = .historyAndAuthorization) := by
  have all (kind) (slot : isStateSlot kind = true) :
      seen kind p.jobs = seen kind
        (CanonicalNativePlan p.scope.prepared.before p.scope.prepared.block p.scope.prepared.era
          p.scope.prepared.scriptContexts) := seenSource p canonical slot
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [all _ rfl] <;>
    simp [CanonicalNativePlan, seen_cons, seen_append, seen_if, seen_unless, no_tx_slot,
      jobKindBEq, isStateSlot, LocalTrees.owns, semanticBaseJob, Prepared.effective, List.isEmpty_eq_false_iff,
      show ∀ k, seen k [] = false from fun _ => rfl]
  all_goals first | rfl | exact nilDecide _ | cases p.scope.prepared.era <;> rfl

private theorem sproutWriterCount {scope} {tree : LocalTrees.Result scope} :
    tree.sproutWriter.leafCount = tree.sprout.current.leafCount := by
  have made := tree.sproutWriterEq
  unfold MixedBlockValidation.sproutNativeCurrent at made
  cases hr : tree.sproutReady.result.rows with
  | cons _ _ =>
    rw [hr] at made
    exact congrArg TreeState.leafCount (Option.some.inj made).symm
  | nil =>
    rw [hr] at made
    cases h : SproutConstruction.readTree tree.sproutReady.result.current with
    | error e => simp [h, Except.toOption] at made
    | ok frontier =>
      simp only [h, Except.toOption, Option.map_some, Option.some.injEq] at made
      have count := congrArg TreeState.leafCount made
      exact count.symm

private theorem fileTree_eq {old next : TreeState} {delta : Nat}
    (count : next.leafCount = old.leafCount + delta) : fileTree old delta next = next := by
  cases next
  simp_all [fileTree]

private theorem inactiveSapling {scope tree} (source : LocalTrees.SaplingSource scope tree)
    (inactive : scope.prepared.effective.sapling.active = false) :
    tree = scope.prepared.before.sapling.current := by
  obtain ⟨input, origin, built⟩ := source
  exact (SaplingTreeValidation.build_empty (origin.inactive inactive).2 built).trans origin.parent

private theorem inactiveTrace {scope} {tree : LocalTrees.Result scope}
    (source : LocalTrees.Source scope tree)
    (noJoins : (semanticAllJoinSplits scope.prepared.block.transactions).isEmpty = true) :
    tree.sprout.nativeTrace = [] := by
  have absent : SproutSource.fromOriginal scope.commitments.projection = [] := by
    apply List.map_eq_nil_iff.mp
    rw [source.sprout.triples]
    exact List.isEmpty_iff.mp noJoins
  have empty := source.sprout.trace
  rw [absent] at empty
  have nil {rows} (t : SproutConstruction.TraceSource scope.prepared.before.sprout none ∅ [] rows) :
      rows = [] := by cases t; rfl
  simp [SproutConstruction.Result.nativeTrace, nil empty]

/-- All six state-producer fields in the exact compatibility fold are those
  of the original local tree realization. Inactive and absent jobs take
  their canonical defaults instead of a synthetic slot. -/
theorem treeFoldExact {p : Plan} {tree : LocalTrees.Result p.scope} {rows fold}
    (canonical : CanonicalPlan p.scope.prepared)
    (trees : LocalTrees.Source p.scope tree)
    (folded : SourceReceiptCompletion p.scope.prepared p.jobs rows 0 fold)
    (owned : ∀ row ∈ rows, LocalTrees.owns row.job.kind = true → tree.receipt row.job = some row) :
    fold.sprout = tree.sproutWriter ∧ fold.trace = tree.sprout.nativeTrace ∧ fold.sapling = tree.sapling ∧
      fold.orchard = tree.orchard ∧ fold.ironwood = tree.ironwood ∧ fold.history = tree.history := by
  obtain ⟨sprout, trace, sapling, orchard, ironwood, history, _⟩ := seen_by_policy canonical
  obtain ⟨sEq, tEq, pEq, oEq, iEq, hEq⟩ := treeFold folded owned
  rw [sprout] at sEq
  rw [trace] at tEq
  rw [sapling] at pEq
  rw [orchard] at oEq
  rw [ironwood] at iEq
  rw [history] at hEq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Bool.true_eq, ↓reduceIte, fileTree_eq (sproutWriterCount.trans trees.sproutCount)] using sEq
  · cases h : (semanticAllJoinSplits p.scope.prepared.block.transactions).isEmpty
    · simpa [h] using tEq
    · simpa [h, inactiveTrace trees h] using tEq
  · cases h : p.scope.prepared.effective.sapling.active
    · simpa [h, inactiveSapling trees.sapling h] using pEq
    · simpa [h, fileTree_eq trees.sapling.count] using pEq
  · cases h : p.scope.prepared.era.hasOrchard
    · have kept : tree.orchard = p.scope.prepared.before.orchard.current := by
        simpa [LocalTrees.ActionSource, NoteTreeValidation.Pool.parent, NoteTreeValidation.Pool.active, h] using trees.orchard
      simpa [h, kept] using oEq
    · obtain ⟨_, _, _, count, _⟩ := trees.orchard.cache h
      have count' : tree.orchard.leafCount = p.scope.prepared.before.orchard.current.leafCount +
          p.scope.prepared.orchardCommitments := count
      rw [if_pos h, fileTree_eq count'] at oEq
      exact oEq
  · cases h : p.scope.prepared.era.hasIronwood
    · have kept : tree.ironwood = p.scope.prepared.before.ironwood.current := by
        simpa [LocalTrees.ActionSource, NoteTreeValidation.Pool.parent, NoteTreeValidation.Pool.active, h] using trees.ironwood
      simpa [h, kept] using iEq
    · obtain ⟨_, _, _, count, _⟩ := trees.ironwood.cache h
      have count' : tree.ironwood.leafCount = p.scope.prepared.before.ironwood.current.leafCount +
          p.scope.prepared.ironwoodCommitments := count
      rw [if_pos h, fileTree_eq count'] at iEq
      exact iEq
  · rw [← trees.history.presence] at hEq
    cases h : tree.history <;> simpa [h] using hEq

private theorem noCommitment {prepared jobs rows initial fold}
    (absent : seen .historyAuthCommitment jobs = false)
    (folded : SourceReceiptCompletion prepared jobs rows initial fold) :
    fold.blockCommitment = none := by
  induction jobs generalizing rows initial fold with
  | nil =>
    cases rows with
    | nil => rw [folded]
    | cons => exact folded.elim
  | cons job jobs ih =>
    cases rows with
    | nil => exact folded.elim
    | cons row rest =>
      obtain ⟨_, tail, later, update⟩ := folded
      have off : (job.kind == .historyAuthCommitment) = false ∧ seen .historyAuthCommitment jobs = false := by
        simpa [seen_cons] using absent
      have value := ih off.2 later
      cases kind : job.kind <;> simp only [kind] at update off
      all_goals first
        | exact Bool.noConfusion (show true = false from off.1)
        | rw [update]; exact value
        | obtain ⟨_, _, _, _, rfl⟩ := update; exact value
        | obtain ⟨_, _, rfl⟩ := update; exact value

theorem foldNoCommitment {p : Plan} {rows fold}
    (canonical : CanonicalPlan p.scope.prepared)
    (header : p.scope.prepared.effective.headerRoot ≠ .historyAndAuthorization)
    (folded : SourceReceiptCompletion p.scope.prepared p.jobs rows 0 fold) :
    fold.blockCommitment = none := by
  exact noCommitment (by simp [(seen_by_policy canonical).2.2.2.2.2.2, header]) folded

end Zcash.Runtime.Historical.BranchProbe.LocalSource
