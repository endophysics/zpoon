module

public import Zcash.Validation.Historical.MixedBlockValidationProofs
public import Zcash.Validation.Historical.MixedBlockCommitmentsProofs
public import Zcash.Validation.Historical.NoteTreeValidationProofs
import all Zcash.Validation.Historical.Exec
import all Zcash.Validation.Historical.MixedBlockValidationExec

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.HistoricalPrepare
open Zcash.Types Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Network.Historical Zcash.Upgrades.Historical
open Zcash.Pools.Orchard.Historical (actionCount hasInputs)
open Zcash.Commitments
open Zcash.Accounting.Historical (CheckedReward)

/-- Source geometry and exact canonical contents of the two commitment trees.
The definition has no success premise for a decoder or a staged batch. -/
def Framed (sha : Sha256.Interpretation) (cursor : Zcash.Encoding.Fields.Cursor)
    (r : MixedBlockCommitments.Result) : Prop :=
  ∃ plan : MixedBlockProjection.Plan,
    Zcash.Block.Supported.ViewWireSpec cursor plan.view {cursor with position := cursor.limit} ∧
    plan.Framed ∧ 0 < plan.view.transactions.length ∧
    plan.view.transactions.length ≤ MixedBlockCommitments.maxPaddedLeaves ∧
    r.projection = plan.project sha Blake2b256.Model.hash ∧
    r.transactionTree = TransactionMerkle.reduce sha r.projection.transactionLeaves ∧
    r.authorizationRoot = AuthorizationMerkle.reduceNodes Blake2b256.Model.hash
      (AuthorizationMerkle.paddedLeaves r.projection.authorizationLeaves)

open MixedBlockCommitments in
theorem Framed.decode {sha cursor r} (h : Framed sha cursor r) :
    decodeExact sha Blake2b256.Model.hash cursor = .ok r := by
  obtain ⟨plan,wire,framed,positive,bound,projection,transactions,authorization⟩ := h
  have planned := MixedBlockProjection.planExact_complete wire framed
  have projected := MixedBlockProjection.planExact_project_source sha Blake2b256.Model.hash planned
  have size := projected.authorizationLeaves_length
  have allowed : AuthorizationMerkle.paddedLength r.projection.authorizationLeaves ≤ maxPaddedLeaves := by
    apply paddedLength_le
    rw [projection,size]
    exact bound
  have entries : r.projection.authorizationLeaves ≠ [] := by
    intro empty
    rw [projection] at empty
    rw [empty,List.length_nil] at size
    exact (Nat.ne_of_gt positive) size.symm
  have reduced : AuthorizationMerkle.reduce Blake2b256.Model.hash r.projection.authorizationLeaves
      maxPaddedLeaves = .ok r.authorizationRoot := by
    simp [AuthorizationMerkle.reduce,entries,allowed,authorization]
  have count : checkCount plan.view.transactions.length = .ok () := by
    simp [checkCount,Nat.ne_of_gt positive,Nat.not_lt_of_ge bound]
  simp only [decodeExact,planned,count,fromProjection,← projection,reduced,Except.mapError,bind,
    Except.bind,pure,Except.pure,← transactions]

/-- Ordered resolved transactions. Each ordinary step consumes the exact
prior UTXOs, nullifiers, pool deltas, fee total and Script contexts. -/
inductive FoldSteps (state : State) (selected : Policy) (time : Nat) :
    Fold → List Transaction → Fold → Prop where
  | nil : FoldSteps state selected time folded [] folded
  | next (step : applyOrdinary state selected (state.height + 1) time before tx = .ok middle)
      (rest : FoldSteps state selected time middle txs folded) :
      FoldSteps state selected time before (tx :: txs) folded

theorem FoldSteps.run {state selected time before txs folded}
    (steps : FoldSteps state selected time before txs folded) :
    applyOrdinaries state selected (state.height + 1) time before txs = .ok folded := by
  induction steps with
  | nil => rfl
  | next step _ ih => simp only [applyOrdinaries,step,bind,Except.bind,ih]

def initialFold (s : State) (cb : Transaction) (o i : HashSet) : Fold :=
  let (table,value) := addOutputs cb (s.height + 1) true 0 s.utxos 0 cb.outputs (by simpa using cb.outputsBounded)
  ordinaryFoldAfterCoinbase s cb table value o i

/-- Source preparation reads back the same per-transaction fold everywhere,
including the canonical native job plan. It cannot invent a candidate UTXO
map by changing only the checked scope and the claimed after-image. -/
def assembled (s : State) (b : Block) (era : Era) (f : Fold) (r : CheckedReward) : Prepared :=
  { block := b, before := s, era, candidateUtxos := f.utxos
    candidateSproutNullifiers := f.sproutNullifiers, candidateSaplingNullifiers := f.saplingNullifiers
    scriptContexts := f.contextsRev.reverse, feeTotal := f.fees, deferredNetChange := r.deferredNetChange
    sproutDelta := f.sproutValueDelta, saplingDelta := f.saplingValueDelta, transparentDelta := f.transparentValueDelta
    sproutCommitments := (allJoinSplits b.transactions).length * 2
    saplingCommitments := b.transactions.foldl (fun n tx => n + tx.saplingCommitments.length) 0
    jobs := CanonicalNativePlan s b era f.contextsRev.reverse
    candidateOrchardNullifiers := f.orchardNullifiers, orchardDelta := f.orchardValueDelta
    orchardCommitments := b.transactions.foldl (fun n tx => n + actionCount tx.orchard) 0
    candidateIronwoodNullifiers := f.ironwoodNullifiers, ironwoodDelta := f.ironwoodValueDelta
    ironwoodCommitments := b.transactions.foldl (fun n tx => n + actionCount tx.ironwood) 0
    totalSubsidy := r.totalSubsidy, nextNsmValueBalance := r.nextNsmValueBalance }

/-- Pure contextual checks on the historical source. These are consensus and
clock predicates, not primitive-server delivery or a returned validator. -/
inductive BlockInputs (s : State) (b : Block) (now : Nat) (p : Policy) : Prepared → Prop where
  | valid {cb : Transaction} {txs : List Transaction} {o i folded value} {reward : CheckedReward}
      (tx : b.transactions = cb :: txs)
      (size : b.rawSize ≤ maxBlockBytes)
      (count : b.transactions.length ≤ maxBlockBytes)
      (unique : noDuplicates (b.transactions.map Transaction.hash) = true)
      (shielded : (p.era != .nu7 || checkNu7ShieldedBudget b.transactions) = true)
      (header : headerChecks s b now = .ok ())
      (vacancy : noBip30Overwrite s.utxos b.transactions = true)
      (context : transactionChecks s.profile.consensus p (s.height + 1) b.time cb = .ok ())
      (shape : coinbaseShape cb = true) (height : bip34 (s.height + 1) cb = true)
      (legacy : (cb.joinSplits.isEmpty && cb.saplingSpends.isEmpty) = true)
      (flags : (!hasInputs cb.orchard && (!p.ironwood || cb.orchard.isNone) &&
        cb.ironwood.all (fun bundle => !bundle.enableSpends)) = true)
      (notes : (p.sapling.coinbaseNotes || !hasSaplingBundle cb) = true)
      (founders : founderSatisfied p.rewards s.profile.consensus.subsidy (s.height + 1) cb = true)
      (orchard : addOrchardNullifiers s.orchard.nullifiers cb.orchard = .ok o)
      (orchardAnchor : cb.orchard.all (fun a => s.orchard.anchors.contains a.anchor) = true)
      (ironwood : addOrchardNullifiers s.ironwood.nullifiers cb.ironwood = .ok i)
      (ironwoodAnchor : cb.ironwood.all (fun a => s.ironwood.anchors.contains a.anchor) = true)
      (pool : let f := initialFold s cb o i
              blockPoolPrefixInRange s.profile (s.height + 1) f.transparentValueDelta f.sproutValueDelta
                f.saplingValueDelta f.orchardValueDelta f.ironwoodValueDelta = true)
      (ordinary : FoldSteps s p b.time (initialFold s cb o i) txs folded)
      (amount : coinbaseOutputValue s.profile.consensus cb = some value)
      (payout : checkedCoinbaseClaimAndDelta p.rewards s.profile.consensus (s.height + 1) value
        folded.fees s.nsmValueBalance = some reward)
      (claim : reward.claim = true)
      (roomO : (!p.orchard || s.orchard.current.leafCount +
        b.transactions.foldl (fun n t => n + actionCount t.orchard) 0 ≤ 2^32) = true)
      (roomI : (!p.ironwood || s.ironwood.current.leafCount +
        b.transactions.foldl (fun n t => n + actionCount t.ironwood) 0 ≤ 2^32) = true) :
      BlockInputs s b now p (assembled s b p.era folded reward)

theorem BlockInputs.run {s b now p prepared} (h : BlockInputs s b now p prepared)
    (active : selectAt s.profile.consensus ⟨⟨s.height⟩,s.height + 1⟩ = .selected p)
    (policyEq : p = policy s.profile.consensus (s.height + 1) p.era) :
    prepareBlock s b now = .ok prepared ∧ prepared.era = p.era ∧ prepared.effective = p := by
  cases h with
  | @valid cb txs o i folded value reward tx size count unique shielded header vacancy context shape height legacy
      flags notes founders orchard orchardAnchor ironwood ironwoodAnchor pool ordinary amount payout claim roomO roomI =>
    refine ⟨?_,rfl,policyEq.symm⟩
    have jobs := buildJobs_matches_canonical_plan s b p.era folded.contextsRev.reverse
    rw [← policyEq] at jobs
    have actions := ordinary.run
    have full : (decide (b.rawSize ≤ maxBlockBytes) && !b.transactions.isEmpty &&
        decide (b.transactions.length ≤ maxBlockBytes) && noDuplicates (b.transactions.map Transaction.hash)) = true := by
      simp [size,count,unique,show b.transactions.isEmpty = false by simp [tx]]
    simp only [prepareBlock,active,require,full,shielded,header,vacancy,ite_true,bind,Except.bind]
    rw [tx] at roomO roomI ⊢
    simp only [initialFold] at actions pool
    simp only [context,shape,height,legacy,flags,notes,founders,orchard,orchardAnchor,ironwood,ironwoodAnchor,
      pool,actions,amount,payout,claim,roomO,roomI,ite_true,Except.mapError,pure,
      Except.pure,jobs,assembled,tx]

open Zcash.Pools.Orchard.NoteTree

def ParentCache (p : NotePoolState) : Prop :=
  (p.active = false → p.current = emptyOrchardState.current) ∧
  ∃ f : Frontier Node depth, Codec.Format p.current.frontier f ∧ f.count = p.current.leafCount

private theorem parent_checked {p} (h : ParentCache p) (which : NoteTreeOccurrences.Pool) :
    ∃ f, NoteTreeValidation.checkParent which p = .ok f := by
  obtain ⟨activation,f,format,count⟩ := h
  have legal : ¬ (p.active = false ∧ p.current ≠ emptyOrchardState.current) := fun ⟨e,bad⟩ => bad (activation e)
  exact ⟨f,by simp [NoteTreeValidation.checkParent,legal,Codec.decode_iff.mpr format,count,bind,
    Except.bind,Except.mapError,pure,Except.pure]⟩

structure Inputs (sha : Sha256.Interpretation) (s : State) (cursor : Zcash.Encoding.Fields.Cursor)
    (now : Nat) (scope : MixedBlockValidation.Prepared) : Prop where
  framing : Framed sha cursor scope.commitments
  root : scope.commitments.transactionTree.root = scope.commitments.projection.block.merkleRoot
  selected : selectPolicy s.profile (MixedBlockValidation.candidate s) = .selected scope.selected
  orchard : scope.selected.orchard = true → ParentCache s.orchard
  ironwood : scope.selected.ironwood = true → ParentCache s.ironwood
  contextual : BlockInputs s scope.commitments.projection.block now scope.selected scope.prepared

open MixedBlockValidation in
theorem Inputs.prepare {sha s cursor now scope} (h : Inputs sha s cursor now scope) :
    MixedBlockValidation.prepare sha Blake2b256.Model.hash s cursor now = .ok scope := by
  have choose := h.selected
  have active : selectAt s.profile.consensus ⟨⟨s.height⟩,s.height + 1⟩ = .selected scope.selected := by
    by_cases valid : validDeployment s.profile = true
    · simpa [selectPolicy,checkDeployment,valid,candidate] using choose
    · simp [selectPolicy,checkDeployment,valid] at choose
  have policyEq : scope.selected = policy s.profile.consensus (s.height + 1) scope.selected.era := by
    have get := active
    rw [selectAt_next] at get
    split at get <;> try contradiction
    · rw [← PolicySelection.selected.inj get]
      rfl
    all_goals split at get <;> contradiction
  have boundary : nu8Preflight s = false := by
    cases e : nu8Preflight s with
    | false => rfl
    | true => rw [nu8Preflight_selectAt s e] at active; contradiction
  have trees : NoteTreeValidation.preflight s scope.selected.orchard scope.selected.ironwood = .ok () := by
    cases o : scope.selected.orchard <;> cases i : scope.selected.ironwood
    · rfl
    · obtain ⟨_,checked⟩ := parent_checked (h.ironwood i) .ironwood
      simp [NoteTreeValidation.preflight,checked,bind,Except.bind,pure,Except.pure]
    · obtain ⟨_,checked⟩ := parent_checked (h.orchard o) .orchard
      simp [NoteTreeValidation.preflight,checked,bind,Except.bind,pure,Except.pure]
    · obtain ⟨_,checked⟩ := parent_checked (h.orchard o) .orchard
      obtain ⟨_,checked'⟩ := parent_checked (h.ironwood i) .ironwood
      simp [NoteTreeValidation.preflight,checked,checked',bind,Except.bind,pure,Except.pure]
  obtain ⟨prepared,era,effective⟩ := h.contextual.run active policyEq
  simp [MixedBlockValidation.prepare,boundary,h.framing.decode,prepareFromResult,selectNextPolicy,h.root,choose,
    trees,prepared,era,effective,bind,Except.bind,Except.mapError,pure,Except.pure]

end Zcash.Runtime.NU8Capacity.HistoricalPrepare
