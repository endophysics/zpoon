module

public import Zcash.Validation.Historical.ActionAuthorizationOwnership
public import Zcash.Pools.Sapling.WireV5.ValueReadbackProofs
public import Zcash.Validation.Historical.SaplingAuthorizationSpec
public import Zcash.Transaction.V5.LayoutProofs
public import Zcash.Pools.Sapling.WireV5.ReaderProofs

@[expose] public section

namespace Zcash.Validation.Historical.SaplingAuthorization

open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Upgrades.Historical
open Zcash.Encoding.Fields Zcash.Transaction
open Zcash.Pools.Sapling.WireV5
open ActionAuthorization (TxView)


/-- The complete component grammar retains its original backing array. -/
def Occurrence.ComponentWire (source : Occurrence) : Prop :=
  ∃ first last, ViewWireSpec first source.component last ∧
    first.bytes = source.transaction.bytes

namespace Occurrence
def projectedSpends (component : View) : List Zcash.Pools.Sapling.Spend :=
  match component.anchor with
  | none => []
  | some (anchor, _) => component.spends.map fun spend => { anchor, nullifier := spend.nullifier }


structure Original (source : Occurrence) (prepared : Prepared)
    (projection : MixedBlockProjection.Projection) (raw : ByteArray) : Prop where
  kind : source.job.kind = .sapling
  bound : BoundNativeJob prepared source.job
  context : prepared.scriptContexts[source.job.txIndex]? = some source.job.previousOutputs
  branch : source.transaction.branch = branchId prepared.era
  block : projection.block = prepared.block
  original : projection.view.transactions[source.job.txIndex]? = some source.transaction.supported
  bytes : source.transaction.bytes = raw
  wire : source.transaction.Wire
  componentWire : source.ComponentWire
  balance : source.component.balance = some (source.balance, source.balanceSpan)
  signature : source.component.bindingSig = some source.bindingSig
  projected : ∃ tx, prepared.block.transactions[source.job.txIndex]? = some tx ∧
    tx.saplingBalance = source.balance ∧ semanticHasSaplingBundle tx = true ∧
    tx.saplingSpends = projectedSpends source.component ∧
    tx.saplingCommitments = source.component.outputs.map (·.cmu)

end Occurrence

def verifyJob (state : State) (block : Block) (ordinal : Nat) (previous : List Output) : Job :=
  semanticBaseJob state block .sapling ordinal 0 previous ByteArray.empty ByteArray.empty [] none

private def isSapling (job : Job) : Bool :=
  match job.kind with
  | .sapling => true
  | _ => false

private theorem filterOptional (p : Prop) [Decidable p] (job : Job) :
    (if p then [job] else []).filter isSapling =
      if p ∧ isSapling job = true then [job] else [] := by
  by_cases chosen : p <;> cases kept : isSapling job <;> simp [chosen, kept]

private theorem filterOptionalElse (p : Prop) [Decidable p] (job : Job) :
    (if p then [] else [job]).filter isSapling =
      if ¬p ∧ isSapling job = true then [job] else [] := by
  by_cases chosen : p <;> cases kept : isSapling job <;> simp [chosen, kept]

private theorem joinSplitProofs_not_sapling (state : State) (block : Block) (era : Era)
    (txIndex index : Nat) (splits : List Zcash.Pools.Sprout.JoinSplit) :
    (semanticJoinSplitProofJobs state block era txIndex index splits).filter isSapling = [] := by
  induction splits generalizing index with
  | nil => rfl
  | cons _ rest ih =>
      cases era <;> simp only [semanticJoinSplitProofJobs, List.filter_cons, isSapling,
        semanticBaseJob, Bool.false_eq_true, ite_false, ih]

private theorem joinSplits_not_sapling (state : State) (block : Block) (era : Era)
    (ordinal : Nat) (tx : Transaction) :
    (semanticJoinSplitJobs state block era ordinal tx).filter isSapling = [] := by
  cases splits : tx.joinSplits <;>
    simp only [semanticJoinSplitJobs, splits, List.filter_nil, List.filter_cons,
      isSapling, semanticBaseJob, Bool.false_eq_true, ite_false, joinSplitProofs_not_sapling]

private def sourceJobs (state : State) (block : Block) :
    List (List Output) → Nat → List Transaction → List Job
  | _, _, [] => []
  | contexts, ordinal, tx :: txs =>
      (if semanticHasSaplingBundle tx then
        [verifyJob state block ordinal (if SourceModernAuthorization tx then contexts.headD [] else [])] else []) ++
      sourceJobs state block (contexts.drop 1) (ordinal + 1) txs

private theorem transaction_jobs (state : State) (block : Block) (era : Era)
    (contexts : List (List Output)) (start : Nat) (txs : List Transaction) :
    (semanticTransactionJobs state block era contexts start txs).filter isSapling =
      sourceJobs state block contexts start txs := by
  induction txs generalizing contexts start with
  | nil => rfl
  | cons _ _ ih =>
      simp only [semanticTransactionJobs, sourceJobs, List.filter_append, List.filter_cons,
        filterOptional, joinSplits_not_sapling, ih, verifyJob, isSapling,
        semanticBaseJob, Bool.false_eq_true, and_false, ite_false, List.nil_append,
        List.append_nil, and_true]

private theorem canonical_jobs {prepared : Prepared} (canonical : CanonicalPlan prepared) :
    prepared.jobs.filter isSapling =
      sourceJobs prepared.before prepared.block prepared.scriptContexts 0 prepared.block.transactions := by
  rw [canonical]
  simp only [CanonicalNativePlan, List.filter_append, List.filter_cons, List.filter_nil,
    transaction_jobs, filterOptional, filterOptionalElse, isSapling, semanticBaseJob,
    Bool.false_eq_true, and_false, ite_false, List.append_nil]

private theorem sourceJobs_member {state : State} {block : Block} {tx : Transaction}
    {previous : List Output} (present : semanticHasSaplingBundle tx = true)
    (txs : List Transaction) (contexts : List (List Output))
    (start ordinal : Nat) (atTx : txs[ordinal]? = some tx) (atContext : contexts[ordinal]? = some previous) :
    verifyJob state block (start + ordinal) (if SourceModernAuthorization tx then previous else []) ∈
      sourceJobs state block contexts start txs := by
  induction txs generalizing contexts start ordinal with
  | nil => simp at atTx
  | cons head txs ih =>
      cases ordinal with
      | zero =>
          have same : head = tx := by simpa using atTx
          subst head
          have context : contexts.headD [] = previous := by
            cases contexts with
            | nil => simp at atContext
            | cons _ _ => simpa using atContext
          rw [sourceJobs, context, Nat.add_zero]
          simp [present]
      | succ ordinal =>
          have later : (contexts.drop 1)[ordinal]? = some previous := by
            cases contexts with
            | nil => simp at atContext
            | cons _ _ => simpa using atContext
          have member := ih (contexts.drop 1) (start + 1) ordinal (by simpa using atTx) later
          simp only [sourceJobs, List.mem_append]
          exact Or.inr (by simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 ordinal] using member)

private theorem receipt_for_member {prepared : Prepared} {jobs : List Job} {receipts : List Receipt}
    (shapes : ExactNativeReceiptShapes prepared jobs receipts) {job : Job} (member : job ∈ jobs) :
    ∃ receipt, (job, receipt) ∈ jobs.zip receipts ∧ SourceReceiptShape prepared job receipt := by
  induction jobs generalizing receipts with
  | nil => simp at member
  | cons head jobs ih =>
      cases receipts with
      | nil => exact False.elim shapes
      | cons receipt receipts =>
          obtain ⟨shape, rest⟩ := shapes
          rcases List.mem_cons.mp member with rfl | later
          · exact ⟨receipt, by simp, shape⟩
          · obtain ⟨reply, paired, shape⟩ := ih rest later
            exact ⟨reply, List.mem_cons_of_mem _ paired, shape⟩

/-- A nonempty bundle contributes its exact canonical job to preparation.
Only modern formats forward the prepared transparent context to that job. -/
theorem saplingJob_member {prepared : Prepared} {tx : Transaction}
    {ordinal : Nat} {previous : List Output} (canonical : CanonicalPlan prepared)
    (atTx : prepared.block.transactions[ordinal]? = some tx)
    (context : prepared.scriptContexts[ordinal]? = some previous)
    (present : semanticHasSaplingBundle tx = true) :
    verifyJob prepared.before prepared.block ordinal (if SourceModernAuthorization tx then previous else []) ∈
      prepared.jobs := by
  have filtered : verifyJob prepared.before prepared.block ordinal
      (if SourceModernAuthorization tx then previous else []) ∈ prepared.jobs.filter isSapling := by
    rw [canonical_jobs canonical]
    simpa only [Nat.zero_add] using sourceJobs_member present _ _ 0 ordinal atTx context
  exact (List.mem_filter.mp filtered).1

theorem nativeSaplingReceipt {prepared : Prepared} {receipts : List Receipt} {tx : Transaction}
    {ordinal : Nat} {previous : List Output} (canonical : CanonicalPlan prepared)
    (shapes : ExactNativeReceiptShapes prepared prepared.jobs receipts)
    (atTx : prepared.block.transactions[ordinal]? = some tx)
    (context : prepared.scriptContexts[ordinal]? = some previous)
    (present : semanticHasSaplingBundle tx = true) :
    let job := verifyJob prepared.before prepared.block ordinal (if SourceModernAuthorization tx then previous else [])
    ∃ receipt, (job, receipt) ∈ prepared.jobs.zip receipts ∧ SourceReceiptShape prepared job receipt :=
  receipt_for_member shapes (saplingJob_member canonical atTx context present)

private theorem component_active {first last : Cursor} {view : View}
    (wire : ViewWireSpec first view last) (nonempty : view.spends ≠ [] ∨ view.outputs ≠ []) :
    ∃ balance span signature, view.balance = some (balance, span) ∧
      view.bindingSig = some signature := by
  obtain ⟨_, _, afterSpends, afterOutputs, _, _, tails⟩ := wire
  cases spends : view.spends <;> cases outputs : view.outputs
  · simp [spends, outputs] at nonempty
  all_goals
    simp only [spends, outputs] at tails
    obtain ⟨balance, span, afterBalance, bal, _, _, _, tail⟩ := tails
    simp only [spends, reduceCtorEq, ↓reduceIte] at tail
    first
    | obtain ⟨_, _, _, _, _, _, _, _, _, signature, sig, _⟩ := tail.2
      exact ⟨balance, span, signature, bal, sig⟩
    | obtain ⟨_, _, _, _, _, _, _, auth⟩ := tail
      obtain ⟨_, _, _, _, _, _, _, _, _, signature, sig, _⟩ := auth
      exact ⟨balance, span, signature, bal, sig⟩

/-- The byte grammar applies to the Sapling region in either physical format. -/
private theorem transaction_component_wire (transaction : TxView) (wire : transaction.Wire) :
    ∃ first last, ViewWireSpec first (match transaction with
      | .v5 view => view.sapling | .v6 view => view.sapling) last ∧
      first.bytes = transaction.bytes := by
  cases transaction with
  | v5 view =>
      obtain ⟨cursorEq, start, stop, after, envelope, _, body⟩ := wire
      obtain ⟨first, last, source, bytes, _⟩ :=
        (show V5.FrontWireSpec view.cursor view view.next from
          ⟨cursorEq, start, stop, after, envelope, body⟩).sapling_source
      exact ⟨first, last, source, bytes⟩
  | v6 view =>
      obtain ⟨_, _, middle, front, _, _, _⟩ := wire
      obtain ⟨first, last, source, bytes, _⟩ := front.sapling_source
      exact ⟨first, last, source, bytes⟩

private structure ProjectedFields (tx : Transaction) (transaction : TxView) (era : Era) : Prop where
  modern : SourceModernAuthorization tx
  branch : transaction.branch = branchId era
  balance : tx.saplingBalance = ((componentOf transaction).balance.map Prod.fst).getD 0
  spends : tx.saplingSpends = Occurrence.projectedSpends (componentOf transaction)
  spendsEmpty : (componentOf transaction).spends = [] → tx.saplingSpends = []
  outputs : tx.saplingCommitments = (componentOf transaction).outputs.map (·.cmu)

private theorem branch_agreement {era : Era} {tx : Transaction} {branch : Nat}
    (modern : SourceModernAuthorization tx) (admitted : SourceBranchAuthorization era tx)
    (original : tx.consensusBranchId = some branch) : branch = branchId era := by
  simp only [SourceBranchAuthorization, ite_eq_left modern, original, Option.some.injEq] at admitted
  exact admitted.2.1

private theorem source_fields {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {raw : ByteArray} {projection : MixedBlockProjection.Projection} {ordinal : Nat}
    {tx : Transaction} {planned : MixedBlockProjection.PlannedTransaction}
    {transaction : TxView} {era : Era}
    (framed : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ projection.view ⟨raw, raw.size, raw.size⟩)
    (atView : projection.view.transactions[ordinal]? = some planned.view)
    (indexed : projection.view.transactions[ordinal]? = some transaction.supported)
    (roles : MixedBlockProjection.TransactionSource sha hash ordinal [planned] [tx])
    (admitted : SourceBranchAuthorization era tx) :
    ProjectedFields tx transaction era ∧ transaction.Wire ∧ transaction.bytes = raw ∧
      transaction.span.Within projection.view.span := by
  have same : planned.view = transaction.supported := Option.some.inj (atView.symm.trans indexed)
  cases roles with
  | @preV5 _ view domain _ _ _ _ _ fields _ =>
      cases transaction <;> cases view <;> simp [MixedBlockProjection.PlannedTransaction.view,
        ActionAuthorization.TxView.supported, Zcash.Transaction.Identity.PreV5.IdentityDomain] at same domain
  | @v5 _ view admission _ _ _ _ _ _ _ fields _ =>
      cases transaction with
      | v6 other => simp [MixedBlockProjection.PlannedTransaction.view, ActionAuthorization.TxView.supported] at same
      | v5 other =>
          simp only [MixedBlockProjection.PlannedTransaction.view, ActionAuthorization.TxView.supported,
            Zcash.Transaction.Supported.View.v5.injEq] at same
          subst other
          have indexed' : projection.view.transactions[ordinal]? = some (.v5 view) := atView
          obtain ⟨wire, bytes, _, within⟩ := framed.v5_transaction_at indexed'
          obtain ⟨overwintered, version, _⟩ := wire.2.2.2.choose_spec.2.1
          have versionEq : tx.version = 5 := by rw [fields]; exact congrArg Int.ofNat version
          have flagged : tx.overwintered = true := by rw [fields]; exact overwintered
          have modern : SourceModernAuthorization tx := ⟨flagged, Or.inl versionEq⟩
          have branchEq : tx.consensusBranchId = some view.branchId.toNat := by rw [fields]; rfl
          refine ⟨⟨modern, branch_agreement modern admitted branchEq, ?_, ?_, ?_, ?_⟩, wire, bytes, within⟩
          · rw [fields]
            cases h : view.sapling.balance <;>
              simp [V5ComputedProjection.assemble, V5Projection.Body.saplingBalance,
                V5Projection.fields, componentOf, h]
          · rw [fields]
            cases h : view.sapling.anchor <;>
              simp [Occurrence.projectedSpends, componentOf, V5ComputedProjection.assemble,
                V5Projection.Body.saplingSpends, V5Projection.fields, h]
          · intro empty
            change view.sapling.spends = [] at empty
            rw [fields]
            cases h : view.sapling.anchor <;>
              simp [V5ComputedProjection.assemble, V5Projection.Body.saplingSpends,
                V5Projection.fields, empty, h]
          · rw [fields]; rfl
  | @v6 _ view admission _ _ _ record _ =>
      cases transaction with
      | v5 other => simp [MixedBlockProjection.PlannedTransaction.view, ActionAuthorization.TxView.supported] at same
      | v6 other =>
          simp only [MixedBlockProjection.PlannedTransaction.view, ActionAuthorization.TxView.supported,
            Zcash.Transaction.Supported.View.v6.injEq] at same
          subst other
          have indexed' : projection.view.transactions[ordinal]? = some (.v6 view) := atView
          obtain ⟨wire, bytes, _, within⟩ := framed.v6_transaction_at indexed'
          obtain ⟨overwintered, version, _⟩ := wire.2.2.choose_spec.2.1
          have modern : SourceModernAuthorization tx :=
            ⟨record.overwintered.trans overwintered, Or.inr (record.version.trans (congrArg Int.ofNat version))⟩
          refine ⟨⟨modern, branch_agreement modern admitted record.branchId, ?_, ?_, ?_, ?_⟩, wire, bytes, within⟩
          · cases h : view.sapling.balance <;>
              simpa [componentOf, V6Projection.sourceSaplingBalance, h] using record.saplingBalance
          · cases h : view.sapling.anchor <;>
              simpa [Occurrence.projectedSpends, componentOf, V6Projection.sourceSaplingSpends, h] using record.saplingSpends
          · intro empty
            change view.sapling.spends = [] at empty
            rw [record.saplingSpends]
            cases h : view.sapling.anchor <;> simp [V6Projection.sourceSaplingSpends, empty, h]
          · exact record.saplingCommitments

theorem contextAt {before : State} {block : Block} {prepared : Prepared} {ordinal : Nat} {tx : Transaction}
    (fold : SourcePreparedFold before block prepared)
    (atTx : block.transactions[ordinal]? = some tx) :
    ∃ previous, prepared.scriptContexts[ordinal]? = some previous := by
  cases ordinal with
  | zero => exact ⟨[], V5SignatureDigest.sourcePreparedFold_coinbase_context fold⟩
  | succ index =>
    obtain ⟨_, _, _, previous, _, _, ctx, _⟩ :=
      V5SignatureDigest.preparedContextAt_of_fold fold (Nat.succ_pos index) atTx
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, context⟩ := ctx
    exact ⟨previous, context⟩

/-- Identify the original V5/V6 authorization site before interpreting any
receipt. The same producer serves the native and local-only finishers. -/
theorem original_of_prepared {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {ordinal : Nat} {prepared : Prepared}
    {projection : MixedBlockProjection.Projection} {tx : Transaction} {transaction : TxView}
    (projected : MixedBlockProjection.Source sha hash ⟨raw, 0, raw.size⟩ projection)
    (binding : PreparationBinding before projection.block prepared)
    (fold : SourcePreparedFold before projection.block prepared)
    (atTx : projection.block.transactions[ordinal]? = some tx)
    (indexed : projection.view.transactions[ordinal]? = some transaction.supported)
    (branch : SourceBranchAuthorization prepared.era tx)
    (present : semanticHasSaplingBundle tx = true) :
    ∃ source : Occurrence, source.Original prepared projection raw ∧
      source.transaction = transaction ∧ source.job.txIndex = ordinal ∧
      tx.saplingBalance = source.balance ∧ source.transaction.span.Within projection.view.span ∧
      source.job ∈ prepared.jobs := by
  have preparedTx : prepared.block.transactions[ordinal]? = some tx := by
    simpa only [binding.2.1] using atTx
  obtain ⟨previous, context⟩ := contextAt fold atTx
  obtain ⟨planned, projectedTx, eqView, found, roles⟩ := projected.transaction_at_role indexed
  have same := Option.some.inj (found.symm.trans atTx)
  subst projectedTx
  have framed : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ projection.view
      ⟨raw, raw.size, raw.size⟩ := by
    obtain ⟨plan, _, wire, _, _, assembled⟩ := projected
    exact congrArg MixedBlockProjection.Projection.view assembled ▸ wire
  have atView : projection.view.transactions[ordinal]? = some planned.view := by simpa only [eqView] using indexed
  obtain ⟨fields, wire, bytes, within⟩ := source_fields framed atView indexed roles branch
  obtain ⟨first, last, componentWire, componentBytes⟩ := transaction_component_wire transaction wire
  have nonempty : (componentOf transaction).spends ≠ [] ∨ (componentOf transaction).outputs ≠ [] := by
    by_cases spends : (componentOf transaction).spends = []
    · by_cases outputs : (componentOf transaction).outputs = []
      · have hs := fields.spendsEmpty spends
        have ho : tx.saplingCommitments = [] := by rw [fields.outputs, outputs]; rfl
        simp [semanticHasSaplingBundle, hs, ho] at present
      · exact Or.inr outputs
    · exact Or.inl spends
  have wire' : ViewWireSpec first (componentOf transaction) last := by
    cases transaction <;> exact componentWire
  obtain ⟨balance, span, signature, balanceAt, signatureAt⟩ := component_active wire' nonempty
  have balanceEq : tx.saplingBalance = balance := by
    rw [fields.balance, balanceAt]
    rfl
  have member := saplingJob_member binding.2.2.2 preparedTx context present
  simp only [ite_eq_left fields.modern] at member
  let source : Occurrence := ⟨verifyJob prepared.before prepared.block ordinal previous, transaction,
    balance, span, signature⟩
  have sourceWire : source.ComponentWire := by
    exact ⟨first, last, by cases transaction <;> exact componentWire, componentBytes⟩
  have sourceBalance : source.component.balance = some (balance, span) := by
    cases transaction <;> exact balanceAt
  have sourceSignature : source.component.bindingSig = some signature := by
    cases transaction <;> exact signatureAt
  have original : source.Original prepared projection raw :=
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, context, fields.branch, binding.2.1.symm,
      indexed, bytes, wire, sourceWire, sourceBalance, sourceSignature, tx, preparedTx, balanceEq, present,
      fields.spends, fields.outputs⟩
  exact ⟨source, original, rfl, rfl, balanceEq, within, member⟩

theorem owner_of_composition {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {receivedAt ordinal : Nat}
    {result : MixedBlockValidation.Accepted} {tx : Transaction} {transaction : TxView}
    (composition : SourceMixedPoolComposition sha hash before raw receivedAt result)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (present : semanticHasSaplingBundle tx = true) :
    ∃ (source : Occurrence) (receipt : Receipt),
      source.Original result.prepared result.commitments.projection raw ∧
      source.transaction = transaction ∧ source.job.txIndex = ordinal ∧
      tx.saplingBalance = source.balance ∧
      source.transaction.span.Within result.commitments.projection.view.span ∧
      (source.job, receipt) ∈ result.prepared.jobs.zip result.receipts ∧
      SourceReceiptShape result.prepared source.job receipt := by
  have step := composition.accepted
  obtain ⟨_, _, branch, _⟩ := step.transactions tx (List.mem_of_getElem? atTx)
  obtain ⟨source, original, same, owner, balance, within, member⟩ :=
    original_of_prepared composition.original.1.commitments.projection
      step.binding step.transactionEffects atTx indexed branch present
  obtain ⟨receipt, paired, shape⟩ := receipt_for_member step.exactReceiptShapes member
  exact ⟨source, receipt, original, same, owner, balance, within, paired, shape⟩

/-- A nonempty original coinbase output list supplies its own authorization
owner. In particular no positive public balance or projected bundle is assumed. -/
theorem owner_from_outputs {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {receivedAt : Nat} {result : MixedBlockValidation.Accepted}
    (composition : SourceMixedPoolComposition sha hash before raw receivedAt result)
    {transaction : TxView}
    (head : result.commitments.projection.view.transactions.head? = some transaction.supported)
    (nonempty : (componentOf transaction).outputs ≠ []) :
    ∃ (tx : Transaction) (source : Occurrence),
      result.prepared.block.transactions.head? = some tx ∧ SourceCoinbaseShape tx ∧
      source.Original result.prepared result.commitments.projection raw ∧
      source.transaction = transaction ∧ source.job.txIndex = 0 ∧
      source.transaction.span.Within result.commitments.projection.view.span := by
  obtain ⟨tx, ordinary, txs, shape, _⟩ := composition.accepted.admission.coinbase
  have indexed : result.commitments.projection.view.transactions[0]? = some transaction.supported := by
    have zero {α : Type} (xs : List α) : xs[0]? = xs.head? := by cases xs <;> rfl
    rwa [zero]
  have atTx : result.commitments.projection.block.transactions[0]? = some tx := by rw [txs]; rfl
  obtain ⟨_, planned, atView, rfl, roles⟩ := composition.transactionAt atTx
  have framed : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ result.commitments.projection.view
      ⟨raw, raw.size, raw.size⟩ := by
    obtain ⟨_, _, wire, _, _, assembled⟩ := composition.original.1.commitments.projection
    exact congrArg MixedBlockProjection.Projection.view assembled ▸ wire
  obtain ⟨_, _, branch, _⟩ := composition.accepted.transactions tx (List.mem_of_getElem? atTx)
  obtain ⟨fields, _⟩ := source_fields (transaction := transaction) framed atView indexed roles branch
  have present : semanticHasSaplingBundle tx = true := by
    simp [semanticHasSaplingBundle, fields.outputs, nonempty]
  obtain ⟨source, _, original, same, index, _, within, _⟩ :=
    owner_of_composition (transaction := transaction) composition atTx indexed present
  exact ⟨tx, source, by rw [composition.accepted.binding.2.1, txs]; rfl, shape,
    original, same, index, within⟩

/-- The source grammar enforces proof/signature widths and multiplicity as
well as the conditional anchor and present-bundle shape. -/
theorem Occurrence.materialized_wellFormed {source : Occurrence} {prepared : Prepared}
    {projection : MixedBlockProjection.Projection} {raw : ByteArray}
    (original : source.Original prepared projection raw) :
    (source.component.materialize raw).WellFormed := by
  obtain ⟨first, last, wire, bytes⟩ := original.componentWire
  have well := wire.materialize_wellFormed
  rw [bytes, original.bytes] at well
  exact well

/-- The arrays have exactly one proof per description and one Spend
signature per Spend. A present bundle's binding signature is 64 bytes even
when its signed balance is zero. -/
theorem Occurrence.inventory {source : Occurrence} {prepared : Prepared}
    {projection : MixedBlockProjection.Projection} {raw : ByteArray}
    (original : source.Original prepared projection raw) :
    source.component.spendProofs.length = source.component.spends.length ∧
    source.component.spendAuthSigs.length = source.component.spends.length ∧
    source.component.outputProofs.length = source.component.outputs.length ∧
    (source.bindingSig.extract raw).size = bindingSigBytes ∧
    (∀ proof ∈ source.component.spendProofs, (proof.extract raw).size = proofBytes) ∧
    (∀ signature ∈ source.component.spendAuthSigs, (signature.extract raw).size = spendAuthSigBytes) ∧
    (∀ proof ∈ source.component.outputProofs, (proof.extract raw).size = proofBytes) := by
  have well := Occurrence.materialized_wellFormed original
  obtain ⟨_, _, _, _, spends, signatures, outputs, spendSizes, signatureSizes,
    outputSizes, bindingSize, _⟩ := well
  simp only [View.materialize, List.length_map] at spends signatures outputs
  refine ⟨spends, signatures, outputs, ?_, ?_, ?_, ?_⟩
  · simpa [View.materialize, original.signature, OptionalSized] using bindingSize
  · intro proof member
    exact spendSizes _ (List.mem_map.mpr ⟨proof, member, rfl⟩)
  · intro signature member
    exact signatureSizes _ (List.mem_map.mpr ⟨signature, member, rfl⟩)
  · intro proof member
    exact outputSizes _ (List.mem_map.mpr ⟨proof, member, rfl⟩)

/-- The source ordinal selects its own effect, proof and Spend signature on
the original bytes; equal payloads at other ordinals do not replace it. -/
theorem Occurrence.spend_at {source : Occurrence} {prepared : Prepared}
    {projection : MixedBlockProjection.Projection} {raw : ByteArray}
    (original : source.Original prepared projection raw) {index : Nat} {spend : Spend.View}
    (atSpend : source.component.spends[index]? = some spend) :
    ∃ proof signature spendStart spendNext proofStart proofNext signatureStart signatureNext,
      source.component.spendProofs[index]? = some proof ∧
      source.component.spendAuthSigs[index]? = some signature ∧
      Spend.ViewWireSpec spendStart spend spendNext ∧ BytesSpec proofBytes proofStart proof proofNext ∧
      BytesSpec spendAuthSigBytes signatureStart signature signatureNext ∧
      spendStart.bytes = raw ∧ proofStart.bytes = raw ∧ signatureStart.bytes = raw := by
  obtain ⟨first, last, wire, bytes⟩ := original.componentWire
  obtain ⟨proof, signature, a, b, c, d, e, f, hp, hs, hw, hproof, hsig, ab, cb, eb, _, _, _⟩ :=
    wire.spend_proof_signature_association atSpend
  exact ⟨proof, signature, a, b, c, d, e, f, hp, hs, hw, hproof, hsig,
    ab.trans (bytes.trans original.bytes), cb.trans (bytes.trans original.bytes),
    eb.trans (bytes.trans original.bytes)⟩

theorem Occurrence.output_at {source : Occurrence} {prepared : Prepared}
    {projection : MixedBlockProjection.Projection} {raw : ByteArray}
    (original : source.Original prepared projection raw) {index : Nat} {output : Output.View}
    (atOutput : source.component.outputs[index]? = some output) :
    ∃ proof outputStart outputNext proofStart proofNext,
      source.component.outputProofs[index]? = some proof ∧
      Output.ViewWireSpec outputStart output outputNext ∧ BytesSpec proofBytes proofStart proof proofNext ∧
      outputStart.bytes = raw ∧ proofStart.bytes = raw := by
  obtain ⟨first, last, wire, bytes⟩ := original.componentWire
  obtain ⟨proof, a, b, c, d, hp, hw, hproof, ab, cb, _, _⟩ :=
    wire.output_proof_association atOutput
  exact ⟨proof, a, b, c, d, hp, hw, hproof, ab.trans (bytes.trans original.bytes),
    cb.trans (bytes.trans original.bytes)⟩

theorem Occurrence.anchor_absent_iff_no_spends {source : Occurrence} {prepared : Prepared}
    {projection : MixedBlockProjection.Projection} {raw : ByteArray}
    (original : source.Original prepared projection raw) :
    source.component.anchor = none ↔ source.component.spends = [] := by
  obtain ⟨_, _, wire, _⟩ := original.componentWire
  exact wire.anchor_none_iff_spends_nil

end Zcash.Validation.Historical.SaplingAuthorization

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Chain.Historical Zcash.Primitives Zcash.Primitives.Historical
open SaplingAuthorization
open ActionAuthorization (TxView)

/-- The present bundle, its original modern transaction and the exact paired
receipt all belong to the same maintained observation and preparation. -/
theorem MixedStepObservation.saplingAuthorizationOwner {sha : Sha256.Interpretation}
    {hash : Blake2b256.Interpretation} {before : State} {raw : ByteArray} {receivedAt ordinal : Nat}
    {result : MixedBlockValidation.Accepted} {tx : Transaction} {transaction : TxView}
    (observed : MixedStepObservation sha hash before raw receivedAt result) (parent : AcceptedHistory before)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (indexed : result.commitments.projection.view.transactions[ordinal]? = some transaction.supported)
    (present : semanticHasSaplingBundle tx = true) :
    ∃ (source : Occurrence) (receipt : Receipt),
      source.Original result.prepared result.commitments.projection raw ∧
      source.transaction = transaction ∧ source.job.txIndex = ordinal ∧
      tx.saplingBalance = source.balance ∧
      source.transaction.span.Within result.commitments.projection.view.span ∧
      (source.job, receipt) ∈ result.prepared.jobs.zip result.receipts ∧
      SourceReceiptShape result.prepared source.job receipt :=
  owner_of_composition (observed.poolComposition parent).1 atTx indexed present

end Zcash.Validation.Historical.UtxoProvenance
