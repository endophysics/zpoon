module

public import Zcash.Validation.Historical.ActionAuthorizationSpec
public import Zcash.Validation.Historical.V5PreparedContextProofs
public import Zcash.Chain.Historical.PoolCompositionProofs

@[expose] public section

namespace Zcash.Validation.Historical.ActionAuthorization

open Zcash.Chain.Historical Zcash.Chain.Historical.PoolLedger
open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Upgrades.Historical Zcash.Network.Historical
open Zcash.Transaction
open Zcash.Pools.Orchard.Historical (Bundle CircuitRevision SourceBundle SourceCanonicalProofLength)
open Zcash.Pools.Orchard.WireV5

def isActionVerify (job : Job) : Bool :=
  match job.kind with
  | .orchardVerify | .ironwoodVerify => true
  | _ => false

def verifyJob (state : State) (block : Block) (pool : Pool) (ordinal : Nat)
    (previous : List Output) : Job :=
  semanticBaseJob state block pool.jobKind ordinal 0 previous ByteArray.empty ByteArray.empty [] none

/-- The standalone inventory walks transactions and their prepared context lists
in lockstep. Each transaction contributes Orchard first, then Ironwood, with
no entry for an absent bundle. The default agrees with the total canonical
planner; an admitted transaction has an actual indexed context. -/
def sourceVerifyJobs (state : State) (block : Block) :
    List (List Output) → Nat → List Transaction → List Job
  | _, _, [] => []
  | contexts, ordinal, tx :: txs =>
      (if tx.orchard.isSome then [verifyJob state block .orchard ordinal (contexts.headD [])] else []) ++
      (if tx.ironwood.isSome then [verifyJob state block .ironwood ordinal (contexts.headD [])] else []) ++
      sourceVerifyJobs state block (contexts.drop 1) (ordinal + 1) txs

private theorem filterOptional (p : Prop) [Decidable p] (job : Job) :
    (if p then [job] else []).filter isActionVerify =
      if p ∧ isActionVerify job = true then [job] else [] := by
  by_cases chosen : p <;> cases kept : isActionVerify job <;> simp [chosen, kept]

private theorem filterOptionalElse (p : Prop) [Decidable p] (job : Job) :
    (if p then [] else [job]).filter isActionVerify =
      if ¬p ∧ isActionVerify job = true then [job] else [] := by
  by_cases chosen : p <;> cases kept : isActionVerify job <;> simp [chosen, kept]

private theorem joinSplitProofs_not_verify (state : State) (block : Block) (era : Era)
    (txIndex index : Nat) (splits : List Zcash.Pools.Sprout.JoinSplit) :
    (semanticJoinSplitProofJobs state block era txIndex index splits).filter isActionVerify = [] := by
  induction splits generalizing index with
  | nil => rfl
  | cons _ rest ih =>
      cases era <;> simp only [semanticJoinSplitProofJobs, List.filter_cons, isActionVerify,
        semanticBaseJob, Bool.false_eq_true, ite_false, ih]

private theorem joinSplits_not_verify (state : State) (block : Block) (era : Era)
    (ordinal : Nat) (tx : Transaction) :
    (semanticJoinSplitJobs state block era ordinal tx).filter isActionVerify = [] := by
  cases splits : tx.joinSplits <;>
    simp only [semanticJoinSplitJobs, splits, List.filter_nil, List.filter_cons,
      isActionVerify, semanticBaseJob, Bool.false_eq_true, ite_false, joinSplitProofs_not_verify]

/-- Exact list equality preserves each occurrence even if its bundle, proof,
or previous-output bytes coincide with those of another occurrence. -/
theorem transaction_verify_jobs (state : State) (block : Block) (era : Era)
    (contexts : List (List Output)) (start : Nat) (txs : List Transaction) :
    (semanticTransactionJobs state block era contexts start txs).filter isActionVerify =
      sourceVerifyJobs state block contexts start txs := by
  induction txs generalizing contexts start with
  | nil => rfl
  | cons _ _ ih =>
      simp only [semanticTransactionJobs, sourceVerifyJobs, List.filter_append, List.filter_cons,
        filterOptional, joinSplits_not_verify, ih, verifyJob, Pool.jobKind, isActionVerify,
        semanticBaseJob, Bool.false_eq_true, and_false, ite_false, List.nil_append,
        List.append_nil, and_true]

theorem canonical_verify_jobs {prepared : Prepared} (canonical : CanonicalPlan prepared) :
    prepared.jobs.filter isActionVerify =
      sourceVerifyJobs prepared.before prepared.block prepared.scriptContexts 0 prepared.block.transactions := by
  rw [canonical]
  simp only [CanonicalNativePlan, List.filter_append, List.filter_cons, List.filter_nil,
    transaction_verify_jobs, filterOptional, filterOptionalElse, isActionVerify, semanticBaseJob,
    Bool.false_eq_true, and_false, ite_false, List.append_nil]

private theorem sourceVerifyJobs_member {state : State} {block : Block} {pool : Pool}
    {tx : Transaction} {bundle : Bundle} {previous : List Output}
    (present : pool.projected tx = some bundle) (txs : List Transaction) (contexts : List (List Output))
    (start ordinal : Nat) (atTx : txs[ordinal]? = some tx) (atContext : contexts[ordinal]? = some previous) :
    verifyJob state block pool (start + ordinal) previous ∈ sourceVerifyJobs state block contexts start txs := by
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
          rw [sourceVerifyJobs, context, Nat.add_zero]
          cases pool with
          | orchard => simp [show tx.orchard = some bundle from present]
          | ironwood => simp [show tx.ironwood = some bundle from present]
      | succ ordinal =>
          have later : (contexts.drop 1)[ordinal]? = some previous := by
            cases contexts with
            | nil => simp at atContext
            | cons _ _ => simpa using atContext
          have member := ih (contexts.drop 1) (start + 1) ordinal (by simpa using atTx) later
          simp only [sourceVerifyJobs, List.mem_append]
          exact Or.inr (by simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 ordinal] using member)

theorem verify_job_member {prepared : Prepared} (canonical : CanonicalPlan prepared)
    {pool : Pool} {ordinal : Nat} {tx : Transaction} {bundle : Bundle} {previous : List Output}
    (atTx : prepared.block.transactions[ordinal]? = some tx) (present : pool.projected tx = some bundle)
    (atContext : prepared.scriptContexts[ordinal]? = some previous) :
    verifyJob prepared.before prepared.block pool ordinal previous ∈ prepared.jobs := by
  have filtered : verifyJob prepared.before prepared.block pool ordinal previous ∈
      prepared.jobs.filter isActionVerify := by
    rw [canonical_verify_jobs canonical]
    simpa only [Nat.zero_add] using sourceVerifyJobs_member present _ _ 0 ordinal atTx atContext
  exact (List.mem_filter.mp filtered).1

private theorem receipt_shape_for_member {prepared : Prepared} {jobs : List Job} {receipts : List Receipt}
    (exactShapes : ExactNativeReceiptShapes prepared jobs receipts) {job : Job} (member : job ∈ jobs) :
    ∃ receipt, (job, receipt) ∈ jobs.zip receipts ∧ SourceReceiptShape prepared job receipt := by
  induction jobs generalizing receipts with
  | nil => simp at member
  | cons head jobs ih =>
      cases receipts with
      | nil => exact False.elim exactShapes
      | cons receipt receipts =>
          obtain ⟨shape, rest⟩ := exactShapes
          rcases List.mem_cons.mp member with rfl | later
          · exact ⟨receipt, by simp, shape⟩
          · obtain ⟨reply, paired, shape⟩ := ih rest later
            exact ⟨reply, List.mem_cons_of_mem _ paired, shape⟩

/-- The canonical, exactly indexed job has a successful owning receipt at its
position in the actual zip. No receipt counts identify the owner. -/
theorem verify_job_receipt {prepared : Prepared} {receipts : List Receipt}
    (canonical : CanonicalPlan prepared) (shapes : ExactNativeReceiptShapes prepared prepared.jobs receipts)
    {pool : Pool} {ordinal : Nat} {tx : Transaction} {bundle : Bundle} {previous : List Output}
    (atTx : prepared.block.transactions[ordinal]? = some tx) (present : pool.projected tx = some bundle)
    (atContext : prepared.scriptContexts[ordinal]? = some previous) :
    let job := verifyJob prepared.before prepared.block pool ordinal previous
    ∃ receipt, (job, receipt) ∈ prepared.jobs.zip receipts ∧ SourceReceiptShape prepared job receipt :=
  receipt_shape_for_member shapes (verify_job_member canonical atTx present atContext)

/-- Semantic native meaning is an additional premise, applied to the very
pair found in the successful execution, not inferred from that success. -/
theorem exact_native_meaning_at {primitives : HistoricalPrimitives} {context : NativeBlockContext}
    {prepared : Prepared} {jobs : List Job} {receipts : List Receipt} {job : Job} {receipt : Receipt}
    (meanings : ExactNativeMeanings primitives context prepared jobs receipts)
    (paired : (job, receipt) ∈ jobs.zip receipts) : SourceNativeJob primitives context job receipt := by
  induction jobs generalizing receipts with
  | nil => simp at paired
  | cons head jobs ih =>
      cases receipts with
      | nil => simp at paired
      | cons reply receipts =>
          obtain ⟨_, meaning, rest⟩ := meanings
          simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at paired
          rcases paired with ⟨rfl, rfl⟩ | later
          · exact meaning
          · exact ih rest later

private structure ComponentSource (projection : MixedBlockProjection.Projection) (raw : ByteArray)
    (ordinal : Nat) (pool : Pool) (era : Era) (bundle : Bundle)
    (transaction : TxView) (component : View) (tail : Tail.View) : Prop where
  original : projection.view.transactions[ordinal]? = some transaction.supported
  wire : transaction.Wire
  bytes : transaction.bytes = raw
  within : transaction.span.Within projection.view.span
  allowed : transaction.EraAllowed era
  branch : transaction.branch = branchId era
  region : transaction.region pool = some component
  tailAt : component.tail = some tail
  flags : tail.flags.toNat < pool.rawFlagsBound
  balance : bundle.valueBalance = tail.balance
  length : bundle.actions.length = component.actions.length
  anchor : bundle.anchor = tail.anchor
  proofLength : bundle.proofLength = tail.proof.length

private theorem componentTail {component : View} {project : Tail.View → Bundle} {bundle : Bundle}
    (selected : component.tail.map project = some bundle) :
    ∃ tail, component.tail = some tail ∧ project tail = bundle := by
  cases tailAt : component.tail with
  | none => simp [tailAt] at selected
  | some tail => exact ⟨tail, rfl, by simpa only [tailAt, Option.map_some, Option.some.injEq] using selected⟩

private theorem v5_allowed {era : Era} {tx : Transaction} (supported : era ≠ .unsupportedNu7)
    (format : SourceTransactionFormat era tx) (version : tx.version = 5)
    (flagged : tx.overwintered = true) : era.hasOrchard = true := by
  cases era <;> simp [SourceTransactionFormat, version, flagged, Era.hasOrchard] at format ⊢
  exact False.elim (supported rfl)

private theorem v6_allowed {era : Era} {tx : Transaction} (supported : era ≠ .unsupportedNu7)
    (format : SourceTransactionFormat era tx) (version : tx.version = 6)
    (flagged : tx.overwintered = true) : era.hasIronwood = true := by
  cases era <;> simp [SourceTransactionFormat, version, flagged, Era.hasIronwood] at format ⊢
  exact False.elim (supported rfl)

private theorem branch_agreement {era : Era} {tx : Transaction} {branch : Nat}
    (modern : SourceModernAuthorization tx) (admitted : SourceBranchAuthorization era tx)
    (original : tx.consensusBranchId = some branch) : branch = branchId era := by
  simp only [SourceBranchAuthorization, ite_eq_left modern, original, Option.some.injEq] at admitted
  exact admitted.2.1

private theorem component_source {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {raw : ByteArray} {projection : MixedBlockProjection.Projection} {ordinal : Nat}
    {tx : Transaction} {planned : MixedBlockProjection.PlannedTransaction}
    {era : Era} {consensus : Consensus} {pool : Pool} {bundle : Bundle}
    (framed : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ projection.view ⟨raw, raw.size, raw.size⟩)
    (atView : projection.view.transactions[ordinal]? = some planned.view)
    (roles : MixedBlockProjection.TransactionSource sha hash ordinal [planned] [tx])
    (supported : era ≠ .unsupportedNu7) (format : SourceTransactionFormat era tx)
    (admittedBranch : SourceBranchAuthorization era tx) (orchard : SourceOrchardBundle consensus tx)
    (present : pool.projected tx = some bundle) :
    ∃ transaction component tail, ComponentSource projection raw ordinal pool era bundle transaction component tail := by
  cases roles with
  | @preV5 _ view domain _ _ _ _ _ fields _ =>
      rw [fields] at present
      cases view <;> cases pool <;> first | exact False.elim domain | cases present
  | @v5 _ view admission _ _ _ _ _ _ _ fields _ =>
      have indexed : projection.view.transactions[ordinal]? = some (.v5 view) := atView
      obtain ⟨wire, bytes, _, within⟩ := framed.v5_transaction_at indexed
      have selection : V5.SelectsV5 view.version view.groupId := wire.2.2.2.choose_spec.2.1
      obtain ⟨overwintered, version, _⟩ := selection
      have versionEq : tx.version = 5 := by rw [fields]; exact congrArg Int.ofNat version
      have flagged : tx.overwintered = true := by rw [fields]; exact overwintered
      have branchEq : tx.consensusBranchId = some view.branchId.toNat := by rw [fields]; rfl
      have branch := branch_agreement ⟨flagged, Or.inl versionEq⟩ admittedBranch branchEq
      cases pool with
      | ironwood => rw [fields] at present; cases present
      | orchard =>
          have projected : tx.orchard = (V5Projection.fields view).orchardBundle := by rw [fields]; rfl
          obtain ⟨tail, tailAt, rfl⟩ := componentTail (component := view.orchard) (projected.symm.trans present)
          exact ⟨.v5 view, view.orchard, tail, indexed, wire, bytes, within,
            v5_allowed supported format versionEq flagged, branch, rfl, tailAt, admission.orchardFlags tail tailAt,
            rfl, List.length_map _, rfl, rfl⟩
  | @v6 _ view admission _ _ _ record _ =>
      have indexed : projection.view.transactions[ordinal]? = some (.v6 view) := atView
      obtain ⟨wire, bytes, _, within⟩ := framed.v6_transaction_at indexed
      have selection : V6.SelectsV6 view.version view.groupId := wire.2.2.choose_spec.2.1
      obtain ⟨overwintered, version, _⟩ := selection
      have versionEq := record.version.trans (congrArg Int.ofNat version)
      have flagged := record.overwintered.trans overwintered
      have branch := branch_agreement ⟨flagged, Or.inr versionEq⟩ admittedBranch record.branchId
      have allowed := v6_allowed supported format versionEq flagged
      cases pool with
      | orchard =>
          have disabled := orchard.2 bundle present
          obtain ⟨tail, tailAt, rfl⟩ := componentTail (component := view.orchard) (record.orchard.symm.trans present)
          have flags := admission.2.2.1
          change V6Projection.componentFlagsBelow 8 view.orchard at flags
          simp only [V6Projection.componentFlagsBelow, tailAt] at flags
          change V6Projection.Body.enableCrossAddress tail.flags = false at disabled
          have below : tail.flags.toNat < 4 := by
            simp only [V6Projection.Body.enableCrossAddress, decide_eq_false_iff_not] at disabled
            omega
          exact ⟨.v6 view, view.orchard, tail, indexed, wire, bytes, within, allowed, branch,
            rfl, tailAt, below, rfl, List.length_map _, rfl, rfl⟩
      | ironwood =>
          obtain ⟨tail, tailAt, rfl⟩ := componentTail (component := view.ironwood) (record.ironwood.symm.trans present)
          have flags := admission.2.2.2
          change V6Projection.componentFlagsBelow 8 view.ironwood at flags
          simp only [V6Projection.componentFlagsBelow, tailAt] at flags
          exact ⟨.v6 view, view.ironwood, tail, indexed, wire, bytes, within, allowed, branch,
            rfl, tailAt, flags, rfl, List.length_map _, rfl, rfl⟩

private theorem selected_revision {view : TxView} {pool : Pool} {era : Era} {component : View}
    (allowed : view.EraAllowed era) (region : view.region pool = some component) :
    ∃ revision, pool.revision era = some revision := by
  cases view with
  | v5 view =>
      cases pool with
      | ironwood => simp [TxView.region] at region
      | orchard => cases era <;> simp [TxView.EraAllowed, Era.hasOrchard, Pool.revision,
          Era.orchardCircuit] at allowed ⊢
  | v6 view =>
      cases pool <;> cases era <;> simp [TxView.EraAllowed, Era.hasIronwood, Pool.revision,
        Era.orchardCircuit] at allowed ⊢

private theorem orchard_canonical_active {consensus : Consensus} {height : Nat}
    {era : Era} {revision : CircuitRevision}
    (selected : sourceEraAt consensus height = some era) (circuit : Pool.orchard.revision era = some revision)
    (canonical : revision ≠ .insecurePreNu62) : activeAt consensus.activations.nu6_2 height = true := by
  cases nu62 : activeAt consensus.activations.nu6_2 height with
  | true => rfl
  | false =>
      by_cases valid : validActivations consensus.activations = true
      · have nu63 := notActiveNu63_of_notActiveNu62 consensus.activations height valid nu62
        have nu7 := notActiveNu7_of_notActiveNu63 consensus.activations height valid nu63
        have nu8 := notActiveNu8_of_notActiveNu7 consensus.activations height valid nu7
        have active (activation : Option Nat) : sourceActiveAt activation height = activeAt activation height := by
          cases activation <;> rfl
        simp only [sourceEraAt, valid, Bool.not_true, Bool.false_eq_true, ite_false, active,
          nu62, nu63, nu7, nu8, List.foldr, Option.some.injEq] at selected
        repeat' split at selected
        all_goals subst era <;> simp_all [Pool.revision, Era.orchardCircuit]
      · simp [sourceEraAt, valid] at selected

/-- Locate a present bundle in the exact original block and pair its canonical
verify job with the corresponding successful receipt. Both coinbase (with its
recorded empty context) and ordinary transactions use the same inventory. -/
theorem owner_of_composition {sha : Sha256.Interpretation} {hash : Blake2b256.Interpretation}
    {before : State} {raw : ByteArray} {receivedAt ordinal : Nat}
    {result : MixedBlockValidation.Accepted} {tx : Transaction} {pool : Pool} {bundle : Bundle}
    (composition : SourceMixedPoolComposition sha hash before raw receivedAt result)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (present : pool.projected tx = some bundle) :
    ∃ (source : Occurrence) (receipt : Receipt), source.Original result.prepared result.commitments.projection raw ∧
      source.pool = pool ∧ source.job.txIndex = ordinal ∧ bundle.valueBalance = source.tail.balance ∧
      source.transaction.span.Within result.commitments.projection.view.span ∧
      (source.job, receipt) ∈ result.prepared.jobs.zip result.receipts ∧
      SourceReceiptShape result.prepared source.job receipt := by
  let prepared := result.prepared
  have step := composition.accepted
  have binding := step.binding
  have preparedTx : prepared.block.transactions[ordinal]? = some tx := by simpa only [prepared, binding.2.1] using atTx
  have atContext : ∃ previous, prepared.scriptContexts[ordinal]? = some previous := by
    cases ordinal with
    | zero => exact ⟨[], V5SignatureDigest.sourcePreparedFold_coinbase_context step.transactionEffects⟩
    | succ index =>
        obtain ⟨previous, _, _, _, _, _, _, _, _, _, _, _, _, _, context, _⟩ :=
          composition.composition.ordered.ordinaryAt (Nat.succ_pos index) atTx
        exact ⟨previous, context⟩
  obtain ⟨previous, context⟩ := atContext
  obtain ⟨receipt, paired, shape⟩ := verify_job_receipt binding.2.2.2 step.exactReceiptShapes preparedTx present context
  obtain ⟨_, planned, atView, rfl, roles⟩ := composition.transactionAt atTx
  have framed : Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ result.commitments.projection.view
      ⟨raw, raw.size, raw.size⟩ := by
    obtain ⟨plan, _, wire, _, _, assembled⟩ := composition.original.1.commitments.projection
    exact congrArg MixedBlockProjection.Projection.view assembled ▸ wire
  obtain ⟨proofs, format, branch, _, _, orchard, ironwood, _⟩ := step.transactions tx (List.mem_of_getElem? atTx)
  obtain ⟨transaction, component, tail, original⟩ := component_source framed atView roles
    step.admission.supportedNext.1 format branch orchard present
  obtain ⟨revision, circuit⟩ := selected_revision original.allowed original.region
  have bundleShape : SourceBundle before.profile.consensus.subsidy.maxMoney (some bundle) := by
    cases pool with
    | orchard => exact (show tx.orchard = some bundle from present) ▸ orchard.1
    | ironwood => exact (show tx.ironwood = some bundle from present) ▸ ironwood
  have size : 0 < component.actions.length ∧ component.actions.length < 2 ^ 16 := by
    have positive : 0 < bundle.actions.length := List.length_pos_iff.mpr bundleShape.1
    simpa only [original.length] using And.intro positive bundleShape.2.1
  have proofSize (canonical : revision ≠ .insecurePreNu62) :
      Zcash.Pools.Orchard.Historical.SourceProofLength component.actions.length tail.proof.length := by
    have exactLength : SourceCanonicalProofLength (some bundle) := by
      cases pool with
      | orchard =>
          exact (show tx.orchard = some bundle from present) ▸ proofs.1
            (orchard_canonical_active step.admission.eraSelected circuit canonical)
      | ironwood => exact (show tx.ironwood = some bundle from present) ▸ proofs.2.1
    simpa only [SourceCanonicalProofLength, original.length, original.proofLength] using exactLength
  let job := verifyJob prepared.before prepared.block pool ordinal previous
  let source : Occurrence := ⟨job, pool, revision, transaction, component, tail⟩
  have selected : source.Selected result.prepared :=
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, context, circuit, original.allowed, original.branch, original.region,
      original.tailAt, size, original.flags, proofSize⟩
  exact ⟨source, receipt, ⟨selected, binding.2.1.symm, original.original, original.bytes, original.wire,
    tx, bundle, preparedTx, present, original.balance, original.length, original.anchor⟩,
    rfl, rfl, original.balance, original.within, paired, shape⟩

end Zcash.Validation.Historical.ActionAuthorization

namespace Zcash.Validation.Historical.UtxoProvenance

open Zcash.Chain.Historical Zcash.Primitives Zcash.Primitives.Historical
open ActionAuthorization

/-- Read the original Action occurrence and the successful receipt that owns
it from one pure or truthful staged mixed observation. -/
theorem MixedStepObservation.actionAuthorizationOwner {sha : Sha256.Interpretation}
    {hash : Blake2b256.Interpretation} {before : State} {raw : ByteArray} {receivedAt ordinal : Nat}
    {result : MixedBlockValidation.Accepted} {tx : Transaction} {pool : Pool}
    {bundle : Zcash.Pools.Orchard.Historical.Bundle}
    (observed : MixedStepObservation sha hash before raw receivedAt result) (parent : AcceptedHistory before)
    (atTx : result.commitments.projection.block.transactions[ordinal]? = some tx)
    (present : pool.projected tx = some bundle) :
    ∃ (source : Occurrence) (receipt : Receipt), source.Original result.prepared result.commitments.projection raw ∧
      source.pool = pool ∧ source.job.txIndex = ordinal ∧ bundle.valueBalance = source.tail.balance ∧
      source.transaction.span.Within result.commitments.projection.view.span ∧
      (source.job, receipt) ∈ result.prepared.jobs.zip result.receipts ∧
      SourceReceiptShape result.prepared source.job receipt :=
  owner_of_composition (observed.poolComposition parent).1 atTx present

end Zcash.Validation.Historical.UtxoProvenance
