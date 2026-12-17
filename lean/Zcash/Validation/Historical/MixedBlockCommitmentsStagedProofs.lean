module

public import Zcash.Commitments.AuthorizationMerkle.BatchProofs
public import Zcash.Commitments.TransactionMerkle.BatchProofs
public import Zcash.Primitives.Sha256.Batch.Proofs
public import Zcash.Transaction.AuthorizationCommitment.V6.Proofs
public import Zcash.Transaction.Digest.V5.StagedProofs
public import Zcash.Transaction.Digest.V6.StagedProofs
public import Zcash.Transaction.Identity.V6.Proofs
public import Zcash.Validation.Historical.MixedBlockCommitmentsStaged
public import Zcash.Validation.Historical.MixedBlockCommitmentsProofs

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockCommitments.Staged

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Sha256 (Interpretation)
open Zcash.Types (Hash32)

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

private theorem id_bind (value : α) (next : α → Id β) : value >>= next = next value := rfl
private theorem id_pure (value : α) : (pure value : Id α) = value := rfl
attribute [local simp] id_bind id_pure

mutual
  theorem workFits_iff (limit : Nat) (work : Zcash.Transaction.Digest.V5.Staged.Work) :
      workFits limit work = true ↔
        Zcash.Transaction.Digest.V5.Staged.Work.Fits limit work := by
    cases work with
    | done stage digest => simp [workFits, Zcash.Transaction.Digest.V5.Staged.Work.Fits]
    | hash stage person leading children suffix =>
        simp [workFits, Zcash.Transaction.Digest.V5.Staged.Work.Fits, worksFit_iff]

  theorem worksFit_iff (limit : Nat) (works : List Zcash.Transaction.Digest.V5.Staged.Work) :
      worksFit limit works = true ↔
        Zcash.Transaction.Digest.V5.Staged.Work.FitsChildren limit works := by
    cases works with
    | nil => simp [worksFit, Zcash.Transaction.Digest.V5.Staged.Work.FitsChildren]
    | cons work works =>
        simp [worksFit, Zcash.Transaction.Digest.V5.Staged.Work.FitsChildren, workFits_iff,
          worksFit_iff]
end

theorem v5Fits_iff (node : Zcash.Transaction.Digest.V5.Node) :
    v5Fits node = true ↔ Zcash.Transaction.Digest.V5.Staged.WithinLimit node := by
  simpa [v5Fits, Zcash.Transaction.Digest.V5.Staged.WithinLimit] using
    workFits_iff Zcash.Primitives.Blake2b256.Batch.maxInputBytes
      (Zcash.Transaction.Digest.V5.Staged.compile node)

private theorem V5WithinLimit.executable {view : Zcash.Transaction.V5.View}
    (within : V5WithinLimit view) :
    Zcash.Transaction.Digest.V5.Staged.WithinLimit (Zcash.Transaction.Identity.V5.tree view) ∧
    Zcash.Transaction.Digest.V5.Staged.WithinLimit
      (Zcash.Transaction.AuthorizationCommitment.V5.tree view) := by
  obtain ⟨⟨identity, identitySpec, identityLimit⟩, ⟨authorization, authorizationSpec, authorizationLimit⟩⟩ := within
  exact ⟨identitySpec.canonical ▸ identityLimit, authorizationSpec.unique ▸ authorizationLimit⟩

private theorem V6WithinLimit.executable {view : Zcash.Transaction.V6.View}
    (within : V6WithinLimit view) :
    Zcash.Transaction.Digest.V5.Staged.WithinLimit (Zcash.Transaction.Identity.V6.tree view) ∧
    Zcash.Transaction.Digest.V5.Staged.WithinLimit
      (Zcash.Transaction.AuthorizationCommitment.V6.tree view) := by
  obtain ⟨⟨identity, identitySpec, identityLimit⟩, ⟨authorization, authorizationSpec, authorizationLimit⟩⟩ := within
  exact ⟨identitySpec.canonical ▸ identityLimit, authorizationSpec.canonical ▸ authorizationLimit⟩

theorem checkV5Resources_success (index : Nat) (view : Zcash.Transaction.V5.View)
    (within : V5WithinLimit view) : checkV5Resources index view = .ok () := by
  obtain ⟨identity, authorization⟩ := within.executable
  have identityValue := (v5Fits_iff _).mpr identity
  have authorizationValue := (v5Fits_iff _).mpr authorization
  simp [checkV5Resources, identityValue, authorizationValue]

theorem checkV6Resources_success (index : Nat) (view : Zcash.Transaction.V6.View)
    (within : V6WithinLimit view) : checkV6Resources index view = .ok () := by
  obtain ⟨identity, authorization⟩ := within.executable
  have identityValue := (v5Fits_iff _).mpr identity
  have authorizationValue := (v5Fits_iff _).mpr authorization
  simp [checkV6Resources, identityValue, authorizationValue]

theorem checkPlanResources_success (index : Nat) (transactions : List MixedBlockProjection.PlannedTransaction)
    (within : PlanWithinLimit transactions) : checkPlanResources index transactions = .ok () := by
  induction transactions generalizing index with
  | nil => rfl
  | cons transaction transactions induction =>
      cases transaction with
      | preV5 view domain bounded =>
          simpa [checkPlanResources] using induction (index + 1) within
      | v5 view admission =>
          have checked := checkV5Resources_success index view within.1
          have continued := induction (index + 1) within.2
          simp [checkPlanResources, checked, continued]
      | v6 view admission =>
          have checked := checkV6Resources_success index view within.1
          have continued := induction (index + 1) within.2
          simp [checkPlanResources, checked, continued]

theorem checkResources_success {plan : MixedBlockProjection.Plan}
    (bound : ResourceBound plan) : checkResources plan = .ok () := by
  have raw : (rawBytes plan).size ≤ maxRawBytes := bound.1
  have header : (headerBytes plan).size ≤ Zcash.Primitives.Sha256.Batch.maxInputBytes := bound.2.1
  have legacy : (legacyInputs 0 plan.transactions).all
      (fun input => decide (input.2.size ≤ Zcash.Primitives.Sha256.Batch.maxInputBytes)) = true := by
    simpa [LegacyWithinLimit, Zcash.Primitives.Sha256.Batch.IndexedWithinLimit, List.all_eq_true]
      using bound.2.2.1
  have planned : checkPlanResources 0 plan.transactions = .ok () :=
    checkPlanResources_success 0 plan.transactions bound.2.2.2
  simp [checkResources, raw, header, legacy, planned]

theorem preflight_success {cursor : Cursor} {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact cursor = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : ResourceBound plan) : preflight cursor = .ok plan := by
  simp [preflight, planned, count, checkResources_success bound]

def expectedLegacyIdentities (sha : Interpretation) : Nat →
    List MixedBlockProjection.PlannedTransaction → List Hash32
  | _, [] => []
  | index, .preV5 view _ _ :: transactions =>
      Zcash.Transaction.Identity.PreV5.identify sha
        (Zcash.Transaction.Identity.PreV5.originalBytes
          (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor view)) ::
        expectedLegacyIdentities sha (index + 1) transactions
  | index, .v5 _ _ :: transactions => expectedLegacyIdentities sha (index + 1) transactions
  | index, .v6 _ _ :: transactions => expectedLegacyIdentities sha (index + 1) transactions

theorem legacyInputs_hashes (sha : Interpretation) (index : Nat)
    (transactions : List MixedBlockProjection.PlannedTransaction) :
    (legacyInputs index transactions).map
        (fun input => (sha (sha input.2).val).toHash32) =
      expectedLegacyIdentities sha index transactions := by
  induction transactions generalizing index with
  | nil => rfl
  | cons transaction transactions induction =>
      cases transaction <;>
        simp [legacyInputs, expectedLegacyIdentities, induction,
          Zcash.Transaction.Identity.PreV5.identify,
          Zcash.Transaction.Identity.PreV5.doubleDigest]

theorem preV5_fields_staged (sha : Interpretation) (view : Zcash.Transaction.Supported.View)
    (domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view)
    (bounded : view.outputs.length ≤ UInt32.size) :
    Zcash.Validation.Historical.SupportedProjection.fields
      (fun _ => Zcash.Transaction.Identity.PreV5.identify sha
        (Zcash.Transaction.Identity.PreV5.originalBytes
          (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor view)))
      (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor view)
      view domain bounded =
    Zcash.Validation.Historical.SupportedProjection.fields
      (Zcash.Transaction.Identity.PreV5.identify sha)
      (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor view)
      view domain bounded := by
  cases view <;>
    simp only [Zcash.Validation.Historical.SupportedProjection.fields,
      Zcash.Validation.Historical.SupportedProjection.fieldsWithJoinSplits,
      Zcash.Validation.Historical.LegacyProjection.fieldsWithComponents,
      Zcash.Transaction.Identity.PreV5.originalBytes,
      Zcash.Validation.Historical.LegacyProjection.originalBytes]
theorem projectTransactionsM_truthful
    (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
      List Zcash.Primitives.Blake2b256.Batch.Reply)
    (truth : ∀ requests, Zcash.Primitives.Blake2b256.Batch.Truthful blake requests
      (exchange requests))
    (job index : Nat) (transactions : List MixedBlockProjection.PlannedTransaction)
    (within : PlanWithinLimit transactions) (sha : Interpretation) :
    projectTransactionsM (m := Id) exchange job index transactions
      (expectedLegacyIdentities sha index transactions) =
      .ok (MixedBlockProjection.projectTransactions sha blake index transactions) := by
  induction transactions generalizing index with
  | nil => rfl
  | cons transaction transactions induction =>
      cases transaction with
      | preV5 view domain bounded =>
          simp only [projectTransactionsM, expectedLegacyIdentities,
            MixedBlockProjection.projectTransactions, MixedBlockProjection.projectTransaction]
          rw [induction (index + 1) within]
          simp only [id_bind, id_pure]
          exact congrArg Except.ok (congrArg (fun transaction =>
            transaction :: MixedBlockProjection.projectTransactions sha blake (index + 1) transactions)
            (preV5_fields_staged sha view domain bounded))
      | v5 view admission =>
          let scope : Zcash.Transaction.Digest.V5.Staged.Scope :=
            { job, occurrence := index, index := 0, signingRequest := none }
          obtain ⟨identityBound, authorizationBound⟩ := within.1.executable
          have transactionId := Zcash.Transaction.Digest.V5.Staged.run_truthful blake exchange truth
            scope (Zcash.Transaction.Identity.V5.tree view) identityBound
          have authorization := Zcash.Transaction.Digest.V5.Staged.run_truthful blake exchange truth
            scope (Zcash.Transaction.AuthorizationCommitment.V5.tree view) authorizationBound
          have rest := induction (index + 1) within.2
          simp [projectTransactionsM, expectedLegacyIdentities, scope, transactionId, authorization,
            rest, MixedBlockProjection.projectTransactions, MixedBlockProjection.projectTransaction,
            Zcash.Validation.Historical.V5ComputedProjection.computed,
            Zcash.Transaction.Identity.V5.digest,
            Zcash.Transaction.AuthorizationCommitment.V5.digest]
      | v6 view admission =>
          let scope := Zcash.Transaction.Digest.V6.Staged.scope job index 0 none
          obtain ⟨identityBound, authorizationBound⟩ := within.1.executable
          have transactionId := Zcash.Transaction.Digest.V6.Staged.identity_truthful
            blake exchange truth job index Zcash.Primitives.Blake2b256.Batch.maxInputBytes view identityBound
          have authorization := Zcash.Transaction.Digest.V6.Staged.authorization_truthful
            blake exchange truth job index Zcash.Primitives.Blake2b256.Batch.maxInputBytes view authorizationBound
          have rest := induction (index + 1) within.2
          simp [projectTransactionsM, expectedLegacyIdentities, transactionId, authorization,
            rest, MixedBlockProjection.projectTransactions, MixedBlockProjection.projectTransaction,
            Zcash.Validation.Historical.V6ComputedProjection.computed,
            Zcash.Transaction.Identity.V6.digest,
            Zcash.Transaction.AuthorizationCommitment.V6.digest]

/-- A preflight refusal is already an outcome in the ambient transport;
neither exchange is involved in obtaining it. -/
theorem decodeExactM_preflight_error [Monad m]
    (shaExchange : List Zcash.Primitives.Sha256.Batch.Request → m (List Zcash.Primitives.Sha256.Batch.Reply))
    (blakeExchange : List Zcash.Primitives.Blake2b256.Batch.Request → m (List Zcash.Primitives.Blake2b256.Batch.Reply))
    (job : Nat) (cursor : Cursor) (error : Error)
    (refused : preflight cursor = .error error) :
    decodeExactM shaExchange blakeExchange job cursor = pure (.error error) := by
  simp only [decodeExactM, refused]

/-- Every checked digest in the actual staged decoder refines the same
original source and message as the pure construction. Compare successful
results without identifying structural errors with transport errors. -/
theorem decodeExactM_truthful (sha : Interpretation) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (shaExchange : List Zcash.Primitives.Sha256.Batch.Request → List Zcash.Primitives.Sha256.Batch.Reply)
    (blakeExchange : List Zcash.Primitives.Blake2b256.Batch.Request → List Zcash.Primitives.Blake2b256.Batch.Reply)
    (job : Nat) {cursor : Cursor} {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact cursor = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : ResourceBound plan)
    (shaTruth : ∀ requests, Zcash.Primitives.Sha256.Batch.Truthful sha requests (shaExchange requests))
    (blakeTruth : ∀ requests, Zcash.Primitives.Blake2b256.Batch.Truthful blake requests (blakeExchange requests))
    (result : MixedBlockCommitments.Result) :
    decodeExactM (m := Id) shaExchange blakeExchange job cursor = .ok result ↔
      MixedBlockCommitments.decodeExact sha blake cursor = .ok result := by
  let projection := plan.project sha blake
  have rawAllowed : (rawBytes plan).size ≤ Zcash.Primitives.Sha256.Batch.maxInputBytes :=
    Nat.le_trans bound.1 (by decide)
  have raw : Zcash.Primitives.Sha256.Batch.runSingleDigestM (m := Id) shaExchange job .blockFingerprint 0
      (rawBytes plan) = .ok (sha (rawBytes plan)) :=
    Zcash.Primitives.Sha256.Batch.runSingleDigest_truthful sha shaExchange job .blockFingerprint 0
      (rawBytes plan) rawAllowed shaTruth
  have fingerprint : fingerprintM (m := Id) shaExchange job plan =
      .ok (MixedBlockProjection.fingerprintValue (sha (rawBytes plan))) := by
    unfold fingerprintM
    rw [id_bind, raw]
    rfl
  have headerHash : Zcash.Primitives.Sha256.Batch.runDoubleAtM (m := Id) shaExchange job .blockHeader 0
      (headerBytes plan) = .ok (MixedBlockProjection.headerIdentity sha (headerBytes plan)) :=
    Zcash.Primitives.Sha256.Batch.runDoubleAt_truthful sha shaExchange job .blockHeader 0
      (headerBytes plan) bound.2.1 shaTruth
  have header : headerM (m := Id) shaExchange job plan =
      .ok (MixedBlockProjection.headerIdentity sha (headerBytes plan)) := by
    unfold headerM
    change (Zcash.Primitives.Sha256.Batch.runDoubleAtM (m := Id) shaExchange job .blockHeader 0
        (headerBytes plan) >>= _) = _
    rw [id_bind, headerHash]
    rfl
  have legacy : Zcash.Primitives.Sha256.Batch.runDoubleIndexedM (m := Id) shaExchange job .transactions
      (legacyInputs 0 plan.transactions) = .ok (expectedLegacyIdentities sha 0 plan.transactions) := by
    rw [← legacyInputs_hashes]
    exact Zcash.Primitives.Sha256.Batch.runDoubleIndexed_truthful sha shaExchange job .transactions
      (legacyInputs 0 plan.transactions) bound.2.2.1 shaTruth
  have transactions := projectTransactionsM_truthful blake blakeExchange blakeTruth job 0
    plan.transactions bound.2.2.2 sha
  have tree : Zcash.Commitments.TransactionMerkle.reduceBatchesM (m := Id) shaExchange job
      projection.transactionLeaves.length 0 false projection.transactionLeaves =
        .ok (Zcash.Commitments.TransactionMerkle.reduce sha projection.transactionLeaves) := by
    rw [Zcash.Commitments.TransactionMerkle.reduceBatchesM_truthful sha shaExchange shaTruth
      job _ 0 false _ (Nat.le_refl _)]
    simp
  have assemble : plan.assemble (MixedBlockProjection.fingerprintValue (sha (rawBytes plan)))
      (MixedBlockProjection.headerIdentity sha (headerBytes plan))
      (MixedBlockProjection.projectTransactions sha blake 0 plan.transactions) = projection := rfl
  have stagedAuth := Zcash.Commitments.AuthorizationMerkle.reduceM_truthful blake blakeExchange
    blakeTruth job projection.authorizationLeaves maxPaddedLeaves
  unfold decodeExactM
  rw [preflight_success planned count bound]
  simp only [id_bind, fingerprint, header, legacy, transactions, assemble, tree, stagedAuth, id_pure]
  have pureStep : MixedBlockCommitments.decodeExact sha blake cursor =
      fromProjection sha blake projection := by
    simp [MixedBlockCommitments.decodeExact, planned, count, projection]
  rw [pureStep]
  cases reduced : Zcash.Commitments.AuthorizationMerkle.reduce blake projection.authorizationLeaves maxPaddedLeaves <;>
    simp [fromProjection, reduced] <;> exact ⟨Except.ok.inj, congrArg Except.ok⟩

/-- A successful truthful run exposes exactly the whole-block source
relation, not a certificate supplied by the primitive provider. -/
theorem decodeExactM_source (sha : Interpretation) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (shaExchange : List Zcash.Primitives.Sha256.Batch.Request → List Zcash.Primitives.Sha256.Batch.Reply)
    (blakeExchange : List Zcash.Primitives.Blake2b256.Batch.Request → List Zcash.Primitives.Blake2b256.Batch.Reply)
    (job : Nat) {cursor : Cursor} {plan : MixedBlockProjection.Plan}
    (planned : MixedBlockProjection.planExact cursor = .ok plan)
    (count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok ())
    (bound : ResourceBound plan)
    (shaTruth : ∀ requests, Zcash.Primitives.Sha256.Batch.Truthful sha requests (shaExchange requests))
    (blakeTruth : ∀ requests, Zcash.Primitives.Blake2b256.Batch.Truthful blake requests (blakeExchange requests))
    {result : MixedBlockCommitments.Result}
    (success : decodeExactM (m := Id) shaExchange blakeExchange job cursor = .ok result) :
    MixedBlockCommitments.Source sha blake cursor result :=
  MixedBlockCommitments.decodeExact_sound sha blake <|
    (decodeExactM_truthful sha blake shaExchange blakeExchange job planned count bound shaTruth blakeTruth result).mp success

/-- Ideal providers finish every independently framed, preflightable
nonempty block within the declared message and tree bounds. -/
theorem decodeExactM_ideal (sha : Interpretation) (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (job : Nat) {cursor : Cursor} {plan : MixedBlockProjection.Plan}
    (wire : Zcash.Block.Supported.ViewWireSpec cursor plan.view { cursor with position := cursor.limit })
    (framed : plan.Framed) (nonempty : 0 < plan.view.transactions.length)
    (bounded : plan.view.transactions.length ≤ maxPaddedLeaves) (resource : ResourceBound plan) :
    ∃ result, decodeExactM (m := Id) (Zcash.Primitives.Sha256.Batch.ideal sha)
      (Zcash.Primitives.Blake2b256.Batch.ideal blake) job cursor = .ok result ∧
      MixedBlockCommitments.Source sha blake cursor result := by
  have planned := MixedBlockProjection.planExact_complete wire framed
  have count : MixedBlockCommitments.checkCount plan.view.transactions.length = .ok () := by
    simp [checkCount, Nat.ne_of_gt nonempty, Nat.not_lt_of_ge bounded]
  obtain ⟨result, pureSuccess, source⟩ :=
    MixedBlockCommitments.decodeExact_complete sha blake ⟨plan, wire, framed, nonempty, bounded⟩
  exact ⟨result, (decodeExactM_truthful sha blake _ _ job planned count resource
    (Zcash.Primitives.Sha256.Batch.ideal_truthful sha)
    (Zcash.Primitives.Blake2b256.Batch.ideal_truthful blake) result).mpr pureSuccess, source⟩

end Zcash.Validation.Historical.MixedBlockCommitments.Staged
