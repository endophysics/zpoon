module

public import Zcash.Validation.Offline.Finalize
public import Zcash.Pools.Offline.Proofs

@[expose] public section

namespace Zcash.Validation.Offline

open Zcash.Primitives.Offline

attribute [local simp] bind pure Except.bind Except.pure Except.mapError

/-- The state-only preparation kernel refines an independent semantic relation:
actual snapshot loading, duplicate IDs, coinbase, every ordinary transaction,
exact before/after journals, pool prefixes, fees, and dynamic NSM effects. -/
theorem prepareCore_success_iff (input : Input) (result : Prepared) :
    prepareCore input = .ok result ↔ StatePreparation input result := by
  constructor
  · intro execution
    by_cases supported : Supported input
    · by_cases seed : SeedCoherent input
      · by_cases shape : BlockShape input
        · cases loaded : Zcash.Pools.Transparent.Offline.loadRows input.parent.height.toNat ∅ input.snapshotRows with
          | error error => simp [prepareCore, supported, seed, shape, loaded] at execution
          | ok rows =>
              cases unique : Zcash.Pools.Offline.addNullifiers ∅ (input.transactions.map (fun tx => tx.core.id)) with
              | error error => simp [prepareCore, supported, seed, shape, loaded, unique] at execution
              | ok idSet =>
                  simp only [prepareCore, supported, seed, shape, not_true_eq_false, ite_false,
                    loaded, unique, Except.mapError, bind, Except.bind] at execution
                  cases transactions : input.transactions with
                  | nil => simp [transactions] at execution
                  | cons coinbase ordinary =>
                      cases first : Zcash.Pools.Offline.prepareCoinbase (height input) (UInt32.ofNat input.header.time)
                          (initialState input rows) coinbase with
                      | error error => simp [transactions, first] at execution
                      | ok preparedCoinbase =>
                          cases later : Zcash.Pools.Offline.prepareOrdinaryTransactions (height input) (UInt32.ofNat input.header.time)
                              (outputOwners input) 1 preparedCoinbase.state ordinary with
                          | error error => simp [transactions, first, later] at execution
                          | ok finalState =>
                              by_cases range : Zcash.Pools.Offline.ValidPools
                                  (Zcash.Pools.Offline.childPools (height input).toNat input.pools finalState.sums finalState.fees)
                              · by_cases reserve : Zcash.Accounting.ValidAmount true
                                    ((Zcash.Pools.Offline.childPools (height input).toNat input.pools finalState.sums finalState.fees).nsm - input.pools.nsm)
                                · simp [transactions, first, later, range, reserve] at execution
                                  subst result
                                  exact ⟨supported, seed, shape, rows, idSet, coinbase, ordinary,
                                    preparedCoinbase.state,
                                    (Zcash.Pools.Transparent.Offline.loadRows_success_iff _ _ _ _).mp loaded,
                                    (Zcash.Pools.Offline.addNullifiers_success_iff _ _ _).mp unique,
                                    transactions,
                                    (Zcash.Pools.Offline.prepareCoinbase_success_iff _ _ _ _ _).mp first,
                                    (Zcash.Pools.Offline.prepareOrdinaryTransactions_success_iff _ _ _ _ _ _ _).mp later,
                                    rfl, range, reserve⟩
                                · simp [transactions, first, later, range, reserve] at execution
                              · simp [transactions, first, later, range] at execution
        · simp [prepareCore, supported, seed, shape] at execution
      · simp [prepareCore, supported, seed] at execution
    · simp [prepareCore, supported] at execution
  · rintro ⟨supported, seed, shape, rows, idSet, coinbase, ordinary, afterCoinbase,
      loaded, unique, transactions, first, later, pools, range, reserve⟩
    let preparedCoinbase : Zcash.Pools.Offline.PreparedCoinbase :=
      ⟨afterCoinbase, result.coinbaseTransparent, result.coinbaseValue⟩
    have hl := (Zcash.Pools.Transparent.Offline.loadRows_success_iff _ _ _ _).mpr loaded
    have hu := (Zcash.Pools.Offline.addNullifiers_success_iff _ _ _).mpr unique
    simp only [transactions] at hu
    have hf : Zcash.Pools.Offline.prepareCoinbase (height input) (UInt32.ofNat input.header.time)
        (initialState input rows) coinbase = .ok preparedCoinbase :=
      (Zcash.Pools.Offline.prepareCoinbase_success_iff _ _ _ _ preparedCoinbase).mpr first
    have ht : Zcash.Pools.Offline.prepareOrdinaryTransactions (height input) (UInt32.ofNat input.header.time)
        (outputOwners input) 1 afterCoinbase ordinary = .ok result.finalState :=
      (Zcash.Pools.Offline.prepareOrdinaryTransactions_success_iff _ _ _ _ _ _ _).mpr later
    have validPools : Zcash.Pools.Offline.ValidPools
        (Zcash.Pools.Offline.childPools (height input).toNat input.pools result.finalState.sums result.finalState.fees) := by
      simpa only [← pools] using range
    have validReserve : Zcash.Accounting.ValidAmount true
        ((Zcash.Pools.Offline.childPools (height input).toNat input.pools result.finalState.sums result.finalState.fees).nsm - input.pools.nsm) := by
      simpa only [← pools] using reserve
    have eta : Prepared.mk result.finalState result.coinbaseTransparent result.coinbaseValue
        (Zcash.Pools.Offline.childPools (height input).toNat input.pools result.finalState.sums result.finalState.fees) = result := by
      rw [← pools]
    simpa only [prepareCore, supported, seed, shape, not_true_eq_false, ite_false,
      hl, hu, Except.mapError, bind, Except.bind, transactions, hf, preparedCoinbase,
      ht, validPools, validReserve, pure, Except.pure]
      using congrArg Except.ok eta

/-- The executable pre-dispatch gate succeeds exactly for the independent
header/work and history-metadata applicability relation. -/
theorem checkNativeDispatch_success_iff (input : Input) (prepared : Prepared) :
    checkNativeDispatch input prepared = .ok () ↔ NativeDispatchPrerequisites input prepared := by
  cases context : headerContext input prepared with
  | none =>
      by_cases shape : Zcash.Header.Offline.HeaderShape input.header
      · by_cases parent : input.header.previousHash = digestBytes input.parent.id <;>
          simp [checkNativeDispatch, NativeDispatchPrerequisites, HeaderWorkPrerequisites,
            HeaderRules, context, shape, parent]
      · simp [checkNativeDispatch, NativeDispatchPrerequisites, HeaderWorkPrerequisites,
          HeaderRules, context, shape]
  | some ctx =>
      by_cases shape : Zcash.Header.Offline.HeaderShape input.header
      · by_cases parent : input.header.previousHash = digestBytes input.parent.id
        · by_cases complete : Zcash.Header.Offline.ParentContextComplete input.header ctx
          · by_cases arithmetic : HeaderArithmetic input ctx
            · cases work : Zcash.Header.Offline.targetWork input.header.bits with
              | none =>
                  simp [checkNativeDispatch, NativeDispatchPrerequisites, HeaderWorkPrerequisites,
                    HeaderRules, context, shape, parent, complete, arithmetic, work]
              | some target =>
                  by_cases pow : PowBound input
                  · by_cases cache : input.history.cache.isEmpty = false
                    · by_cases sizeZero : input.history.size = 0
                      · simp [checkNativeDispatch, NativeDispatchPrerequisites,
                          HeaderWorkPrerequisites, HistorySeedMetadata, HeaderRules, context,
                          shape, parent, complete, arithmetic, work, pow, cache, sizeZero]
                      · have size : 0 < input.history.size := Nat.pos_of_ne_zero sizeZero
                        by_cases historyHeight : input.history.height = input.parent.height
                        · simp [checkNativeDispatch, NativeDispatchPrerequisites,
                            HeaderWorkPrerequisites, HistorySeedMetadata, HeaderRules, context,
                            shape, parent, complete, arithmetic, work, pow, cache, sizeZero, size, historyHeight]
                        · simp [checkNativeDispatch, NativeDispatchPrerequisites,
                            HeaderWorkPrerequisites, HistorySeedMetadata, HeaderRules, context,
                            shape, parent, complete, arithmetic, work, pow, cache, sizeZero, size, historyHeight]
                    · simp [checkNativeDispatch, NativeDispatchPrerequisites,
                        HeaderWorkPrerequisites, HistorySeedMetadata, HeaderRules, context,
                        shape, parent, complete, arithmetic, work, pow, cache]
                  · simp [checkNativeDispatch, NativeDispatchPrerequisites, HeaderWorkPrerequisites,
                      HeaderRules, context, shape, parent, complete, arithmetic, work, pow]
            · simp [checkNativeDispatch, NativeDispatchPrerequisites, HeaderWorkPrerequisites,
                HeaderRules, context, shape, parent, complete, arithmetic]
          · simp [checkNativeDispatch, NativeDispatchPrerequisites, HeaderWorkPrerequisites,
              HeaderRules, context, shape, parent, complete]
        · simp [checkNativeDispatch, NativeDispatchPrerequisites, HeaderWorkPrerequisites,
            HeaderRules, context, shape, parent]
      · simp [checkNativeDispatch, NativeDispatchPrerequisites, HeaderWorkPrerequisites,
          HeaderRules, context, shape]

/-- The complete preparation relation is executable and establishes every
native applicability edge before a receipt can be requested. -/
theorem prepare_success_iff (input : Input) (result : Prepared) :
    prepare input = .ok result ↔ Preparation input result := by
  constructor
  · intro execution
    cases core : prepareCore input with
    | error error => simp [prepare, core] at execution
    | ok prepared =>
        cases dispatch : checkNativeDispatch input prepared with
        | error error => simp [prepare, core, dispatch] at execution
        | ok checked =>
            cases checked
            have resultEq : prepared = result := by
              simpa [prepare, core, dispatch] using execution
            subst result
            have state := (prepareCore_success_iff input prepared).mp core
            have ready := (checkNativeDispatch_success_iff input prepared).mp dispatch
            exact ⟨state, ready, nativeDispatch_ready_implies_requiredJobs_applicable _ _ ready⟩
  · rintro ⟨state, ready, _⟩
    have core := (prepareCore_success_iff input result).mpr state
    have dispatch := (checkNativeDispatch_success_iff input result).mpr ready
    simp [prepare, core, dispatch]

/-- The acceptance direction is genuinely semantic, not a checker equation. -/
theorem prepare_sound (input : Input) (result : Prepared) (accepted : prepare input = .ok result) :
    Preparation input result := (prepare_success_iff input result).mp accepted

/-- Every supported semantic state transition is executable. -/
theorem prepare_complete (input : Input) (result : Prepared) (meaning : Preparation input result) :
    prepare input = .ok result := (prepare_success_iff input result).mpr meaning


/-- The exact preparation evaluation retained by a lower certificate has the
independent semantic preparation meaning. -/
theorem preparedCertificate_meaning (certificate : PreparedCertificate input) :
    Preparation input certificate.plan :=
  (prepare_success_iff input certificate.plan).mp certificate.prepared

end Zcash.Validation.Offline


namespace Zcash.Validation.Offline
open Zcash.Primitives.Offline


attribute [local simp] bind pure Except.bind Except.pure Except.mapError

theorem receiptsCover_nil_jobs_iff (input : Input) (before after : Summary) (receipts : List Receipt) :
    ReceiptsCover input before [] receipts after ↔ receipts = [] ∧ after = before := by
  constructor
  · intro meaning
    cases meaning
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .nil _

/-- Exact success iff the independent complete job/result trace, including
missing, duplicate, reordered, foreign-parent and partial-coverage rejection. -/
theorem verifyReceipts_success_iff (input : Input) (before : Summary) (jobs : List Job)
    (receipts : List Receipt) (after : Summary) :
    verifyReceipts input before jobs receipts = .ok after ↔ ReceiptsCover input before jobs receipts after := by
  induction jobs generalizing before receipts after with
  | nil =>
      cases receipts <;> simp [verifyReceipts, receiptsCover_nil_jobs_iff, eq_comm]
  | cons job jobs ih =>
      cases receipts with
      | nil =>
          constructor
          · intro impossible
            cases impossible
          · intro impossible
            cases impossible
      | cons receipt receipts =>
          constructor
          · intro execution
            by_cases valid : ReceiptFor (primitiveContext input) job receipt
            · simp [verifyReceipts, valid] at execution
              exact .cons valid ((ih _ _ _).mp execution)
            · by_cases mismatch : ConsensusCommitmentMismatch (primitiveContext input) job receipt <;>
                simp [verifyReceipts, valid, mismatch] at execution
          · intro meaning
            cases meaning with
            | cons valid later => simp [verifyReceipts, valid, (ih _ _ _).mpr later]


/-- Full acceptance is exactly its independently stated semantic meaning; the
certificate already contains the pre-dispatch applicability facts, so receipt
processing cannot be the first header/work validation point. -/
theorem finalize_success_iff (input : Input) (cached : PreparedCertificate input) (receipts : List Receipt)
    (accepted : Accepted) :
    finalize input cached receipts = .ok accepted ↔ Acceptance input receipts accepted := by
  constructor
  · intro execution
    cases verified : verifyReceipts input emptySummary (requiredJobs input) receipts with
    | error error => simp [finalize, verified] at execution
    | ok summary =>
        by_cases ready : SummaryReady input summary
        · by_cases sigops : summary.sigops ≤ 20000
          · simp [finalize, verified, ready, sigops] at execution
            subst accepted
            exact ⟨preparedCertificate_meaning cached, (verifyReceipts_success_iff _ _ _ _ _).mp verified, ready, sigops⟩
          · simp [finalize, verified, ready, sigops] at execution
        · simp [finalize, verified, ready] at execution
  · rintro ⟨prepared, coverage, ready, sigops⟩
    have cachedExecution := prepare_complete input cached.plan (preparedCertificate_meaning cached)
    have acceptedExecution := prepare_complete input accepted.prepared prepared
    have plans : cached.plan = accepted.prepared := by
      simpa using cachedExecution.symm.trans acceptedExecution
    have hv := (verifyReceipts_success_iff _ _ _ _ _).mpr coverage
    have eta : Accepted.mk cached.plan accepted.summary = accepted := by rw [plans]
    simpa only [finalize, hv, bind, Except.bind, pure, Except.pure,
      ready, sigops, not_true_eq_false, ite_false]
      using congrArg Except.ok eta

/-- Successful preparation establishes applicability for every exact required
native job before the worker emits that job to its provider. -/
theorem prepare_success_requiredJobs_applicable (input : Input) (prepared : Prepared)
    (success : prepare input = .ok prepared) :
    RequiredJobsApplicable input prepared :=
  ((prepare_success_iff input prepared).mp success).2.2

/-- Exact coverage gives a bound receipt for every required material operation. -/
theorem receiptsCover_contains {input : Input} {before after : Summary} {jobs : List Job}
    {receipts : List Receipt} (coverage : ReceiptsCover input before jobs receipts after) :
    ∀ job ∈ jobs, ∃ receipt ∈ receipts, receipt.job = job := by
  induction coverage with
  | nil => simp
  | cons valid later ih =>
      intro query member
      rcases List.mem_cons.mp member with same | member
      · subst query
        exact ⟨_, List.mem_cons_self, valid.1⟩
      · rcases ih query member with ⟨receipt, present, identity⟩
        exact ⟨receipt, List.mem_cons_of_mem _ present, identity⟩

/-- Exact coverage consumes one receipt for each independently required operation. -/
theorem receiptsCover_length {input : Input} {before after : Summary} {jobs : List Job}
    {receipts : List Receipt} (coverage : ReceiptsCover input before jobs receipts after) :
    jobs.length = receipts.length := by
  induction coverage with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

/-- Omitting a required request or result cannot be hidden by completing the remaining work. -/
theorem finalize_rejects_omitted_job (input : Input) (cached : PreparedCertificate input)
    (receipts : List Receipt) (job : Job)
    (required : job ∈ requiredJobs input)
    (omitted : ∀ receipt ∈ receipts, receipt.job ≠ job) (accepted : Accepted) :
    finalize input cached receipts ≠ .ok accepted := by
  intro success
  have coverage := ((finalize_success_iff input cached receipts accepted).mp success).2.1
  rcases receiptsCover_contains coverage job required with ⟨receipt, present, identity⟩
  exact omitted receipt present identity

/-- A short result vector is not a partial success. -/
theorem finalize_rejects_incomplete_work (input : Input) (cached : PreparedCertificate input)
    (receipts : List Receipt)
    (missing : receipts.length ≠ (requiredJobs input).length) (accepted : Accepted) :
    finalize input cached receipts ≠ .ok accepted := by
  intro success
  have coverage := ((finalize_success_iff input cached receipts accepted).mp success).2.1
  exact missing (receiptsCover_length coverage).symm

/-- Crypto/state-commitment meaning is conditional only on the actual granular
provider and its original-input-bound receipts, never a global axiom or a
whole-block foreign validity result. -/
theorem finalize_foreign_sound (input : Input) (cached : PreparedCertificate input) (receipts : List Receipt)
    (accepted : Accepted) (provider : Job → Option PrimitiveOutput)
    (meaning : Input → Job → PrimitiveOutput → Prop)
    (origin : ReceiptsFrom provider receipts) (foreign : ForeignContracts input provider meaning)
    (success : finalize input cached receipts = .ok accepted) :
    AllPrimitiveMeaning input receipts meaning := by
  have acceptedMeaning := (finalize_success_iff input cached receipts accepted).mp success
  intro job required
  rcases receiptsCover_contains acceptedMeaning.2.1 job required with ⟨receipt, present, identity⟩
  refine ⟨receipt, present, identity, ?_⟩
  apply foreign job receipt.output
  simpa only [identity] using origin receipt present

/-- The composite kernel's header rules connect to the independent header
model under precisely the two byte-bound hash/Equihash provider obligations. -/
theorem acceptance_header_meaning (input : Input) (receipts : List Receipt) (accepted : Accepted)
    (context : Zcash.Header.Offline.HeaderContext) (provider : Zcash.Header.Offline.HeaderPrimitiveProvider)
    (valid : Acceptance input receipts accepted)
    (supplied : headerContext input accepted.prepared = some context)
    (hash : provider.hashLE (Zcash.Header.Offline.serializedHeader input.header) = input.blockId.toNat)
    (equihash : provider.equihash200_9 (Zcash.Header.Offline.equihashInput input.header)
      input.header.nonce input.header.solution = true) :
    Zcash.Header.Offline.HeaderMeaning provider input.header context := by
  rcases valid.1 with ⟨_, dispatch, _⟩
  rcases dispatch with ⟨headerWork, _⟩
  rcases headerWork with ⟨header, _, pow⟩
  unfold HeaderRules at header
  rw [supplied] at header
  rcases header with ⟨shape, _, parents, target, time, difficulty, subsidy⟩
  have primitives : Zcash.Header.Offline.PrimitiveAccepted provider input.header := by
    unfold Zcash.Header.Offline.PrimitiveAccepted
    refine ⟨equihash, provider.hashInRange _, ?_⟩
    rw [hash]
    exact pow
  exact ⟨shape, parents, target, time, difficulty, primitives, subsidy⟩

end Zcash.Validation.Offline
