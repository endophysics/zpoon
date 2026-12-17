module
import all Zcash.Validation.Seeded.Spec

public import Lean.Elab.Tactic.Omega
public import Zcash.Validation.Seeded.Exec
public import Zcash.Chain.Seeded.Exec
public import Zcash.Pools.Transparent.Proofs

@[expose] public section

namespace Zcash.Validation.Seeded

open Zcash.Types Zcash.Pools.Transparent Zcash.Primitives.Transparent
open Zcash.Chain.Seeded
attribute [local simp] bind pure Functor.map Except.bind Except.map Except.pure

@[simp] private theorem kernelExcept_map_error {α β : Type} (f : α → β) (error : KernelError) :
    f <$> (Except.error error : Except KernelError α) = Except.error error := rfl

@[simp] private theorem kernelExcept_map_ok {α β : Type} (f : α → β) (value : α) :
    f <$> (Except.ok value : Except KernelError α) = Except.ok (f value) := rfl

@[simp] private theorem kernelExcept_bind_error {α β : Type} (error : KernelError)
    (next : α → Except KernelError β) :
    (Except.error error : Except KernelError α).bind next = Except.error error := rfl

@[simp] private theorem kernelExcept_bind_ok {α β : Type} (value : α)
    (next : α → Except KernelError β) :
    (Except.ok value : Except KernelError α).bind next = next value := rfl
private theorem treeMap_getElem?_insert_of_ne {α : Type} (map : Std.TreeMap Nat α)
    (insertKey key : Nat) (value : α) (different : insertKey ≠ key) :
    (map.insert insertKey value)[key]? = map[key]? := by
  rw [Std.TreeMap.getElem?_insert]
  exact if_neg fun compared => different (Nat.compare_eq_eq.mp compared)


/-- A decoded state-root result has exactly the protocol's 32-byte digest width. -/
theorem Hash32.ofWireBytes_some_length {bytes : ByteArray} {digest : Hash32}
    (decoded : Hash32.ofWireBytes bytes = some digest) : bytes.size = 32 := by
  by_cases length : bytes.size = 32
  · exact length
  · simp [Hash32.ofWireBytes, length] at decoded

/-- The state request has a non-overlapping reserved identifier and sentinel coordinates. -/
theorem rootJob_fixed_fields (binding : Binding) (changes : List Change) :
    (rootJob binding changes).id = 0 ∧ (rootJob binding changes).kind = 0 ∧
      (rootJob binding changes).txIndex = 0xffffffff ∧
        (rootJob binding changes).inputIndex = 0xffffffff := by
  simp [rootJob]

def coordinateWitnessOutput : Output :=
  { value := 0, script := ByteArray.empty }

/-- A two-input, two-transaction witness fixes the stable transaction/input request order. -/
theorem scriptCoordinates_two_transaction_witness :
    scriptCoordinates
      [{ txIndex := 7, previousOutputs := [coordinateWitnessOutput, coordinateWitnessOutput] },
       { txIndex := 11, previousOutputs := [coordinateWitnessOutput, coordinateWitnessOutput] }] =
      [(7, 0), (7, 1), (11, 0), (11, 1)] := by
  rfl

/-- The executable job builder realizes the independent coordinate-by-coordinate sequence relation. -/
theorem buildScriptJobs_ok_iff (binding : Binding) (nextId : Nat)
    (coordinates : List (UInt32 × Nat)) (jobs : List Job) :
    buildScriptJobs binding nextId coordinates = .ok jobs ↔
      ScriptJobSequence binding nextId coordinates jobs := by
  induction coordinates generalizing nextId jobs with
  | nil =>
      cases jobs <;> simp [buildScriptJobs, ScriptJobSequence]
  | cons coordinate remaining inductionHypothesis =>
      rcases coordinate with ⟨txIndex, inputIndex⟩
      cases jobs with
      | nil =>
          by_cases idInRange : nextId < scriptJobIdLimit
          · by_cases inputInRange : inputIndex < scriptJobIdLimit
            · cases later : buildScriptJobs binding (nextId + 1) remaining with
              | error error =>
                  simp [buildScriptJobs, ScriptJobSequence, idInRange, inputInRange, later]
              | ok laterJobs =>
                  simp [buildScriptJobs, ScriptJobSequence, idInRange, inputInRange, later]
            · simp [buildScriptJobs, ScriptJobSequence, idInRange, inputInRange]
          · simp [buildScriptJobs, ScriptJobSequence, idInRange]
      | cons job jobs =>
          by_cases idInRange : nextId < scriptJobIdLimit
          · by_cases inputInRange : inputIndex < scriptJobIdLimit
            · cases later : buildScriptJobs binding (nextId + 1) remaining with
              | error error =>
                  have noTail :
                      ¬ ScriptJobSequence binding (nextId + 1) remaining jobs := by
                    intro sequence
                    have tailResult :=
                      (inductionHypothesis (nextId + 1) jobs).mpr sequence
                    cases later.symm.trans tailResult
                  simp [buildScriptJobs, ScriptJobSequence, idInRange, inputInRange, later,
                    noTail]
              | ok laterJobs =>
                  have laterIff :
                      laterJobs = jobs ↔
                        ScriptJobSequence binding (nextId + 1) remaining jobs := by
                    constructor
                    · intro same
                      subst jobs
                      exact (inductionHypothesis (nextId + 1) laterJobs).mp later
                    · intro sequence
                      have laterResult :=
                        (inductionHypothesis (nextId + 1) jobs).mpr sequence
                      exact Except.ok.inj (later.symm.trans laterResult)
                  constructor
                  · intro built
                    have shape :
                        { binding := binding
                          id := UInt32.ofNat nextId
                          kind := 1
                          txIndex := txIndex
                          inputIndex := UInt32.ofNat inputIndex
                          input := ByteArray.empty } :: laterJobs = job :: jobs := by
                      simpa [buildScriptJobs, idInRange, inputInRange, later] using built
                    obtain ⟨headEq, tailEq⟩ := List.cons.inj shape
                    refine ⟨idInRange, inputInRange, headEq.symm, laterIff.mp tailEq⟩
                  · rintro ⟨_, _, headEq, sequence⟩
                    have tailEq : laterJobs = jobs := laterIff.mpr sequence
                    subst job
                    simp [buildScriptJobs, idInRange, inputInRange, later, tailEq]
            · simp [buildScriptJobs, ScriptJobSequence, idInRange, inputInRange]
          · simp [buildScriptJobs, ScriptJobSequence, idInRange]

/-- Canonical request construction is equivalent to the independent root-and-sequence coverage predicate. -/
theorem canonicalJobs_iff_planCoverage (binding : Binding) (changes : List Change)
    (contexts : List SpendContext) (jobs : List Job) :
    canonicalJobs binding changes contexts = .ok jobs ↔
      PlanCoverage binding changes contexts jobs := by
  constructor
  · intro canonical
    cases scriptsResult : canonicalScriptJobs binding contexts with
    | error error =>
        simp [canonicalJobs, scriptsResult] at canonical
    | ok scripts =>
        have jobsEq : rootJob binding changes :: scripts = jobs := by
          simpa [canonicalJobs, scriptsResult] using canonical
        subst jobs
        refine ⟨scripts, rfl, ?_⟩
        exact (buildScriptJobs_ok_iff binding 1 (scriptCoordinates contexts) scripts).mp
          (by simpa [canonicalScriptJobs] using scriptsResult)
  · rintro ⟨scripts, jobsEq, scriptSequence⟩
    have scriptsResult : canonicalScriptJobs binding contexts = .ok scripts := by
      simpa [canonicalScriptJobs] using
        (buildScriptJobs_ok_iff binding 1 (scriptCoordinates contexts) scripts).mpr scriptSequence
    simpa [canonicalJobs, scriptsResult, jobsEq]

private theorem planCoverage_iff_canonicalJobs (binding : Binding) (changes : List Change)
    (contexts : List SpendContext) (jobs : List Job) :
    PlanCoverage binding changes contexts jobs ↔
      canonicalJobs binding changes contexts = .ok jobs :=
  (canonicalJobs_iff_planCoverage binding changes contexts jobs).symm
private theorem uint32_ofNat_toNat (value : Nat) (bounded : value < scriptJobIdLimit) :
    (UInt32.ofNat value).toNat = value := by
  have widthBound : value < UInt32.size := by
    simpa [scriptJobIdLimit, UInt32.size] using bounded
  exact UInt32.toNat_ofNat_of_lt widthBound

private theorem scriptJobSequence_id_lower_bound (binding : Binding) :
    ∀ (nextId : Nat) (coordinates : List (UInt32 × Nat)) (jobs : List Job),
      ScriptJobSequence binding nextId coordinates jobs →
        ∀ job, job ∈ jobs → nextId ≤ job.id.toNat := by
  intro nextId coordinates
  induction coordinates generalizing nextId with
  | nil =>
      intro jobs sequence job member
      cases jobs <;> simp [ScriptJobSequence] at sequence member
  | cons coordinate remaining inductionHypothesis =>
      rcases coordinate with ⟨txIndex, inputIndex⟩
      intro jobs sequence candidate member
      cases jobs with
      | nil =>
          simp [ScriptJobSequence] at sequence
      | cons head tail =>
          rcases sequence with ⟨nextBound, _, headEq, tailSequence⟩
          simp only [List.mem_cons] at member
          rcases member with member | member
          · subst candidate
            subst head
            exact Nat.le_of_eq (uint32_ofNat_toNat nextId nextBound).symm
          · have lower := inductionHypothesis (nextId + 1) tail tailSequence candidate member
            omega

private theorem scriptJobSequence_jobIdsUnique (binding : Binding) :
    ∀ (nextId : Nat) (coordinates : List (UInt32 × Nat)) (jobs : List Job),
      ScriptJobSequence binding nextId coordinates jobs → JobIdsUnique jobs := by
  intro nextId coordinates
  induction coordinates generalizing nextId with
  | nil =>
      intro jobs sequence
      cases jobs <;> simp [ScriptJobSequence, JobIdsUnique] at sequence ⊢
  | cons coordinate remaining inductionHypothesis =>
      rcases coordinate with ⟨txIndex, inputIndex⟩
      intro jobs sequence
      cases jobs with
      | nil =>
          simp [ScriptJobSequence] at sequence
      | cons head tail =>
          rcases sequence with ⟨nextBound, _, headEq, tailSequence⟩
          subst head
          unfold JobIdsUnique
          simp only [List.map_cons, List.nodup_cons]
          constructor
          · intro member
            rcases List.mem_map.1 member with ⟨candidate, candidateMember, candidateId⟩
            have lower := scriptJobSequence_id_lower_bound binding (nextId + 1)
              remaining tail tailSequence candidate candidateMember
            have headId := uint32_ofNat_toNat nextId nextBound
            omega
          · exact inductionHypothesis (nextId + 1) tail tailSequence

/-- The map-based result checker is invoked only for plans whose canonical IDs are injective. -/
theorem planCoverage_jobIdsUnique (binding : Binding) (changes : List Change)
    (contexts : List SpendContext) (jobs : List Job) :
    PlanCoverage binding changes contexts jobs → JobIdsUnique jobs := by
  rintro ⟨scripts, jobsEq, scriptSequence⟩
  subst jobs
  unfold JobIdsUnique
  simp only [List.map_cons, List.nodup_cons]
  constructor
  · intro member
    rcases List.mem_map.1 member with ⟨candidate, candidateMember, candidateId⟩
    have lower := scriptJobSequence_id_lower_bound binding 1 (scriptCoordinates contexts)
      scripts scriptSequence candidate candidateMember
    simp [rootJob] at candidateId
    omega
  · exact scriptJobSequence_jobIdsUnique binding 1 (scriptCoordinates contexts) scripts scriptSequence

theorem preparedPlan_jobIdsUnique (input : PreparationInput) (plan : Plan) :
    SelectedPreparedPlan ExecutedPreparation input plan → JobIdsUnique plan.jobs := by
  rintro ⟨_, _, _, _, planPrepared⟩
  exact planCoverage_jobIdsUnique plan.binding plan.changes plan.contexts plan.jobs
    planPrepared.2.2.2.2.2.2
private theorem expectedJobIndex_lookup_required (jobs : List Job) :
    JobIdsUnique jobs → ∀ job, job ∈ jobs →
      (expectedJobIndex jobs)[job.id.toNat]? = some job := by
  induction jobs with
  | nil =>
      intro unique job member
      simp at member
  | cons head tail inductionHypothesis =>
      intro unique job member
      have parts : head.id.toNat ∉ tail.map (fun entry => entry.id.toNat) ∧
          JobIdsUnique tail := by
        simpa [JobIdsUnique] using unique
      simp only [List.mem_cons] at member
      rcases member with member | member
      · subst job
        simp [expectedJobIndex, Std.TreeMap.getElem?_insert]
      · have tailLookup := inductionHypothesis parts.2 job member
        have distinctIds : head.id.toNat ≠ job.id.toNat := by
          intro same
          apply parts.1
          exact List.mem_map.mpr ⟨job, member, same.symm⟩
        calc
          (expectedJobIndex (head :: tail))[job.id.toNat]? =
              (expectedJobIndex tail)[job.id.toNat]? := by
                change
                  ((expectedJobIndex tail).insert head.id.toNat head)[job.id.toNat]? =
                    (expectedJobIndex tail)[job.id.toNat]?
                exact treeMap_getElem?_insert_of_ne (expectedJobIndex tail)
                  head.id.toNat job.id.toNat head distinctIds
          _ = some job := tailLookup

private theorem expectedJobIndex_lookup_member (jobs : List Job) :
    JobIdsUnique jobs → ∀ id job,
      (expectedJobIndex jobs)[id]? = some job → job ∈ jobs ∧ job.id.toNat = id := by
  induction jobs with
  | nil =>
      intro unique id job lookup
      simp [expectedJobIndex] at lookup
  | cons head tail inductionHypothesis =>
      intro unique id job lookup
      have parts : head.id.toNat ∉ tail.map (fun entry => entry.id.toNat) ∧
          JobIdsUnique tail := by
        simpa [JobIdsUnique] using unique
      by_cases sameId : head.id.toNat = id
      · have headLookup : (expectedJobIndex (head :: tail))[id]? = some head := by
          simp [expectedJobIndex, Std.TreeMap.getElem?_insert, sameId]
        have sameJob : job = head := by
          exact Option.some.inj (lookup.symm.trans headLookup)
        subst job
        exact ⟨by simp, sameId⟩
      · have tailLookup : (expectedJobIndex tail)[id]? = some job := by
          change
            ((expectedJobIndex tail).insert head.id.toNat head)[id]? = some job at lookup
          rw [treeMap_getElem?_insert_of_ne (expectedJobIndex tail)
            head.id.toNat id head sameId] at lookup
          exact lookup
        obtain ⟨member, idEq⟩ := inductionHypothesis parts.2 id job tailLookup
        exact ⟨by simp [member], idEq⟩



private theorem canonicalPlan_ok_iff (input : PreparationInput) (prepared : StatePrepared) (plan : Plan) :
    canonicalPlan input prepared = .ok plan ↔ PlanFromPrepared input prepared plan := by
  cases plan with
  | mk binding height fees subsidy changes contexts jobs =>
      cases jobsResult : canonicalJobs (bindingOf input) prepared.changes prepared.contexts with
      | error error =>
          constructor
          · intro accepted
            have impossible : False := by
              simpa [canonicalPlan, jobsResult] using accepted
            exact False.elim impossible
          · rintro ⟨bindingEq, _, _, _, changesEq, contextsEq, coverage⟩
            change binding = bindingOf input at bindingEq
            change changes = prepared.changes at changesEq
            change contexts = prepared.contexts at contextsEq
            change PlanCoverage binding changes contexts jobs at coverage
            subst binding
            subst changes
            subst contexts
            have actualResult :
                canonicalJobs (bindingOf input) prepared.changes prepared.contexts = .ok jobs :=
              (canonicalJobs_iff_planCoverage (bindingOf input) prepared.changes prepared.contexts jobs).mpr
                coverage
            cases jobsResult.symm.trans actualResult
      | ok generatedJobs =>
          constructor
          · intro accepted
            have planEq :
                ({ binding := bindingOf input
                   height := prepared.height
                   fees := prepared.fees
                   subsidy := prepared.subsidy
                   changes := prepared.changes
                   contexts := prepared.contexts
                   jobs := generatedJobs } : Plan) =
                  ({ binding := binding
                     height := height
                     fees := fees
                     subsidy := subsidy
                     changes := changes
                     contexts := contexts
                     jobs := jobs } : Plan) := by
              simpa [canonicalPlan, jobsResult] using accepted
            injection planEq with bindingEq heightEq feesEq subsidyEq changesEq contextsEq jobsEq
            subst binding
            subst height
            subst fees
            subst subsidy
            subst changes
            subst contexts
            subst jobs
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
            exact (canonicalJobs_iff_planCoverage (bindingOf input) prepared.changes prepared.contexts
              generatedJobs).mp jobsResult
          · rintro ⟨bindingEq, heightEq, feesEq, subsidyEq, changesEq, contextsEq, coverage⟩
            change binding = bindingOf input at bindingEq
            change height = prepared.height at heightEq
            change fees = prepared.fees at feesEq
            change subsidy = prepared.subsidy at subsidyEq
            change changes = prepared.changes at changesEq
            change contexts = prepared.contexts at contextsEq
            change PlanCoverage binding changes contexts jobs at coverage
            subst binding
            subst height
            subst fees
            subst subsidy
            subst changes
            subst contexts
            have canonicalResult :
                canonicalJobs (bindingOf input) prepared.changes prepared.contexts = .ok jobs :=
              (canonicalJobs_iff_planCoverage (bindingOf input) prepared.changes prepared.contexts jobs).mpr
                coverage
            have generatedEq : generatedJobs = jobs :=
              Except.ok.inj (jobsResult.symm.trans canonicalResult)
            subst generatedJobs
            simp [canonicalPlan, jobsResult]

/-- `prepare` accepts exactly a package-selected, state-prepared parent-bound
canonical plan. -/
theorem prepare_ok_iff (input : PreparationInput) (plan : Plan) :
    prepare input = .ok plan ↔ SelectedPreparedPlan ExecutedPreparation input plan := by
  cases selected : Zcash.Upgrades.Seeded.selectMaturityPolicy input.package with
  | none =>
      simp [prepare, prepareWith, selectedMaturityPolicy, selected,
        SelectedPreparedPlan, SeededMaturitySelected]
  | some policy =>
      cases preparedResult : prepareState policy input with
      | error error =>
          simp [prepare, prepareWith, selectedMaturityPolicy, selected,
            SelectedPreparedPlan, SeededMaturitySelected, PreparedPlan,
            ExecutedPreparation, preparedResult]
      | ok prepared =>
          simpa [prepare, prepareWith, selectedMaturityPolicy, selected,
            SelectedPreparedPlan, SeededMaturitySelected, PreparedPlan,
            ExecutedPreparation, preparedResult] using
            canonicalPlan_ok_iff input prepared plan

private theorem scanOne_counts_of_member (jobs : List Job) (result : PrimitiveResult)
    (state : ResultScan) (unique : JobIdsUnique jobs) (member : result.job ∈ jobs) :
    (scanOne (expectedJobIndex jobs) result state).counts =
      state.counts.insert result.job.id.toNat
        (countAt state.counts result.job.id.toNat + 1) := by
  have lookup := expectedJobIndex_lookup_required jobs unique result.job member
  letI : Decidable (PrimitiveOutputAccepted result) := by
    unfold PrimitiveOutputAccepted
    split <;> infer_instance
  by_cases accepted : PrimitiveOutputAccepted result <;>
    simp [scanOne, lookup, accepted]

private theorem scanOne_counts_of_not_member (jobs : List Job) (result : PrimitiveResult)
    (state : ResultScan) (unique : JobIdsUnique jobs) (member : result.job ∉ jobs) :
    (scanOne (expectedJobIndex jobs) result state).counts = state.counts := by
  cases lookup : (expectedJobIndex jobs)[result.job.id.toNat]? with
  | none =>
      simp [scanOne, lookup]
  | some expected =>
      have different : result.job ≠ expected := by
        intro same
        subst expected
        exact member (expectedJobIndex_lookup_member jobs unique _ _ lookup).1
      simp [scanOne, lookup, different]

private theorem scanOne_count_at (jobs : List Job) (unique : JobIdsUnique jobs)
    (job : Job) (required : job ∈ jobs) (result : PrimitiveResult) (state : ResultScan) :
    countAt (scanOne (expectedJobIndex jobs) result state).counts job.id.toNat =
      countAt state.counts job.id.toNat + (if result.job = job then 1 else 0) := by
  by_cases resultMember : result.job ∈ jobs
  · rw [scanOne_counts_of_member jobs result state unique resultMember]
    by_cases sameJob : result.job = job
    · have sameId : result.job.id.toNat = job.id.toNat :=
        congrArg (fun candidate : Job => candidate.id.toNat) sameJob
      simp [countAt, Std.TreeMap.getElem?_insert, sameId, sameJob]
    · have distinctId : result.job.id.toNat ≠ job.id.toNat := by
        intro sameId
        have resultLookup :=
          expectedJobIndex_lookup_required jobs unique result.job resultMember
        have jobLookup :=
          expectedJobIndex_lookup_required jobs unique job required
        have jobLookupAtResult :
            (expectedJobIndex jobs)[result.job.id.toNat]? = some job := by
          simpa [sameId] using jobLookup
        have sameResult : result.job = job :=
          Option.some.inj (resultLookup.symm.trans jobLookupAtResult)
        exact sameJob sameResult
      simp only [if_neg sameJob]
      change
        countAt
            (state.counts.insert result.job.id.toNat
              (countAt state.counts result.job.id.toNat + 1))
            job.id.toNat =
          countAt state.counts job.id.toNat + 0
      simp only [Nat.add_zero]
      change
        (match
            (state.counts.insert result.job.id.toNat
              (countAt state.counts result.job.id.toNat + 1))[job.id.toNat]? with
          | none => 0
          | some count => count) =
          (match state.counts[job.id.toNat]? with
          | none => 0
          | some count => count)
      rw [treeMap_getElem?_insert_of_ne state.counts result.job.id.toNat job.id.toNat
        (countAt state.counts result.job.id.toNat + 1) distinctId]
  · rw [scanOne_counts_of_not_member jobs result state unique resultMember]
    have sameJob : result.job ≠ job := by
      intro same
      apply resultMember
      simpa [same] using required
    simp [sameJob]

/-- For a canonical ID index, every indexed counter is the full logical
multiplicity of that request in the complete result list. -/
theorem scanResults_count_at (jobs : List Job) (unique : JobIdsUnique jobs)
    (job : Job) (required : job ∈ jobs) :
    ∀ (results : List PrimitiveResult) (state : ResultScan),
      countAt (scanResults (expectedJobIndex jobs) results state).counts job.id.toNat =
        countAt state.counts job.id.toNat + matchingCount job results := by
  intro results
  induction results with
  | nil =>
      intro state
      simp [scanResults, matchingCount]
  | cons result remaining inductionHypothesis =>
      intro state
      calc
        countAt
            (scanResults (expectedJobIndex jobs) (result :: remaining) state).counts
              job.id.toNat =
            countAt
              (scanResults (expectedJobIndex jobs) remaining
                (scanOne (expectedJobIndex jobs) result state)).counts
                job.id.toNat := rfl
        _ =
            countAt (scanOne (expectedJobIndex jobs) result state).counts job.id.toNat +
              matchingCount job remaining :=
          inductionHypothesis (scanOne (expectedJobIndex jobs) result state)
        _ =
            (countAt state.counts job.id.toNat +
              (if result.job = job then 1 else 0)) +
                matchingCount job remaining := by
          rw [scanOne_count_at jobs unique job required result state]
        _ = countAt state.counts job.id.toNat +
              matchingCount job (result :: remaining) := by
          simp [matchingCount, Nat.add_assoc]

private theorem scanOne_unexpected_iff (jobs : List Job) (unique : JobIdsUnique jobs)
    (result : PrimitiveResult) (state : ResultScan) :
    (scanOne (expectedJobIndex jobs) result state).unexpected = true ↔
      state.unexpected = true ∨ result.job ∉ jobs := by
  by_cases member : result.job ∈ jobs
  · have lookup := expectedJobIndex_lookup_required jobs unique result.job member
    letI : Decidable (PrimitiveOutputAccepted result) := by
      unfold PrimitiveOutputAccepted
      split <;> infer_instance
    by_cases accepted : PrimitiveOutputAccepted result <;>
      simp [scanOne, lookup, member, accepted]
  · cases lookup : (expectedJobIndex jobs)[result.job.id.toNat]? with
    | none =>
        simp [scanOne, lookup, member]
    | some expected =>
        have different : result.job ≠ expected := by
          intro same
          subst expected
          exact member (expectedJobIndex_lookup_member jobs unique _ _ lookup).1
        simp [scanOne, lookup, different, member]

/-- The unexpected flag is set exactly by a foreign or substituted request. -/
theorem scanResults_unexpected_iff (jobs : List Job) (unique : JobIdsUnique jobs) :
    ∀ (results : List PrimitiveResult) (state : ResultScan),
      (scanResults (expectedJobIndex jobs) results state).unexpected = true ↔
        state.unexpected = true ∨
          ∃ result, result ∈ results ∧ result.job ∉ jobs := by
  intro results
  induction results with
  | nil =>
      intro state
      simp [scanResults]
  | cons result remaining inductionHypothesis =>
      intro state
      change
        (scanResults (expectedJobIndex jobs) remaining
          (scanOne (expectedJobIndex jobs) result state)).unexpected = true ↔
          state.unexpected = true ∨
            ∃ candidate, candidate ∈ result :: remaining ∧ candidate.job ∉ jobs
      rw [inductionHypothesis]
      constructor
      · intro flagged
        rcases flagged with flagged | ⟨candidate, member, foreign⟩
        · rcases (scanOne_unexpected_iff jobs unique result state).mp flagged with
            initial | foreign
          · exact Or.inl initial
          · exact Or.inr ⟨result, by simp, foreign⟩
        · exact Or.inr ⟨candidate, by simp [member], foreign⟩
      · intro flagged
        rcases flagged with initial | ⟨candidate, member, foreign⟩
        · exact Or.inl ((scanOne_unexpected_iff jobs unique result state).mpr (Or.inl initial))
        · simp only [List.mem_cons] at member
          rcases member with member | member
          · subst candidate
            exact Or.inl
              ((scanOne_unexpected_iff jobs unique result state).mpr (Or.inr foreign))
          · exact Or.inr ⟨candidate, member, foreign⟩

private theorem scanOne_primitiveFailed_iff (jobs : List Job) (unique : JobIdsUnique jobs)
    (result : PrimitiveResult) (state : ResultScan) :
    (scanOne (expectedJobIndex jobs) result state).primitiveFailed = true ↔
      state.primitiveFailed = true ∨
        (result.job ∈ jobs ∧ ¬ PrimitiveOutputAccepted result) := by
  letI : Decidable (PrimitiveOutputAccepted result) := by
    unfold PrimitiveOutputAccepted
    split <;> infer_instance
  by_cases member : result.job ∈ jobs
  · have lookup := expectedJobIndex_lookup_required jobs unique result.job member
    by_cases accepted : PrimitiveOutputAccepted result
    · simp [scanOne, lookup, member, accepted]
    · simp [scanOne, lookup, member, accepted]
  · cases lookup : (expectedJobIndex jobs)[result.job.id.toNat]? with
    | none =>
        simp [scanOne, lookup, member]
    | some expected =>
        have different : result.job ≠ expected := by
          intro same
          subst expected
          exact member (expectedJobIndex_lookup_member jobs unique _ _ lookup).1
        simp [scanOne, lookup, different, member]

/-- The primitive flag records precisely an invalid output for an actual
required request; invalid bytes attached to a foreign request are unexpected. -/
theorem scanResults_primitiveFailed_iff (jobs : List Job) (unique : JobIdsUnique jobs) :
    ∀ (results : List PrimitiveResult) (state : ResultScan),
      (scanResults (expectedJobIndex jobs) results state).primitiveFailed = true ↔
        state.primitiveFailed = true ∨
          ∃ result, result ∈ results ∧
            result.job ∈ jobs ∧ ¬ PrimitiveOutputAccepted result := by
  intro results
  induction results with
  | nil =>
      intro state
      simp [scanResults]
  | cons result remaining inductionHypothesis =>
      intro state
      change
        (scanResults (expectedJobIndex jobs) remaining
          (scanOne (expectedJobIndex jobs) result state)).primitiveFailed = true ↔
          state.primitiveFailed = true ∨
            ∃ candidate, candidate ∈ result :: remaining ∧
              candidate.job ∈ jobs ∧ ¬ PrimitiveOutputAccepted candidate
      rw [inductionHypothesis]
      constructor
      · intro flagged
        rcases flagged with flagged | ⟨candidate, member, required, rejected⟩
        · rcases (scanOne_primitiveFailed_iff jobs unique result state).mp flagged with
            initial | ⟨required, rejected⟩
          · exact Or.inl initial
          · exact Or.inr ⟨result, by simp, required, rejected⟩
        · exact Or.inr ⟨candidate, by simp [member], required, rejected⟩
      · intro flagged
        rcases flagged with initial | ⟨candidate, member, required, rejected⟩
        · exact Or.inl
            ((scanOne_primitiveFailed_iff jobs unique result state).mpr (Or.inl initial))
        · simp only [List.mem_cons] at member
          rcases member with member | member
          · subst candidate
            exact Or.inl
              ((scanOne_primitiveFailed_iff jobs unique result state).mpr
                (Or.inr ⟨required, rejected⟩))
          · exact Or.inr ⟨candidate, member, required, rejected⟩
private theorem scanOne_root_none_of_not_root (jobs : List Job) (unique : JobIdsUnique jobs)
    (root : Job) (rootRequired : root ∈ jobs) (rootZero : root.id.toNat = 0)
    (result : PrimitiveResult) (state : ResultScan) (stateEmpty : state.rootResult = none)
    (notRoot : result.job ≠ root) :
    (scanOne (expectedJobIndex jobs) result state).rootResult = none := by
  letI : Decidable (PrimitiveOutputAccepted result) := by
    unfold PrimitiveOutputAccepted
    split <;> infer_instance
  cases lookup : (expectedJobIndex jobs)[result.job.id.toNat]? with
  | none =>
      by_cases accepted : PrimitiveOutputAccepted result <;>
        simp [scanOne, lookup, stateEmpty, accepted]
  | some expected =>
      by_cases matching : result.job = expected
      · have notZero : result.job.id.toNat ≠ 0 := by
          intro zero
          have rootLookup :=
            expectedJobIndex_lookup_required jobs unique root rootRequired
          have rootLookupAtResult :
              (expectedJobIndex jobs)[result.job.id.toNat]? = some root := by
            simpa [zero, rootZero] using rootLookup
          have expectedIsRoot : expected = root :=
            Option.some.inj (lookup.symm.trans rootLookupAtResult)
          exact notRoot (matching.trans expectedIsRoot)
        have expectedLookup :
            (expectedJobIndex jobs)[expected.id.toNat]? = some expected := by
          simpa [matching] using lookup
        have expectedNotZero : expected.id.toNat ≠ 0 := by
          simpa [matching] using notZero
        by_cases accepted : PrimitiveOutputAccepted result <;>
          simp [scanOne, expectedLookup, matching, expectedNotZero, stateEmpty, accepted]
      · simp [scanOne, lookup, matching, stateEmpty]

private theorem scanOne_root_preserves_of_not_root (jobs : List Job)
    (unique : JobIdsUnique jobs) (root : Job) (rootRequired : root ∈ jobs)
    (rootZero : root.id.toNat = 0) (result : PrimitiveResult) (state : ResultScan)
    (cached : PrimitiveResult) (stateCached : state.rootResult = some cached)
    (notRoot : result.job ≠ root) :
    (scanOne (expectedJobIndex jobs) result state).rootResult = some cached := by
  letI : Decidable (PrimitiveOutputAccepted result) := by
    unfold PrimitiveOutputAccepted
    split <;> infer_instance
  cases lookup : (expectedJobIndex jobs)[result.job.id.toNat]? with
  | none =>
      by_cases accepted : PrimitiveOutputAccepted result <;>
        simp [scanOne, lookup, stateCached, accepted]
  | some expected =>
      by_cases matching : result.job = expected
      · have notZero : result.job.id.toNat ≠ 0 := by
          intro zero
          have rootLookup :=
            expectedJobIndex_lookup_required jobs unique root rootRequired
          have rootLookupAtResult :
              (expectedJobIndex jobs)[result.job.id.toNat]? = some root := by
            simpa [zero, rootZero] using rootLookup
          have expectedIsRoot : expected = root :=
            Option.some.inj (lookup.symm.trans rootLookupAtResult)
          exact notRoot (matching.trans expectedIsRoot)
        have expectedLookup :
            (expectedJobIndex jobs)[expected.id.toNat]? = some expected := by
          simpa [matching] using lookup
        have expectedNotZero : expected.id.toNat ≠ 0 := by
          simpa [matching] using notZero
        by_cases accepted : PrimitiveOutputAccepted result <;>
          simp [scanOne, expectedLookup, matching, expectedNotZero, stateCached, accepted]
      · simp [scanOne, lookup, matching, stateCached]

private theorem scanOne_root_of_root (jobs : List Job) (unique : JobIdsUnique jobs)
    (root : Job) (rootRequired : root ∈ jobs) (rootZero : root.id.toNat = 0)
    (result : PrimitiveResult) (state : ResultScan) (isRoot : result.job = root) :
    (scanOne (expectedJobIndex jobs) result state).rootResult = some result := by
  have rootLookup :=
    expectedJobIndex_lookup_required jobs unique root rootRequired
  have lookup :
      (expectedJobIndex jobs)[result.job.id.toNat]? = some root := by
    simpa [isRoot] using rootLookup
  letI : Decidable (PrimitiveOutputAccepted result) := by
    unfold PrimitiveOutputAccepted
    split <;> infer_instance
  have rootLookupZero : (expectedJobIndex jobs)[0]? = some root := by
    simpa [rootZero] using rootLookup
  by_cases accepted : PrimitiveOutputAccepted result <;>
    simp [scanOne, rootLookupZero, isRoot, rootZero, accepted]

private theorem scanResults_preserves_cached_without_root (jobs : List Job)
    (unique : JobIdsUnique jobs) (root : Job) (rootRequired : root ∈ jobs)
    (rootZero : root.id.toNat = 0) :
    ∀ (results : List PrimitiveResult) (state : ResultScan) (cached : PrimitiveResult),
      state.rootResult = some cached →
        matchingCount root results = 0 →
          (scanResults (expectedJobIndex jobs) results state).rootResult = some cached := by
  intro results
  induction results with
  | nil =>
      intro state cached stateCached _
      simpa [scanResults] using stateCached
  | cons result remaining inductionHypothesis =>
      intro state cached stateCached counted
      by_cases isRoot : result.job = root
      · have impossible : False := by
          have : 1 + matchingCount root remaining = 0 := by
            simpa [matchingCount, isRoot] using counted
          omega
        exact False.elim impossible
      · have tailCount : matchingCount root remaining = 0 := by
          simpa [matchingCount, isRoot] using counted
        change
          (scanResults (expectedJobIndex jobs) remaining
            (scanOne (expectedJobIndex jobs) result state)).rootResult = some cached
        exact inductionHypothesis (scanOne (expectedJobIndex jobs) result state) cached
          (scanOne_root_preserves_of_not_root jobs unique root rootRequired rootZero
            result state cached stateCached isRoot)
          tailCount

/-- Under the successful coverage count of one, the last-id-zero cache is the
one actual matching root record; duplicates cannot affect the selected digest. -/
theorem scanResults_cached_unique_root (jobs : List Job) (unique : JobIdsUnique jobs)
    (root : Job) (rootRequired : root ∈ jobs) (rootZero : root.id.toNat = 0) :
    ∀ (results : List PrimitiveResult) (state : ResultScan),
      state.rootResult = none →
        matchingCount root results = 1 →
          ∃ cached,
            (scanResults (expectedJobIndex jobs) results state).rootResult = some cached ∧
              cached ∈ results ∧ cached.job = root := by
  intro results
  induction results with
  | nil =>
      intro state _ counted
      simp [matchingCount] at counted
  | cons result remaining inductionHypothesis =>
      intro state stateEmpty counted
      by_cases isRoot : result.job = root
      · have countEq : 1 + matchingCount root remaining = 1 := by
          simpa [matchingCount, isRoot] using counted
        have tailCount : matchingCount root remaining = 0 := by
          omega
        refine ⟨result, ?_, by simp, isRoot⟩
        change
          (scanResults (expectedJobIndex jobs) remaining
            (scanOne (expectedJobIndex jobs) result state)).rootResult = some result
        exact scanResults_preserves_cached_without_root jobs unique root rootRequired rootZero
          remaining (scanOne (expectedJobIndex jobs) result state) result
          (scanOne_root_of_root jobs unique root rootRequired rootZero result state isRoot)
          tailCount
      · have tailCount : matchingCount root remaining = 1 := by
          simpa [matchingCount, isRoot] using counted
        have nextEmpty :
            (scanOne (expectedJobIndex jobs) result state).rootResult = none :=
          scanOne_root_none_of_not_root jobs unique root rootRequired rootZero result state
            stateEmpty isRoot
        obtain ⟨cached, cachedResult, cachedMember, cachedRoot⟩ :=
          inductionHypothesis (scanOne (expectedJobIndex jobs) result state) nextEmpty tailCount
        exact ⟨cached, cachedResult, by simp [cachedMember], cachedRoot⟩

private theorem matchingCount_one_has_result (job : Job) (results : List PrimitiveResult) :
    matchingCount job results = 1 →
      ∃ result, result ∈ results ∧ result.job = job := by
  induction results with
  | nil =>
      simp [matchingCount]
  | cons result remaining inductionHypothesis =>
      intro counted
      by_cases matching : result.job = job
      · exact ⟨result, by simp, matching⟩
      · have remainingCount : matchingCount job remaining = 1 := by
          simpa [matchingCount, matching] using counted
        obtain ⟨later, laterMember, laterJob⟩ :=
          inductionHypothesis remainingCount
        exact ⟨later, by simp [laterMember], laterJob⟩

private theorem matchingCount_zero_excludes_result (job : Job) :
    ∀ (results : List PrimitiveResult),
      matchingCount job results = 0 →
        ∀ result, result ∈ results → result.job = job → False := by
  intro results
  induction results with
  | nil =>
      intro _ result member _
      simp at member
  | cons head tail inductionHypothesis =>
      intro counted result member resultJob
      by_cases headJob : head.job = job
      · have impossible : False := by
          have : 1 + matchingCount job tail = 0 := by
            simpa [matchingCount, headJob] using counted
          omega
        exact False.elim impossible
      · have tailZero : matchingCount job tail = 0 := by
          simpa [matchingCount, headJob] using counted
        simp only [List.mem_cons] at member
        rcases member with member | member
        · subst result
          exact headJob resultJob
        · exact inductionHypothesis tailZero result member resultJob

private theorem matchingCount_one_unique (job : Job) :
    ∀ (results : List PrimitiveResult) (counted : matchingCount job results = 1)
      (left right : PrimitiveResult),
      left ∈ results → left.job = job → right ∈ results → right.job = job → left = right := by
  intro results
  induction results with
  | nil =>
      intro _ left right leftMember _ _ _
      simp at leftMember
  | cons head tail inductionHypothesis =>
      intro counted left right leftMember leftJob rightMember rightJob
      by_cases headJob : head.job = job
      · have countEq : 1 + matchingCount job tail = 1 := by
          simpa [matchingCount, headJob] using counted
        have tailZero : matchingCount job tail = 0 := by
          omega
        have leftHead : left = head := by
          simp only [List.mem_cons] at leftMember
          rcases leftMember with leftMember | leftMember
          · exact leftMember
          · exact False.elim
              (matchingCount_zero_excludes_result job tail tailZero left leftMember leftJob)
        have rightHead : right = head := by
          simp only [List.mem_cons] at rightMember
          rcases rightMember with rightMember | rightMember
          · exact rightMember
          · exact False.elim
              (matchingCount_zero_excludes_result job tail tailZero right rightMember rightJob)
        exact leftHead.trans rightHead.symm
      · have tailOne : matchingCount job tail = 1 := by
          simpa [matchingCount, headJob] using counted
        have leftTail : left ∈ tail := by
          simp only [List.mem_cons] at leftMember
          rcases leftMember with leftMember | leftMember
          · subst left
            exact False.elim (headJob leftJob)
          · exact leftMember
        have rightTail : right ∈ tail := by
          simp only [List.mem_cons] at rightMember
          rcases rightMember with rightMember | rightMember
          · subst right
            exact False.elim (headJob rightJob)
          · exact rightMember
        exact inductionHypothesis tailOne left right leftTail leftJob rightTail rightJob

private theorem matchingCount_one_resultForJob (job : Job) :
    ∀ (results : List PrimitiveResult), matchingCount job results = 1 →
      ∃ result, resultForJob? job results = some result ∧
        result ∈ results ∧ result.job = job := by
  intro results
  induction results with
  | nil =>
      intro counted
      simp [matchingCount] at counted
  | cons result remaining inductionHypothesis =>
      intro counted
      by_cases matching : result.job = job
      · exact ⟨result, by simp [resultForJob?, matching], by simp, matching⟩
      · have tailCount : matchingCount job remaining = 1 := by
          simpa [matchingCount, matching] using counted
        obtain ⟨later, lookup, member, laterJob⟩ := inductionHypothesis tailCount
        exact ⟨later, by simp [resultForJob?, matching, lookup],
          by simp [member], laterJob⟩

private theorem resultForJob?_eq_cached_of_matchingCount_one (job : Job)
    (results : List PrimitiveResult) (cached : PrimitiveResult)
    (counted : matchingCount job results = 1) (cachedMember : cached ∈ results)
    (cachedJob : cached.job = job) :
    resultForJob? job results = some cached := by
  obtain ⟨first, firstLookup, firstMember, firstJob⟩ :=
    matchingCount_one_resultForJob job results counted
  have firstEqCached :=
    matchingCount_one_unique job results counted first cached
      firstMember firstJob cachedMember cachedJob
  simpa [firstEqCached] using firstLookup

private theorem resultForJob?_some_sound (job : Job) :
    ∀ (results : List PrimitiveResult) (result : PrimitiveResult),
      resultForJob? job results = some result →
        result ∈ results ∧ result.job = job := by
  intro results
  induction results with
  | nil =>
      intro result lookup
      simp [resultForJob?] at lookup
  | cons head tail inductionHypothesis =>
      intro result lookup
      by_cases matching : head.job = job
      · have optionEq : some head = some result := by
          simpa [resultForJob?, matching] using lookup
        have resultEq : result = head := Option.some.inj optionEq.symm
        subst result
        exact ⟨by simp, matching⟩
      · have tailLookup : resultForJob? job tail = some result := by
          simpa [resultForJob?, matching] using lookup
        obtain ⟨member, resultJob⟩ := inductionHypothesis result tailLookup
        exact ⟨by simp [member], resultJob⟩
private theorem checkIndexedCoverage_ok_iff (jobs : List Job) (counts : ResultCountIndex) :
    checkIndexedCoverage jobs counts = .ok () ↔
      ∀ job, job ∈ jobs → countAt counts job.id.toNat = 1 := by
  induction jobs with
  | nil =>
      simp [checkIndexedCoverage, checkIndexedCoverage.go]
  | cons job remaining inductionHypothesis =>
      generalize counted : countAt counts job.id.toNat = count
      cases count with
      | zero =>
          simp [checkIndexedCoverage, checkIndexedCoverage.go, counted]
      | succ predecessor =>
          cases predecessor with
          | zero =>
              constructor
              · intro covered candidate member
                have tailCovered : checkIndexedCoverage remaining counts = .ok () := by
                  simpa [checkIndexedCoverage, checkIndexedCoverage.go, counted] using covered
                simp only [List.mem_cons] at member
                rcases member with member | member
                · subst candidate
                  simpa using counted
                · exact (inductionHypothesis.mp tailCovered) candidate member
              · intro covered
                have tailCovered : checkIndexedCoverage remaining counts = .ok () :=
                  inductionHypothesis.mpr
                    (fun candidate member => covered candidate (by simp [member]))
                simpa [checkIndexedCoverage, checkIndexedCoverage.go, counted] using tailCovered
          | succ excess =>
              simp [checkIndexedCoverage, checkIndexedCoverage.go, counted]

/-- A successful indexed validation has exactly the logical result-bijection
and primitive-success meaning, while retaining the actual scan state it used. -/
theorem validateResults_ok_iff (jobs : List Job) (results : List PrimitiveResult)
    (scan : ResultScan) (unique : JobIdsUnique jobs) :
    validateResults jobs results = .ok scan ↔
      scan = scanResults (expectedJobIndex jobs) results emptyResultScan ∧
        ResultsAccepted jobs results := by
  constructor
  · intro validated
    let scanned := scanResults (expectedJobIndex jobs) results emptyResultScan
    cases coverage : checkIndexedCoverage jobs scanned.counts with
    | error error =>
        simp [validateResults, scanned, coverage] at validated
    | ok unit =>
        cases unit
        cases unexpected : scanned.unexpected with
        | true =>
            simp [validateResults, scanned, coverage, unexpected] at validated
        | false =>
            cases primitive : scanned.primitiveFailed with
            | true =>
                simp [validateResults, scanned, coverage, unexpected, primitive] at validated
            | false =>
                have scanEq : scan = scanned := by
                  symm
                  simpa [validateResults, scanned, coverage, unexpected, primitive] using validated
                refine ⟨scanEq, ?_⟩
                have covered :
                    ∀ job, job ∈ jobs → countAt scanned.counts job.id.toNat = 1 :=
                  (checkIndexedCoverage_ok_iff jobs scanned.counts).mp coverage
                have required :
                    ∀ job, job ∈ jobs → matchingCount job results = 1 := by
                  intro job jobRequired
                  have countFormula :=
                    scanResults_count_at jobs unique job jobRequired results emptyResultScan
                  have counted : countAt scanned.counts job.id.toNat = 1 :=
                    covered job jobRequired
                  rw [counted] at countFormula
                  simpa [scanned, emptyResultScan, countAt] using countFormula.symm
                have noForeign :
                    ¬ ∃ result, result ∈ results ∧ result.job ∉ jobs := by
                  intro foreign
                  have flagged :
                      scanned.unexpected = true :=
                    (scanResults_unexpected_iff jobs unique results emptyResultScan).mpr
                      (Or.inr foreign)
                  simp [unexpected] at flagged
                have expected :
                    ∀ result, result ∈ results → result.job ∈ jobs := by
                  intro result resultMember
                  by_cases foreign : result.job ∈ jobs
                  · exact foreign
                  · exact False.elim (noForeign ⟨result, resultMember, foreign⟩)
                have noInvalid :
                    ¬ ∃ result, result ∈ results ∧
                      result.job ∈ jobs ∧ ¬ PrimitiveOutputAccepted result := by
                  intro invalid
                  have flagged :
                      scanned.primitiveFailed = true :=
                    (scanResults_primitiveFailed_iff jobs unique results emptyResultScan).mpr
                      (Or.inr invalid)
                  simp [primitive] at flagged
                have primitive :
                    ∀ result, result ∈ results → PrimitiveOutputAccepted result := by
                  intro result resultMember
                  letI : Decidable (PrimitiveOutputAccepted result) := by
                    unfold PrimitiveOutputAccepted
                    split <;> infer_instance
                  have resultExpected := expected result resultMember
                  by_cases rejected : PrimitiveOutputAccepted result
                  · exact rejected
                  · exact False.elim
                      (noInvalid ⟨result, resultMember, resultExpected, rejected⟩)
                refine ⟨⟨required, expected⟩, ?_⟩
                intro result resultMember
                exact ⟨result.job, expected result resultMember, rfl,
                  primitive result resultMember⟩
  · rintro ⟨scanEq, accepted⟩
    subst scan
    let scanned := scanResults (expectedJobIndex jobs) results emptyResultScan
    have coverage : checkIndexedCoverage jobs scanned.counts = .ok () := by
      apply (checkIndexedCoverage_ok_iff jobs scanned.counts).mpr
      intro job jobRequired
      have countFormula :=
        scanResults_count_at jobs unique job jobRequired results emptyResultScan
      have counted := accepted.1.1 job jobRequired
      simpa [scanned, emptyResultScan, countAt, counted] using countFormula
    have unexpected : scanned.unexpected = false := by
      cases flag : scanned.unexpected with
      | false => simp [flag]
      | true =>
          have flagged :=
            (scanResults_unexpected_iff jobs unique results emptyResultScan).mp flag
          rcases flagged with initial | ⟨result, resultMember, foreign⟩
          · simp [emptyResultScan] at initial
          · exact False.elim (foreign (accepted.1.2 result resultMember))
    have primitive : scanned.primitiveFailed = false := by
      cases flag : scanned.primitiveFailed with
      | false => simp [flag]
      | true =>
          have flagged :=
            (scanResults_primitiveFailed_iff jobs unique results emptyResultScan).mp flag
          rcases flagged with initial | ⟨result, resultMember, required, rejected⟩
          · simp [emptyResultScan] at initial
          · obtain ⟨job, _, sameJob, primitiveAccepted⟩ :=
              accepted.2 result resultMember
            exact False.elim (rejected primitiveAccepted)
    simpa [validateResults, scanned, coverage, unexpected, primitive]

/-- `checkResults` is the optimized indexed validator, not a reference
traversal; canonical request-ID injectivity supplies its required domain. -/
theorem checkResults_ok_iff (jobs : List Job) (results : List PrimitiveResult)
    (unique : JobIdsUnique jobs) :
    checkResults jobs results = .ok () ↔ ResultsAccepted jobs results := by
  constructor
  · intro checked
    cases validated : validateResults jobs results with
    | error error =>
        simp [checkResults, validated] at checked
    | ok scan =>
        exact (validateResults_ok_iff jobs results scan unique).mp validated |>.2
  · intro accepted
    have validated :
        validateResults jobs results =
          .ok (scanResults (expectedJobIndex jobs) results emptyResultScan) :=
      (validateResults_ok_iff jobs results
        (scanResults (expectedJobIndex jobs) results emptyResultScan) unique).mpr
          ⟨rfl, accepted⟩
    simp [checkResults, validated]


private theorem planCoverage_root_member (binding : Binding) (changes : List Change)
    (contexts : List SpendContext) (jobs : List Job)
    (coverage : PlanCoverage binding changes contexts jobs) :
    rootJob binding changes ∈ jobs := by
  rcases coverage with ⟨scripts, jobsEq, _⟩
  subst jobs
  simp

private theorem preparedPlan_root_member (input : PreparationInput) (plan : Plan)
    (prepared : SelectedPreparedPlan ExecutedPreparation input plan) :
    rootJob plan.binding plan.changes ∈ plan.jobs := by
  rcases prepared with ⟨_, _, _, _, planPrepared⟩
  exact planCoverage_root_member plan.binding plan.changes plan.contexts plan.jobs
    planPrepared.2.2.2.2.2.2

/-- Coverage plus canonical ID injectivity makes the optimized root cache a
unique real root result, rather than a derived or invented commitment source. -/
private theorem successful_scan_root (jobs : List Job) (unique : JobIdsUnique jobs)
    (root : Job) (rootRequired : root ∈ jobs) (rootZero : root.id.toNat = 0)
    (results : List PrimitiveResult) (accepted : ResultsAccepted jobs results) :
    ∃ cached,
      (scanResults (expectedJobIndex jobs) results emptyResultScan).rootResult = some cached ∧
        cached ∈ results ∧ cached.job = root := by
  have counted : matchingCount root results = 1 := accepted.1.1 root rootRequired
  exact scanResults_cached_unique_root jobs unique root rootRequired rootZero
    results emptyResultScan (by simp [emptyResultScan]) counted

/-- Finalization is precisely package-selected canonical planning plus a
complete successful indexed result bijection and the digest decoded from its
cached root request. -/
theorem finalize_ok_iff (input : PreparationInput) (plan : Plan) (results : List PrimitiveResult)
    (transition : AcceptedTransition) :
    finalize input plan results = .ok transition ↔
      transition.plan = plan ∧ transition.results = results ∧
        SelectedAcceptedTransitionSpec ExecutedPreparation input transition := by
  constructor
  · intro finalized
    cases prepared : prepare input with
    | error error =>
        simp [finalize, prepared] at finalized
    | ok canonical =>
        by_cases samePlan : plan = canonical
        · have preparedPlan : SelectedPreparedPlan ExecutedPreparation input canonical :=
            (prepare_ok_iff input canonical).mp prepared
          have unique : JobIdsUnique canonical.jobs :=
            preparedPlan_jobIdsUnique input canonical preparedPlan
          have rootRequired :
              rootJob canonical.binding canonical.changes ∈ canonical.jobs :=
            preparedPlan_root_member input canonical preparedPlan
          cases validated : validateResults canonical.jobs results with
          | error error =>
              simp [finalize, prepared, samePlan, validated] at finalized
          | ok scan =>
              cases root : scan.rootResult with
              | none =>
                  simp [finalize, prepared, samePlan, validated, root] at finalized
              | some rootResult =>
                  cases digest : Hash32.ofWireBytes rootResult.output with
                  | none =>
                      simp [finalize, prepared, samePlan, validated, root, digest] at finalized
                  | some commitment =>
                      have transitionEq :
                          { plan := canonical
                            results := results
                            commitment := commitment } =
                            transition := by
                        simpa [finalize, prepared, samePlan, validated, root, digest] using finalized
                      subst transition
                      have validatedSpec :=
                        (validateResults_ok_iff canonical.jobs results scan unique).mp validated
                      have cachedRoot :
                          (scanResults (expectedJobIndex canonical.jobs) results emptyResultScan).rootResult =
                            some rootResult := by
                        simpa [validatedSpec.1] using root
                      obtain ⟨cached, cachedResult, cachedMember, cachedJob⟩ :=
                        successful_scan_root canonical.jobs unique
                          (rootJob canonical.binding canonical.changes) rootRequired
                          (by simp [rootJob]) results validatedSpec.2
                      have cachedEqRoot : cached = rootResult :=
                        Option.some.inj (cachedResult.symm.trans cachedRoot)
                      have rootCount :
                          matchingCount (rootJob canonical.binding canonical.changes) results = 1 :=
                        validatedSpec.2.1.1 _ rootRequired
                      have rootLookup :
                          resultForJob? (rootJob canonical.binding canonical.changes) results =
                            some rootResult :=
                        resultForJob?_eq_cached_of_matchingCount_one
                          (rootJob canonical.binding canonical.changes) results rootResult rootCount
                          (by simpa [cachedEqRoot] using cachedMember)
                          (by simpa [cachedEqRoot] using cachedJob)
                      refine ⟨samePlan.symm, rfl, ?_⟩
                      rcases preparedPlan with ⟨policy, selectedPolicy, policyPrepared⟩
                      exact ⟨policy, selectedPolicy, policyPrepared, validatedSpec.2,
                        rootResult, rootLookup, digest⟩
        · simp [finalize, prepared, samePlan] at finalized
  · rintro ⟨samePlan, sameResults, policy, selectedPolicy, policyPrepared,
      successful, rootResult, rootLookup, commitmentResult⟩
    rcases policyPrepared with ⟨preparedState, statePrepared, planPrepared⟩
    have selectedPlan : SelectedPreparedPlan ExecutedPreparation input transition.plan :=
      ⟨policy, selectedPolicy, preparedState, statePrepared, planPrepared⟩
    have preparedResult := (prepare_ok_iff input transition.plan).mpr selectedPlan
    have unique : JobIdsUnique transition.plan.jobs :=
      preparedPlan_jobIdsUnique input transition.plan selectedPlan
    have rootRequired :
        rootJob transition.plan.binding transition.plan.changes ∈ transition.plan.jobs :=
      preparedPlan_root_member input transition.plan selectedPlan
    have successfulResults : ResultsAccepted transition.plan.jobs results := by
      simpa [SuccessfulResults, sameResults] using successful
    have rootLookupResults :
        resultForJob? (rootJob transition.plan.binding transition.plan.changes) results =
          some rootResult := by
      simpa [sameResults] using rootLookup
    obtain ⟨rootMemberResults, rootJobEq⟩ :=
      resultForJob?_some_sound
        (rootJob transition.plan.binding transition.plan.changes) results rootResult rootLookupResults
    have validated :
        validateResults transition.plan.jobs results =
          .ok (scanResults (expectedJobIndex transition.plan.jobs) results emptyResultScan) :=
      (validateResults_ok_iff transition.plan.jobs results
        (scanResults (expectedJobIndex transition.plan.jobs) results emptyResultScan) unique).mpr
          ⟨rfl, successfulResults⟩
    obtain ⟨cached, cachedResult, cachedMember, cachedJob⟩ :=
      successful_scan_root transition.plan.jobs unique
        (rootJob transition.plan.binding transition.plan.changes) rootRequired
        (by simp [rootJob]) results successfulResults
    have counted :
        matchingCount (rootJob transition.plan.binding transition.plan.changes) results = 1 :=
      successfulResults.1.1 _ rootRequired
    have cachedEqRoot : cached = rootResult :=
      matchingCount_one_unique
        (rootJob transition.plan.binding transition.plan.changes) results counted
        cached rootResult cachedMember cachedJob rootMemberResults rootJobEq
    have cachedDigest : Hash32.ofWireBytes cached.output = some transition.commitment := by
      simpa [cachedEqRoot] using commitmentResult
    have emittedTransition :
        { plan := transition.plan
          results := results
          commitment := transition.commitment } = transition := by
      cases transition
      simp_all
    simpa [finalize, preparedResult, samePlan.symm, validated, cachedResult,
      cachedDigest, sameResults, emittedTransition]

/-- Scoped foreign soundness turns accepted byte encodings into obligations for every required job. -/
theorem finalize_accepts_backend_sound_obligations (stateRoot : StateRootPrimitive)
    (script : ScriptPrimitive) (input : PreparationInput) (plan : Plan)
    (results : List PrimitiveResult) (transition : AcceptedTransition)
    (accepted : finalize input plan results = .ok transition)
    (sound : ScopedPrimitiveSound stateRoot script input transition.plan transition.results) :
    SelectedAcceptedTransitionSpec ExecutedPreparation input transition ∧
      RequiredPrimitiveObligations stateRoot script input transition := by
  have acceptedSpec : SelectedAcceptedTransitionSpec ExecutedPreparation input transition :=
    ((finalize_ok_iff input plan results transition).mp accepted).2.2
  refine ⟨acceptedSpec, ?_⟩
  rcases acceptedSpec with ⟨_, _, _, successful, _⟩
  rcases successful with ⟨bijection, _⟩
  rcases bijection with ⟨counted, _⟩
  intro job required
  obtain ⟨result, resultMember, resultJob⟩ :=
    matchingCount_one_has_result job transition.results (counted job required)
  refine ⟨result, resultMember, ?_⟩
  simpa [resultJob] using sound result resultMember


/-- Commit acceptance is full revalidation plus exact parent identity and a nonwrapping epoch. -/
theorem checkCommit_ok_iff (current : ParentId) (input : PreparationInput)
    (transition : AcceptedTransition) (record : CommitRecord) :
    checkCommit current input transition = .ok record ↔
      record.transition = transition ∧ CommitSpec ExecutedPreparation current input record := by
  letI : Decidable (generationExhausted current) := by
    unfold generationExhausted
    infer_instance
  constructor
  · intro committed
    cases finalized : finalize input transition.plan transition.results with
    | error error => simp [checkCommit, finalized] at committed
    | ok canonical =>
        by_cases exactTransition : transition = canonical
        · subst transition
          by_cases exactParent : current = canonical.plan.binding.parent
          · by_cases exhausted : generationExhausted current
            · simp [checkCommit, finalized, exactParent] at committed
              rw [if_pos exhausted] at committed
              cases committed
            · have reduced := committed
              simp [checkCommit, finalized, exactParent] at reduced
              rw [if_neg exhausted] at reduced
              have canonicalParent : canonical.plan.binding.parent = current := exactParent.symm
              have recordEq :
                  { transition := canonical
                    committed := nextParent current canonical.plan canonical.commitment } = record := by
                simpa [canonicalParent] using Except.ok.inj reduced
              subst record
              refine ⟨rfl, ?_⟩
              refine ⟨?_, exactParent, exhausted, rfl⟩
              exact ((finalize_ok_iff input canonical.plan canonical.results canonical).mp finalized).2.2
          · simp [checkCommit, finalized, exactParent] at committed
        · simp [checkCommit, finalized, exactTransition] at committed
  · rintro ⟨sameTransition, accepted, currentParent, notExhausted, committedParent⟩
    subst transition
    have finalized : finalize input record.transition.plan record.transition.results =
        .ok record.transition :=
      (finalize_ok_iff input record.transition.plan record.transition.results record.transition).mpr
        ⟨rfl, rfl, accepted⟩
    have bindingParent : record.transition.plan.binding.parent = current := currentParent.symm
    simp [checkCommit, finalized, bindingParent, notExhausted]
    rw [← committedParent]

/-- Undo acceptance revalidates the committed transition and advances, rather than restores, its epoch. -/
theorem checkUndo_ok_iff (current : ParentId) (input : PreparationInput) (record : CommitRecord)
    (output : UndoOutput) :
    checkUndo current input record = .ok output ↔ UndoSpec ExecutedPreparation current input record output := by
  letI : Decidable (SameLogicalParent current record.committed) := by
    unfold SameLogicalParent
    infer_instance
  letI : Decidable (generationExhausted current) := by
    unfold generationExhausted
    infer_instance
  constructor
  · intro undone
    cases committed : checkCommit record.transition.plan.binding.parent input record.transition with
    | error error => simp [checkUndo, committed] at undone
    | ok canonical =>
        by_cases exactRecord : record = canonical
        · subst record
          by_cases logicalCurrent : SameLogicalParent current canonical.committed
          · by_cases epochCurrent :
                canonical.committed.generation.toNat ≤ current.generation.toNat
            · by_cases exhausted : generationExhausted current
              · simp [checkUndo, committed, logicalCurrent, epochCurrent, exhausted] at undone
              · have outputEq :
                    { restored :=
                        { network := canonical.transition.plan.binding.parent.network
                          blockHash := canonical.transition.plan.binding.parent.blockHash
                          height := canonical.transition.plan.binding.parent.height
                          commitment := canonical.transition.plan.binding.parent.commitment
                          generation := current.generation + 1 }
                      changes := reverseChanges canonical.transition.plan.changes } = output := by
                  simpa [checkUndo, committed, logicalCurrent, epochCurrent, exhausted] using undone
                subst output
                have commitSpec : CommitSpec ExecutedPreparation canonical.transition.plan.binding.parent input canonical :=
                  ((checkCommit_ok_iff canonical.transition.plan.binding.parent input
                    canonical.transition canonical).mp committed).2
                exact ⟨commitSpec, ⟨logicalCurrent, epochCurrent⟩, exhausted, rfl, rfl⟩
            · simp [checkUndo, committed, logicalCurrent, epochCurrent] at undone
          · simp [checkUndo, committed, logicalCurrent] at undone
        · simp [checkUndo, committed, exactRecord] at undone
  · rintro ⟨commitSpec, ⟨logicalCurrent, epochCurrent⟩, notExhausted, changes, restored⟩
    have committed : checkCommit record.transition.plan.binding.parent input record.transition = .ok record :=
      (checkCommit_ok_iff record.transition.plan.binding.parent input record.transition record).mpr
        ⟨rfl, commitSpec⟩
    have outputEq :
        { restored :=
            { network := record.transition.plan.binding.parent.network
              blockHash := record.transition.plan.binding.parent.blockHash
              height := record.transition.plan.binding.parent.height
              commitment := record.transition.plan.binding.parent.commitment
              generation := current.generation + 1 }
          changes := reverseChanges record.transition.plan.changes } = output := by
      cases output
      simp_all
    rw [← outputEq]
    simpa [checkUndo, committed, logicalCurrent, epochCurrent, notExhausted]

/-- The rollback parent has the old logical identity even though it intentionally has a new epoch. -/
theorem undo_spec_restores_logical_parent {current : ParentId} {input : PreparationInput}
    {record : CommitRecord} {output : UndoOutput} (valid : UndoSpec ExecutedPreparation current input record output) :
    SameLogicalParent output.restored record.transition.plan.binding.parent := by
  rcases valid with ⟨_, _, _, _, restored⟩
  simp [SameLogicalParent, restored]

theorem undo_spec_advances_generation {current : ParentId} {input : PreparationInput}
    {record : CommitRecord} {output : UndoOutput} (valid : UndoSpec ExecutedPreparation current input record output) :
    output.restored.generation = current.generation + 1 := by
  rcases valid with ⟨_, _, _, _, restored⟩
  simpa [restored]
/-- A record committed at an earlier epoch remains undoable from a later epoch of its same view. -/
theorem checkUndo_accepts_ancestor_epoch (current : ParentId) (input : PreparationInput)
    (record : CommitRecord) (commitSpec : CommitSpec ExecutedPreparation record.transition.plan.binding.parent input record)
    (sameView : SameLogicalParent current record.committed)
    (laterEpoch : record.committed.generation.toNat ≤ current.generation.toNat)
    (notExhausted : ¬ generationExhausted current) :
    checkUndo current input record =
      .ok
        { restored :=
            { network := record.transition.plan.binding.parent.network
              blockHash := record.transition.plan.binding.parent.blockHash
              height := record.transition.plan.binding.parent.height
              commitment := record.transition.plan.binding.parent.commitment
              generation := current.generation + 1 }
          changes := reverseChanges record.transition.plan.changes } := by
  apply (checkUndo_ok_iff current input record _).mpr
  exact ⟨commitSpec, ⟨sameView, laterEpoch⟩, notExhausted, rfl, rfl⟩


/-- Omitting any required result cannot produce an accepted transition. -/
theorem finalize_rejects_missing_required_result (input : PreparationInput) (plan : Plan)
    (results : List PrimitiveResult) (job : Job) (required : job ∈ plan.jobs)
    (missing : matchingCount job results = 0) :
    ∀ transition, finalize input plan results ≠ .ok transition := by
  intro transition accepted
  rcases (finalize_ok_iff input plan results transition).mp accepted with
    ⟨samePlan, sameResults, acceptedSpec⟩
  rcases acceptedSpec with ⟨_, _, _, successful, _⟩
  have requiredCanonical : job ∈ transition.plan.jobs := by
    simpa [samePlan] using required
  have countedCanonical : matchingCount job transition.results = 1 :=
    successful.1.1 job requiredCanonical
  have counted : matchingCount job results = 1 := by
    simpa [sameResults] using countedCanonical
  exact Nat.zero_ne_one (missing.symm.trans counted)

/-- Removing the mandatory root request is rejected before any primitive result is trusted. -/
theorem finalize_rejects_missing_root_request (input : PreparationInput) (canonical proposed : Plan)
    (results : List PrimitiveResult) (prepared : prepare input = .ok canonical)
    (missing : rootJob canonical.binding canonical.changes ∉ proposed.jobs) :
    finalize input proposed results = .error .planMismatch := by
  have semanticPlan : SelectedPreparedPlan ExecutedPreparation input canonical :=
    (prepare_ok_iff input canonical).mp prepared
  rcases semanticPlan with ⟨_, _, _, _, planFromState⟩
  obtain ⟨scripts, jobs, _⟩ := planFromState.2.2.2.2.2.2
  have canonicalRoot : rootJob canonical.binding canonical.changes ∈ canonical.jobs := by
    simp [jobs]
  have differentPlan : proposed ≠ canonical := by
    intro samePlan
    subst proposed
    exact missing canonicalRoot
  simp [finalize, prepared, differentPlan]

/-- A finalized transition cannot be committed against any distinct parent identity. -/
theorem checkCommit_rejects_stale_parent (current : ParentId) (input : PreparationInput)
    (transition : AcceptedTransition) (record : CommitRecord)
    (committed : checkCommit transition.plan.binding.parent input transition = .ok record)
    (stale : current ≠ transition.plan.binding.parent) :
    checkCommit current input transition = .error .staleParent := by
  rcases (checkCommit_ok_iff transition.plan.binding.parent input transition record).mp committed with
    ⟨sameTransition, commitSpec⟩
  have accepted : SelectedAcceptedTransitionSpec ExecutedPreparation input transition := by
    simpa [sameTransition] using commitSpec.1
  have finalized : finalize input transition.plan transition.results = .ok transition :=
    (finalize_ok_iff input transition.plan transition.results transition).mpr
      ⟨rfl, rfl, accepted⟩
  simp [checkCommit, finalized, stale]

/-- Relabeling a transition's complete binding is rejected even before stale-parent comparison. -/
theorem checkCommit_rejects_relabelled_binding (current : ParentId) (input : PreparationInput)
    (canonical : Plan) (transition : AcceptedTransition)
    (prepared : prepare input = .ok canonical)
    (relabelled : transition.plan.binding ≠ bindingOf input) :
    checkCommit current input transition = .error .planMismatch := by
  have semanticPlan : SelectedPreparedPlan ExecutedPreparation input canonical :=
    (prepare_ok_iff input canonical).mp prepared
  rcases semanticPlan with ⟨_, _, _, _, planFromState⟩
  have canonicalBinding : canonical.binding = bindingOf input := planFromState.1
  have differentPlan : transition.plan ≠ canonical := by
    intro samePlan
    apply relabelled
    calc
      transition.plan.binding = canonical.binding := congrArg Plan.binding samePlan
      _ = bindingOf input := canonicalBinding
  have finalized : finalize input transition.plan transition.results = .error .planMismatch := by
    simp [finalize, prepared, differentPlan]
  simp [checkCommit, finalized]
/-- Omitting the mandatory root request result is a real rejection, even if no other result is bad. -/
theorem finalize_rejects_omitted_root (input : PreparationInput) (plan : Plan)
    (prepared : prepare input = .ok plan) :
    finalize input plan [] = .error .missingResult := by
  have semanticPlan : SelectedPreparedPlan ExecutedPreparation input plan :=
    (prepare_ok_iff input plan).mp prepared
  rcases semanticPlan with ⟨_, _, _, _, planFromState⟩
  obtain ⟨scripts, jobs, _⟩ := planFromState.2.2.2.2.2.2
  simpa [finalize, prepared, jobs, validateResults, scanResults, emptyResultScan,
    checkIndexedCoverage, checkIndexedCoverage.go, countAt]

end Zcash.Validation.Seeded
