import Zcash.Runtime.Historical.LocalOriginalGatesAction
import Zcash.Validation.Historical.ActionFailureOrder

namespace Zcash.Runtime.Historical.BranchProbe.LocalOriginalFailuresAction

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Primitives.Ironwood
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open ActionAuthorization LocalAuthorization

/-- The selected plan's exact message, original signature bytes and represented key. -/
def Spend (site : Occurrence) (plan : Plan) (use : ActionUse) : Prop :=
  Primitives.RedPallas.Valid .spendAuth use.inputs.rk.representation.toWireBytes
    plan.message.val (use.signature.extract site.transaction.bytes)

def Binding (site : Occurrence) (plan : Plan) : Prop :=
  Primitives.RedPallas.Valid .binding plan.bindingKey.representation.toWireBytes
    plan.message.val site.bindingSignature

/-- `Selected.Accepted` is the canonical reader (including the selected revision's
remainder policy) and deployed equation on the original instance columns. -/
inductive AtPlan (site : Occurrence) (plan : Plan) : LocalAuthorization.Error → Prop where
  | proof : ¬ Selected.Accepted (input site plan) → AtPlan site plan (.invalid site.job)
  | spend {before after use} : Selected.Accepted (input site plan) →
      plan.actions = before ++ use :: after → (∀ a ∈ before, Spend site plan a) → ¬ Spend site plan use →
      AtPlan site plan (.invalidSignature site.job (.spend before.length))
  | binding : Selected.Accepted (input site plan) → (∀ a ∈ plan.actions, Spend site plan a) →
      ¬ Binding site plan → AtPlan site plan (.invalidSignature site.job .binding)

/-- The occurrence is attached to the original block and the scheduled job;
plan normalization is determined by the independently represented fields. -/
def AtSite (scope : MixedBlockValidation.Prepared) (job : Job) (error : LocalAuthorization.Error) : Prop :=
  ∃ (site : Occurrence) (raw : ByteArray), site.job = job ∧
    site.Original scope.prepared scope.commitments.projection raw ∧ PlanDomain site ∧
    ∀ plan, SourcePlan Primitives.Pallas.group Blake2b256.hash site plan → AtPlan site plan error

/-- The full-local preauthorization schedule, before any state/receipt work. -/
def Failure (scope : MixedBlockValidation.Prepared) (error : LocalAuthorization.Error) : Prop :=
  ∃ job, SourceFailureOrder.Reached (SiteSource LocalDecision.check true scope) (AtSite scope)
    (jobs scope true) job error

private theorem spends_ok {site : Occurrence} {plan : Plan} {rows : List ActionUse} (i : Nat)
    (valid : ∀ a ∈ rows, Spend site plan a) :
    RedPallas.verifySpends (fun _ => plan.message.val) (fun i _ => i) (·.inputs.rk.representation)
      (fun a : ActionUse => a.signature.extract site.transaction.bytes) i rows = .ok () := by
  induction rows generalizing i with
  | nil => rfl
  | cons a rest ih =>
    have yes := (Primitives.RedPallas.verify_iff _ _ _ _).mpr (valid a List.mem_cons_self)
    simpa [RedPallas.verifySpends, yes] using ih (i + 1) (fun x mem => valid x (List.mem_cons_of_mem _ mem))

private theorem spends_error {site : Occurrence} {plan : Plan} {use : ActionUse} {after : List ActionUse}
    (before : List ActionUse) (valid : ∀ a ∈ before, Spend site plan a) (bad : ¬ Spend site plan use) (i : Nat) :
    RedPallas.verifySpends (fun _ => plan.message.val) (fun i _ => i) (·.inputs.rk.representation)
      (fun a : ActionUse => a.signature.extract site.transaction.bytes) i (before ++ use :: after) =
        .error (.spend (i + before.length)) := by
  induction before generalizing i with
  | nil =>
    have no := Bool.eq_false_iff.mpr (fun ok => bad ((Primitives.RedPallas.verify_iff _ _ _ _).mp ok))
    simp [RedPallas.verifySpends, no]
  | cons a rest ih =>
    have yes := (Primitives.RedPallas.verify_iff _ _ _ _).mpr (valid a List.mem_cons_self)
    have same : i + (a :: rest).length = i + 1 + rest.length := by simp; omega
    simpa only [List.cons_append, RedPallas.verifySpends, yes, ↓reduceIte, same] using
      ih (fun x mem => valid x (List.mem_cons_of_mem _ mem)) (i + 1)

private theorem spends_refused {site : Occurrence} {plan : Plan} {rows : List ActionUse} {start failure}
    (ran : RedPallas.verifySpends (fun _ => plan.message.val) (fun i _ => i) (·.inputs.rk.representation)
      (fun a : ActionUse => a.signature.extract site.transaction.bytes) start rows = .error failure) :
    ∃ before use after, rows = before ++ use :: after ∧ failure = .spend (start + before.length) ∧
      (∀ a ∈ before, Spend site plan a) ∧ ¬ Spend site plan use := by
  induction rows generalizing start with
  | nil => cases ran
  | cons a rest ih =>
    unfold RedPallas.verifySpends at ran
    split at ran
    · rename_i passed
      obtain ⟨before, use, after, ordered, ordinal, earlier, bad⟩ := ih ran
      exact ⟨a :: before, use, after, congrArg (a :: ·) ordered, by
        rw [ordinal, List.length_cons]; congr 1; omega, fun x mem =>
        (List.mem_cons.mp mem).elim (fun eq => eq ▸ (Primitives.RedPallas.verify_iff _ _ _ _).mp passed) (earlier x), bad⟩
    · rename_i no
      cases ran
      exact ⟨[], a, rest, rfl, by simp, by simp,
        fun yes => no ((Primitives.RedPallas.verify_iff _ _ _ _).mpr yes)⟩

/-- A reported signature refusal at the original represented plan is an
independent failed signature, with the exact SpendAuth prefix or Binding. -/
theorem AtPlan.of_signatures {site : Occurrence} {plan : Plan} {failure}
    (proof : Selected.Accepted (input site plan))
    (ran : RedPallas.verifyResolvedPlan site.bundle plan = .error failure) :
    AtPlan site plan (.invalidSignature site.job failure) := by
  unfold RedPallas.verifyResolvedPlan at ran
  change (RedPallas.verifySpends (fun _ => plan.message.val) (fun i _ => i) (·.inputs.rk.representation)
      (fun a : ActionUse => a.signature.extract site.transaction.bytes) 0 plan.actions >>= fun _ =>
    RedPallas.verifyBinding plan.bindingKey.representation plan.message.val site.bindingSignature) = .error failure at ran
  cases spends : RedPallas.verifySpends (fun _ => plan.message.val) (fun i _ => i) (·.inputs.rk.representation)
      (fun a : ActionUse => a.signature.extract site.transaction.bytes) 0 plan.actions with
  | error stop =>
    have same : stop = failure := by simpa [spends, bind, Except.bind] using ran
    subst stop
    obtain ⟨before, use, after, ordered, ordinal, earlier, bad⟩ := spends_refused spends
    rw [ordinal, Nat.zero_add]
    exact .spend proof ordered earlier bad
  | ok unit =>
    cases unit
    simp only [spends, bind, Except.bind, RedPallas.verifyBinding] at ran
    split at ran
    · contradiction
    · rename_i no
      cases ran
      exact .binding proof (fun a mem => (Primitives.RedPallas.verify_iff _ _ _ _).mp (RedPallas.verifySpends_ok spends a mem))
        (fun yes => no ((Primitives.RedPallas.verify_iff _ _ _ _).mpr yes))

private theorem signed_spend {site : Occurrence} {plan : Plan} {before after use}
    (split : plan.actions = before ++ use :: after) (valid : ∀ a ∈ before, Spend site plan a)
    (bad : ¬ Spend site plan use) :
    RedPallas.verifyResolvedPlan site.bundle plan = .error (.spend before.length) := by
  unfold RedPallas.verifyResolvedPlan
  simp only [split, show site.bundle.transaction = site.transaction from rfl, spends_error before valid bad 0,
    Nat.zero_add, bind, Except.bind]

private theorem signed_binding {site : Occurrence} {plan : Plan}
    (valid : ∀ a ∈ plan.actions, Spend site plan a) (bad : ¬ Binding site plan) :
    RedPallas.verifyResolvedPlan site.bundle plan = .error .binding := by
  have no := Bool.eq_false_iff.mpr (fun ok => bad ((Primitives.RedPallas.verify_iff _ _ _ _).mp ok))
  unfold RedPallas.verifyResolvedPlan RedPallas.verifyBinding
  simp only [show site.bundle.transaction = site.transaction from rfl, spends_ok (site := site) (plan := plan) 0 valid,
    show site.bundle.bindingSignature = site.bindingSignature from rfl, no, bind, Except.bind, Bool.false_eq_true, ↓reduceIte]

set_option backward.isDefEq.respectTransparency false in
private theorem occurrence_error {site : Occurrence} {plan : Plan} {failure}
    (source : AtPlan site plan failure)
    (support : Selected.Supported (input site plan))
    (built : ∃ checked, buildPlan Primitives.Pallas.group Zcash.Validation.Historical.Pallas.decoder
      Blake2b256.hash site = .ok checked ∧ checked.val = plan) :
    checkOccurrence LocalDecision.check true site = .error failure := by
  obtain ⟨builtPlan, built, rfl⟩ := built
  have rejectProof (no : ¬ Selected.Accepted (input site builtPlan.val)) :
      LocalDecision.check (input site builtPlan.val) = .invalid :=
    LocalDecision.check_invalid_iff.mpr ⟨support.domain, fun yes => no yes.2⟩
  unfold checkOccurrence
  split
  · rename_i err contradictory; rw [built] at contradictory; cases contradictory
  · rename_i actual found
    have same := Except.ok.inj (found.symm.trans built)
    subst actual
    have rejectSignatures (yes : Selected.Accepted (input site builtPlan.val)) {e}
        (signatures : RedPallas.verifyResolvedPlan site.bundle builtPlan.val = .error e) :
        checkResolved LocalDecision.check .full site.bundle builtPlan.val (input site builtPlan.val) rfl =
          .error (.signature e) := by
      have proof := LocalDecision.check_iff.mpr ⟨support, yes⟩
      unfold checkResolved
      split
      · rename_i incompatible; rw [proof] at incompatible; cases incompatible
      · rename_i incompatible; rw [proof] at incompatible; cases incompatible
      · change (match signed : RedPallas.verifyResolvedPlan site.bundle builtPlan.val with
          | .error failure => Except.error (ResolvedError.signature failure)
          | .ok () => Except.ok (⟨⟨proof, fun _ => signed,
              fun _ => (RedPallas.verifyResolvedPlan_ok signed).2⟩⟩ :
                PLift (ResolvedCheck LocalDecision.check .full site.bundle builtPlan.val))) =
          .error (.signature e)
        split
        · rename_i other rejected
          cases Except.error.inj (rejected.symm.trans signatures)
          rfl
        · rename_i passed; rw [signatures] at passed; cases passed
    cases source with
    | proof no =>
      have failed : checkResolved LocalDecision.check .full site.bundle builtPlan.val (input site builtPlan.val) rfl =
          .error .invalid := by
        unfold checkResolved
        split
        · rename_i incompatible; rw [rejectProof no] at incompatible; cases incompatible
        · rfl
        · rename_i incompatible; rw [rejectProof no] at incompatible; cases incompatible
      have exactFailure : checkResolved LocalDecision.check (if true = true then .full else .proofOnly)
          site.bundle builtPlan.val (input site builtPlan.val) rfl = .error .invalid := failed
      rw [exactFailure]
    | spend yes split valid bad =>
      have exactFailure : checkResolved LocalDecision.check (if true = true then .full else .proofOnly)
          site.bundle builtPlan.val (input site builtPlan.val) rfl = .error (.signature _) :=
        rejectSignatures yes (signed_spend split valid bad)
      rw [exactFailure]
    | binding yes valid bad =>
      have exactFailure : checkResolved LocalDecision.check (if true = true then .full else .proofOnly)
          site.bundle builtPlan.val (input site builtPlan.val) rfl = .error (.signature .binding) :=
        rejectSignatures yes (signed_binding valid bad)
      rw [exactFailure]

set_option backward.isDefEq.respectTransparency false in
private theorem site_error {scope job error} (source : AtSite scope job error)
    (scheduled : job ∈ scope.prepared.jobs) :
    checkSite LocalDecision.check true scope job scheduled = .error error := by
  obtain ⟨site, raw, rfl, original, domain, meaning⟩ := source
  obtain ⟨plan, built, normalized⟩ := buildPlan_complete Primitives.Pallas.group Blake2b256.hash
    original.wire domain Zcash.Validation.Historical.Pallas.faithful
  exact checkSite_occurrence_error original scheduled (occurrence_error (meaning plan.val normalized)
    (LocalOriginalGates.proofDomain original normalized) ⟨plan, built, rfl⟩)

theorem Failure.cause {scope error} (source : Failure scope error) :
    (∃ job, error = .invalid job) ∨ ∃ job signature, error = .invalidSignature job signature := by
  obtain ⟨_, _, _, _, _, site⟩ := source
  obtain ⟨occurrence, _, _, original, domain, meaning⟩ := site
  obtain ⟨plan, _, normalized⟩ := buildPlan_complete Primitives.Pallas.group Blake2b256.hash
    original.wire domain Zcash.Validation.Historical.Pallas.faithful
  cases meaning plan.val normalized with
  | proof => exact .inl ⟨_, rfl⟩
  | spend => exact .inr ⟨_, _, rfl⟩
  | binding => exact .inr ⟨_, _, rfl⟩

/-- Derive the actual gate refusal from the ordered original occurrences. -/
theorem Failure.runFor {scope error} (source : Failure scope error) :
    LocalAuthorization.runFor true LocalDecision.check scope = .error error :=
  runFor_error site_error source

end Zcash.Runtime.Historical.BranchProbe.LocalOriginalFailuresAction
