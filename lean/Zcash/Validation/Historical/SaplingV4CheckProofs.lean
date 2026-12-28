module

public import Zcash.Validation.Historical.SaplingV4Proofs

@[expose] public section

namespace Zcash.Validation.Historical.SaplingV4

open Zcash.Pools.Sapling Zcash.Pools.Sapling.Statement
open Zcash.Primitives.Historical Zcash.Primitives.Blake2b256
open SaplingAuthorization (Error Fields Plan Rows)
open Zcash.Transaction.SignatureDigest hiding Plan

attribute [local simp] bind pure Option.bind Except.bind Except.pure Except.mapError Except.map

private theorem observation_selected {prepared projection r source observed}
    (site : selectObservation prepared projection r = .ok (some (source, observed))) :
    select prepared projection r.job = some source ∧ r.saplingV4Authorization = some observed := by
  cases hc : candidate projection r.job <;> cases ho : r.saplingV4Authorization <;>
    simp [selectObservation, hc, ho] at site
  rename_i tx obs
  cases hp : preflight prepared projection r.job tx with
  | none => simp [hp] at site
  | some selected =>
    by_cases status : r.ok = true ∧ r.code = .ok
    · by_cases metadata : obs.format = 4 ∧ obs.branchId = selected.branchId
      · have same : selected = source ∧ obs = observed := by simpa [hp, status, metadata] using site
        simp [select, hc, hp, same.1, same.2]
      · simp [hp, status, metadata] at site
    · simp [hp, status] at site

private theorem observation_required {prepared projection r source}
    (selected : select prepared projection r.job = some source) :
    selectObservation prepared projection r ≠ .ok none := by
  cases hc : candidate projection r.job with
  | none => simp [select, hc] at selected
  | some tx =>
    have hp : preflight prepared projection r.job tx = some source := by simpa [select, hc] using selected
    cases ho : r.saplingV4Authorization with
    | none => simp [selectObservation, hc, ho]
    | some obs =>
      by_cases status : r.ok = true ∧ r.code = .ok <;>
        by_cases metadata : obs.format = 4 ∧ obs.branchId = source.branchId <;>
        simp [selectObservation, hc, hp, ho, status, metadata]

/-- No foreign observation can stand in for the selected V4 call, and a
selected call cannot accept a missing observation. -/
theorem checkOne_plan {hash prepared projection r raw} {source : Occurrence}
    (original : source.Original prepared projection raw)
    (selected : select prepared projection r.job = some source)
    (checked : checkOne hash prepared projection r = .ok ()) :
    ∃ plan : Plan, SourcePlan Coordinates.group hash source plan ∧
      r.saplingV4Authorization = some (batch plan source) ∧
      buildPlan Coordinates.group hash source ((batch plan source).spends.map (·.inputs))
        ((batch plan source).outputs.map (·.inputs)) = .ok plan := by
  cases site : selectObservation prepared projection r with
  | error e => simp [checkOne, site] at checked
  | ok pair =>
    cases pair with
    | none => exact (observation_required selected site).elim
    | some pair =>
      obtain ⟨selectedSource, obs⟩ := pair
      have ⟨sameSource, observed⟩ := observation_selected site
      have same := Option.some.inj (sameSource.symm.trans selected)
      subst selectedSource
      cases built : buildPlan Coordinates.group hash source (obs.spends.map (·.inputs))
          (obs.outputs.map (·.inputs)) with
      | error e => simp [checkOne, site, built] at checked
      | ok plan =>
        have sameBatch : batch plan source = obs := by
          by_cases equal : batch plan source = obs
          · exact equal
          · simp [checkOne, site, built, compareBatch, equal] at checked
        exact ⟨plan, buildPlan_sound original.wire built, by rw [sameBatch]; exact observed, by
          rw [sameBatch]; exact built⟩

theorem check_member {hash prepared projection rs r} (accepted : check hash prepared projection rs = .ok ())
    (member : r ∈ rs) : checkOne hash prepared projection r = .ok () := by
  induction rs with
  | nil => cases member
  | cons h t ih =>
    cases first : checkOne hash prepared projection h with
    | error e => simp [check, first] at accepted
    | ok u =>
      cases u
      simp [check, first] at accepted
      rcases List.mem_cons.mp member with rfl | later
      · exact first
      · exact ih accepted later

private theorem messageM_sound (hash : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req)) (job : Nat) (source : Occurrence) (d : Digest)
    (ok : messageM (m := Id) exchange job source = .ok d) : message hash source = .ok d := by
  cases result : ScriptZip.digestM (m := Id) exchange job source.job.txIndex signingRequest
      (.v4 source.transaction) source.context with
  | error e => simp [messageM, result] at ok
  | ok value =>
    have eq : value = d := by
      rw [messageM, result] at ok
      exact Except.ok.inj ok
    subst value
    have digest := ScriptZip.digestM_sound hash exchange truth job source.job.txIndex signingRequest
      (.v4 source.transaction) source.context d result
    cases h : V4.digest hash source.transaction source.context <;> simp [ScriptZip.digest, message, h] at digest ⊢
    exact digest

theorem checkOneM_sound (hash : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req)) (job : Nat)
    (prepared : Prepared) (projection : MixedBlockProjection.Projection) (r : Receipt)
    (ok : checkOneM (m := Id) exchange job prepared projection r = .ok ()) :
    checkOne hash prepared projection r = .ok () := by
  cases site : selectObservation prepared projection r with
  | error e => simp [checkOneM, site] at ok
  | ok pair =>
    cases pair with
    | none => simp [checkOne, site]
    | some obs =>
      obtain ⟨source, observed⟩ := obs
      cases built : buildFields Coordinates.group source (observed.spends.map (·.inputs))
          (observed.outputs.map (·.inputs)) with
      | error e => simp [checkOneM, buildPlanM, site, built] at ok
      | ok f =>
        cases computed : messageM (m := Id) exchange job source with
        | error e => simp [checkOneM, buildPlanM, site, built, computed] at ok
        | ok digest =>
          have same := messageM_sound hash exchange truth job source digest computed
          simpa [checkOne, checkOneM, site, buildPlanM, buildPlan, built, computed, same] using ok

theorem checkM_sound (hash : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req)) (job : Nat)
    (prepared : Prepared) (projection : MixedBlockProjection.Projection) (rs : List Receipt)
    (ok : checkM (m := Id) exchange job prepared projection rs = .ok ()) :
    check hash prepared projection rs = .ok () := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases one : checkOneM (m := Id) exchange job prepared projection r with
    | error e => simp [checkM, one] at ok
    | ok u =>
      cases u
      have first := checkOneM_sound hash exchange truth job prepared projection r one
      simp [checkM, one] at ok
      simp [check, first, ih ok]

/-- Staged availability bounds actual primitive preimages, not native proof
validity. The local pure checker has no provider input limit. -/
def Budget (hash : Interpretation) (prepared : Prepared) (projection : MixedBlockProjection.Projection)
    (r : Receipt) : Prop :=
  ∀ source, select prepared projection r.job = some source →
    ScriptZip.Ready hash (.v4 source.transaction) source.context

private theorem messageM_complete (hash : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req)) (job : Nat) (source : Occurrence)
    (budget : ScriptZip.Ready hash (.v4 source.transaction) source.context) :
    messageM (m := Id) exchange job source = message hash source := by
  obtain ⟨digest, staged, exactDigest⟩ := ScriptZip.digestM_progress hash exchange truth job source.job.txIndex
    signingRequest (.v4 source.transaction) source.context budget
  have pureDigest : message hash source = .ok digest := by
    cases h : V4.digest hash source.transaction source.context <;>
      simp [ScriptZip.digest, message, h] at exactDigest ⊢
    exact exactDigest
  simp [messageM, staged, pureDigest]

theorem checkOneM_refines (hash : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req)) (job : Nat)
    (prepared : Prepared) (projection : MixedBlockProjection.Projection) (r : Receipt)
    (budget : Budget hash prepared projection r) :
    checkOneM (m := Id) exchange job prepared projection r = checkOne hash prepared projection r := by
  cases site : selectObservation prepared projection r with
  | error e => simp [checkOneM, checkOne, site]
  | ok pair =>
    cases pair with
    | none => simp [checkOneM, checkOne, site]
    | some obs =>
      obtain ⟨source, observed⟩ := obs
      have ready := budget source (observation_selected site).1
      cases built : buildFields Coordinates.group source (observed.spends.map (·.inputs))
          (observed.outputs.map (·.inputs)) with
      | error e => simp [checkOneM, checkOne, site, buildPlanM, buildPlan, built]
      | ok f =>
        have same := messageM_complete hash exchange truth job source ready
        cases msg : message hash source <;> simp [checkOneM, checkOne, site, buildPlanM, buildPlan, built, same, msg]

/-- Constructive success of both builders on represented rows and adequate
hash budgets. No provider batch observation or proof verdict is needed. -/
theorem buildPlanM_constructible (g : GroupOps) (hash : Interpretation)
    (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req)) (job : Nat)
    {prepared projection raw} {source : Occurrence} (site : source.Original prepared projection raw)
    (domain : Domain g source) (ready : ScriptZip.Ready hash (.v4 source.transaction) source.context) :
    ∃ plan : Plan, SourcePlan g hash source plan ∧
      buildPlan g hash source (plan.spends.map fun i => i.instanceValues.map Fin.val)
        (plan.outputs.map fun i => i.instanceValues.map Fin.val) = .ok plan ∧
      buildPlanM (m := Id) exchange job g source (plan.spends.map fun i => i.instanceValues.map Fin.val)
        (plan.outputs.map fun i => i.instanceValues.map Fin.val) = .ok plan := by
  obtain ⟨plan, derived, purePlan⟩ := buildPlan_complete g hash site domain
  have message := (message_iff site.wire).mpr derived.message
  have staged := (messageM_complete hash exchange truth job source ready).trans message
  exact ⟨plan, derived, purePlan, by
    have fields := buildFields_exact derived.toSourceFields
    have fieldsExact : buildFields g source (plan.spends.map fun i => i.instanceValues.map Fin.val)
        (plan.outputs.map fun i => i.instanceValues.map Fin.val) = .ok ⟨plan.toFields, derived.toSourceFields⟩ := fields
    simp [buildPlanM, fieldsExact, staged]⟩

theorem checkM_refines (hash : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req)) (job : Nat)
    (prepared : Prepared) (projection : MixedBlockProjection.Projection) (rs : List Receipt)
    (budgets : ∀ r ∈ rs, Budget hash prepared projection r) :
    checkM (m := Id) exchange job prepared projection rs = check hash prepared projection rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have first := checkOneM_refines hash exchange truth job prepared projection r (budgets r (by simp))
    have rest := ih (fun r mem => budgets r (by simp [mem]))
    cases h : checkOne hash prepared projection r <;> simp [checkM, check, first, h, rest]

theorem checkLocal_refines (job : Nat) (prepared : Prepared) (projection : MixedBlockProjection.Projection)
    (rs : List Receipt) (budgets : ∀ r ∈ rs, Budget hash prepared projection r) :
    checkM (m := Id) (Batch.ideal hash) job prepared projection rs = checkLocal prepared projection rs :=
  checkM_refines hash (Batch.ideal hash) (Batch.ideal_truthful hash) job prepared projection rs budgets

end Zcash.Validation.Historical.SaplingV4
