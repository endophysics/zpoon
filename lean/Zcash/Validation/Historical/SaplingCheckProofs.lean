module

public import Zcash.Validation.Historical.SaplingAuthorizationExec
public import Zcash.Transaction.Digest.V5.StagedProofs

@[expose] public section

namespace Zcash.Validation.Historical.SaplingAuthorization

open Zcash.Primitives.Historical Zcash.Pools.Sapling.Statement
open Zcash.Primitives.Blake2b256 (Interpretation)
open Zcash.Primitives.Blake2b256.Batch (Request Reply Truthful)
open Zcash.Transaction.Digest.V5.Staged

attribute [local simp] bind pure Except.bind Except.pure

private theorem checkOneM_sound (hash : Interpretation) (exchange : List Request → List Reply)
    (truth : ∀ req, Truthful hash req (exchange req)) (job : Nat)
    (projection : MixedBlockProjection.Projection) (r : Receipt)
    (ok : checkOneM (m := Id) exchange job projection r = .ok ()) :
    checkOne hash projection r = .ok () := by
  cases loc : select projection r.job <;> cases obs : r.saplingAuthorization <;>
    simp [checkOneM, checkOne, loc, obs] at ok ⊢
  rename_i src batch
  cases built : buildFields Coordinates.group src (batch.spends.map (·.inputs)) (batch.outputs.map (·.inputs)) with
  | error e => simp [built] at ok
  | ok f =>
    cases computed : signingTree src with
    | error e => simp [built, computed] at ok
    | ok node =>
      cases staged : runSelectedM (m := Id) exchange (signingScope job src) node with
      | error e => simp [built, computed, staged] at ok
      | ok digest =>
        have same := run_success hash exchange truth (signingScope job src) node
          (by simpa only [runSelectedM_eq] using staged)
        simpa [buildPlan, built, computed, staged, same] using ok

theorem checkM_sound (hash : Interpretation) (exchange : List Request → List Reply)
    (truth : ∀ req, Truthful hash req (exchange req)) (job : Nat)
    (projection : MixedBlockProjection.Projection) (rs : List Receipt)
    (ok : checkM (m := Id) exchange job projection rs = .ok ()) :
    check hash projection rs = .ok () := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases one : checkOneM (m := Id) exchange job projection r with
    | error e => simp [checkM, one] at ok
    | ok u =>
      cases u
      have first := checkOneM_sound hash exchange truth job projection r one
      simp [checkM, one] at ok
      simp [check, first, ih ok]

/-- Ready frontiers use the tree's derived extent, including resolved parent
scripts; provider delivery and native wire limits are a separate layer. -/
theorem checkOneM_refines (hash : Interpretation) (exchange : List Request → List Reply)
    (truth : ∀ req, Truthful hash req (exchange req)) (job : Nat)
    (projection : MixedBlockProjection.Projection) (r : Receipt) :
    checkOneM (m := Id) exchange job projection r = checkOne hash projection r := by
  cases loc : select projection r.job <;> cases obs : r.saplingAuthorization <;>
    simp [checkOneM, checkOne, loc, obs]
  rename_i src batch
  cases built : buildFields Coordinates.group src (batch.spends.map (·.inputs)) (batch.outputs.map (·.inputs)) with
  | error e => simp [buildPlan, built]
  | ok f =>
    cases computed : signingTree src with
    | error e => simp [buildPlan, built, computed]
    | ok node =>
      simp [buildPlan, built, computed, runSelectedM_eq,
        run_truthful hash exchange truth (signingScope job src) node (within_required node)]

theorem checkOneM_complete (hash : Interpretation) (exchange : List Request → List Reply)
    (truth : ∀ req, Truthful hash req (exchange req)) (job : Nat)
    (projection : MixedBlockProjection.Projection) (r : Receipt)
    (ok : checkOne hash projection r = .ok ()) :
    checkOneM (m := Id) exchange job projection r = .ok () :=
  (checkOneM_refines hash exchange truth job projection r).trans ok

theorem check_member {hash projection rs r} (accepted : check hash projection rs = .ok ()) (mem : r ∈ rs) :
    checkOne hash projection r = .ok () := by
  induction rs with
  | nil => cases mem
  | cons h t ih =>
    cases first : checkOne hash projection h with
    | error e => simp [check, first] at accepted
    | ok u =>
      cases u
      simp [check, first] at accepted
      rcases List.mem_cons.mp mem with rfl | later
      · exact first
      · exact ih accepted later

theorem checkOne_plan {hash projection r source}
    (selected : select projection r.job = some source) (checked : checkOne hash projection r = .ok ()) :
    ∃ p : Plan, r.saplingAuthorization = some (p.batch source) ∧
      buildPlan Coordinates.group hash source ((p.batch source).spends.map (·.inputs))
        ((p.batch source).outputs.map (·.inputs)) = .ok p := by
  cases obs : r.saplingAuthorization with
  | none => simp [checkOne, selected, obs] at checked
  | some batch =>
    cases built : buildPlan Coordinates.group hash source (batch.spends.map (·.inputs)) (batch.outputs.map (·.inputs)) with
    | error e => simp [checkOne, selected, obs, built] at checked
    | ok p =>
      have exactBatch : p.batch source = batch := by
        by_cases same : p.batch source = batch
        · exact same
        · simp [checkOne, selected, obs, built, compareBatch, same] at checked
      exact ⟨p, by rw [exactBatch], by rw [exactBatch]; exact built⟩

end Zcash.Validation.Historical.SaplingAuthorization
