module

public import Zcash.Validation.Historical.SaplingGroth16.LocalV4

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Primitives Zcash.Primitives.Historical
open SaplingAuthorization (Plan Rows)

/-- The transaction format and verification result belong to one physical
job. Neither branch reads a native receipt or a supplied plan. -/
inductive LocalSite (keys : Keys) where
  | v4 (source : SaplingV4.Occurrence) (checked : V4Inventory keys source)
  | modern (source : SaplingAuthorization.Occurrence) (checked : Computed keys source)

namespace LocalSite

@[inline] def job : LocalSite keys → Job
  | .v4 source _ => source.job
  | .modern source _ => source.job

@[inline] def plan : LocalSite keys → Plan
  | .v4 _ checked => checked.plan
  | .modern _ checked => checked.signatures.plan

/-- The complete original prepared job, not just its ordinal, selects the
source. The V4 selector additionally checks the effective deployment. -/
def Selected (scope : MixedBlockValidation.Prepared) (job : Job) : LocalSite keys → Prop
  | .v4 source _ => SaplingV4.select scope.prepared scope.commitments.projection job = some source
  | .modern source _ => SaplingAuthorization.select scope.commitments.projection job = some source

end LocalSite

inductive LocalError where
  | association (job : Job)
  | authorization (job : Job) (error : InventoryError Groth16.CheckError)

/-- One successful local proof/signature check per prepared Sapling job, in
preparation order. Residual receipts play no role in this inventory. -/
structure LocalChecked (keys : Keys) (scope : MixedBlockValidation.Prepared) where
  sites : List (LocalSite keys)
  selected : Rows (LocalSite.Selected scope) (scope.prepared.jobs.filter fun j => j.kind == .sapling) sites

private def checkSite (keys : Keys) (scope : MixedBlockValidation.Prepared) (job : Job) :
    Except LocalError {site : LocalSite keys // site.Selected scope job} := do
  match v4 : SaplingV4.select scope.prepared scope.commitments.projection job with
  | some source =>
    let checked ← (checkOriginalV4 keys source).mapError (.authorization job)
    return ⟨.v4 source checked, v4⟩
  | none =>
    match modern : SaplingAuthorization.select scope.commitments.projection job with
    | none => throw (.association job)
    | some source =>
      let checked ← (checkOriginal keys source).mapError (.authorization job)
      return ⟨.modern source checked, modern⟩

private def checkJobs (keys : Keys) (scope : MixedBlockValidation.Prepared) :
    (jobs : List Job) → Except LocalError {sites : List (LocalSite keys) // Rows (LocalSite.Selected scope) jobs sites}
  | [] => .ok ⟨[], .nil⟩
  | job :: jobs => do
    let site ← checkSite keys scope job
    let rest ← checkJobs keys scope jobs
    return ⟨site.val :: rest.val, .cons site.property rest.property⟩

@[no_expose]
def checkLocal (keys : Keys) (scope : MixedBlockValidation.Prepared) : Except LocalError (LocalChecked keys scope) := do
  let sites ← checkJobs keys scope (scope.prepared.jobs.filter fun j => j.kind == .sapling)
  return ⟨sites.val, sites.property⟩

end Zcash.Validation.Historical.SaplingGroth16
