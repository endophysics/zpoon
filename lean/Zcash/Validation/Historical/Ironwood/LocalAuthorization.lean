module

public import Zcash.Validation.Historical.Ironwood.Input
public import Zcash.Validation.Historical.ActionAuthorizationExec
public import Zcash.Validation.Historical.Pallas.Realization
public import Zcash.Validation.Historical.RedPallas.PlanCheck
public import Zcash.Validation.Historical.ActionMode
public import Zcash.Primitives.Blake2b256.Exec

@[expose] public section

namespace Zcash.Validation.Historical.Ironwood

open Zcash.Primitives.Historical Zcash.Primitives.Ironwood Zcash.Upgrades.Historical
open Zcash.Pools.Orchard.Statement Zcash.Validation.Historical.ActionAuthorization

namespace LocalAuthorization

/-- The selected checker is an explicit index so an unrelated checker cannot
justify the installed deployment's formal proof conclusion. -/
inductive Verdict where
  | accepted | invalid | unsupported
  deriving DecidableEq, BEq

inductive Error where
  | source (job : Job)
  | plan (job : Job) (cause : PlanError)
  | invalid (job : Job)
  | invalidSignature (job : Job) (failure : RedPallas.Failure)
  | unsupported (job : Job)
  | disagreement (job : Job)
  deriving DecidableEq

abbrev covered := MixedBlockValidation.coveredActionJob

/-- Full-local authorization covers all admitted revisions; proof-only and
comparison keep the post-NU6.3 policy. Both use the original job order. -/
def jobs (scope : MixedBlockValidation.Prepared) (full : Bool := true) : List Job :=
  scope.prepared.jobs.filter (if full then covered scope.prepared.era
    else MixedBlockValidation.coveredActionProof scope.prepared.era)

inductive SignaturePolicy where
  | proofOnly | bindingOnly | full
  deriving DecidableEq

inductive ResolvedError where
  | invalid | unsupported | signature (failure : RedPallas.Failure)
  deriving DecidableEq

structure ResolvedCheck (check : Input → Verdict) (policy : SignaturePolicy)
    (source : BundleSource) (plan : Plan) : Prop where
  ran : check (resolvedInput source plan) = .accepted
  signed : policy = .full → RedPallas.verifyResolvedPlan source plan = .ok ()
  bound : policy ≠ .proofOnly →
    Zcash.Primitives.RedPallas.verify .binding plan.bindingKey.representation.toWireBytes
      plan.message.val source.bindingSignature = true

/-- One operation for both V5/V6 owners. Full checking is ordered
proof, every physical SpendAuth, then Binding. A residual check neither
requests nor runs any individual SpendAuth. -/
@[no_expose]
def checkResolved (check : Input → Verdict) (policy : SignaturePolicy)
    (source : BundleSource) (plan : Plan) (b : Input) (same : b = resolvedInput source plan) :
    Except ResolvedError (PLift (ResolvedCheck check policy source plan)) :=
  match ran : check b with
  | .unsupported => .error .unsupported
  | .invalid => .error .invalid
  | .accepted =>
    have ran : check (resolvedInput source plan) = .accepted := same ▸ ran
    match policy with
    | .proofOnly => .ok ⟨⟨ran, by simp, fun h => False.elim (h rfl)⟩⟩
    | .bindingOnly =>
      match signed : RedPallas.verifyBinding plan.bindingKey.representation plan.message.val source.bindingSignature with
      | .error failure => .error (.signature failure)
      | .ok () => .ok ⟨⟨ran, by simp, fun _ => RedPallas.verifyBinding_ok signed⟩⟩
    | .full =>
      match signed : RedPallas.verifyResolvedPlan source plan with
      | .error failure => .error (.signature failure)
      | .ok () => .ok ⟨⟨ran, fun _ => signed, fun _ => (RedPallas.verifyResolvedPlan_ok signed).2⟩⟩

structure CheckedOccurrence (check : Input → Verdict) (full : Bool) (source : Occurrence) where
  plan : Plan
  constructed : ∃ checked, buildPlan Zcash.Primitives.Pallas.group Zcash.Validation.Historical.Pallas.decoder
    Zcash.Primitives.Blake2b256.hash source = .ok checked ∧ checked.val = plan
  ran : check (input source plan) = .accepted
  signed : full = true → RedPallas.verifyPlan source plan = .ok ()

/-- Verify the same locally built plan for both roles. Source/deployment
selection is done by the owning adapter; this operation consumes no receipt. -/
@[no_expose]
def checkOccurrence (check : Input → Verdict) (full : Bool) (source : Occurrence) :
    Except Error (CheckedOccurrence check full source) :=
  match built : buildPlan Zcash.Primitives.Pallas.group Zcash.Validation.Historical.Pallas.decoder
      Zcash.Primitives.Blake2b256.hash source with
  | .error cause => .error (.plan source.job cause)
  | .ok plan =>
    match checkResolved check (if full then .full else .proofOnly) source.bundle plan.val
        (input source plan.val) rfl with
    | .error .unsupported => .error (.unsupported source.job)
    | .error .invalid => .error (.invalid source.job)
    | .error (.signature failure) => .error (.invalidSignature source.job failure)
    | .ok checked =>
      .ok ⟨plan.val, ⟨plan, built, rfl⟩, checked.down.ran, fun enabled =>
        (RedPallas.verifyPlan_resolved source plan.val).trans (checked.down.signed (by simp [enabled]))⟩

structure Site (check : Input → Verdict) (scope : MixedBlockValidation.Prepared) where
  source : Occurrence
  plan : Plan
  kind : source.job.kind = source.pool.jobKind
  scheduled : source.job ∈ scope.prepared.jobs
  atTx : scope.commitments.projection.view.transactions[source.job.txIndex]? = some source.transaction.supported
  region : source.transaction.region source.pool = some source.component
  tail : source.component.tail = some source.tail
  revision : source.pool.revision scope.prepared.era = some source.revision
  constructed : ∃ checked, buildPlan Zcash.Primitives.Pallas.group Zcash.Validation.Historical.Pallas.decoder
    Zcash.Primitives.Blake2b256.hash source = .ok checked ∧ checked.val = plan
  ran : check (input source plan) = .accepted
  signatureCheck : Option (PLift (RedPallas.verifyPlan source plan = .ok ()))

/-- The selected site itself carries successful verification, not a native
receipt or a second message, key, or signature vector. -/
def Site.Full {check scope} (site : Site check scope) : Prop :=
  site.signatureCheck.isSome = true

theorem Site.planVerified {check scope} (site : Site check scope) (full : site.Full) :
    RedPallas.verifyPlan site.source site.plan = .ok () := by
  cases h : site.signatureCheck with
  | none => simp [Site.Full, h] at full
  | some signed => exact signed.down

/-- Separate signature semantics, independent of the aggregate proof
verdict. Derive these locally on the full route; the proof-only route
requires an interpretation of the exact native residual job. -/
structure Site.Signatures {check scope} (site : Site check scope) (algorithms : Algorithms) : Prop where
  spends : ∀ use ∈ site.plan.actions, algorithms.spendSignature use.inputs.rk site.plan.message
    (use.signature.extract site.source.transaction.bytes)
  binding : algorithms.bindingSignature site.plan.bindingKey site.plan.message site.source.bindingSignature

private def jobPool (job : Job) : Option {pool : Pool // job.kind = pool.jobKind} :=
  match job.kind with
  | .orchardVerify => some ⟨.orchard, rfl⟩
  | .ironwoodVerify => some ⟨.ironwood, rfl⟩
  | _ => none

private def modern (view : Zcash.Transaction.Supported.View) : Option {tx : TxView // tx.supported = view} :=
  match view with
  | .v5 tx => some ⟨.v5 tx, rfl⟩
  | .v6 tx => some ⟨.v6 tx, rfl⟩
  | _ => none

@[no_expose]
def checkSite (check : Input → Verdict) (full : Bool) (scope : MixedBlockValidation.Prepared) (job : Job)
    (scheduled : job ∈ scope.prepared.jobs) :
    Except Error {site : Site check scope // site.source.job = job ∧ (full = true → site.Full)} := do
  let some pool := jobPool job | throw (.source job)
  match atView : scope.commitments.projection.view.transactions[job.txIndex]? with
  | none => throw (.source job)
  | some original =>
    let some tx := modern original | throw (.source job)
    match region : tx.val.region pool.val with
    | none => throw (.source job)
    | some component =>
      match tail : component.tail with
      | none => throw (.source job)
      | some auth =>
        match policy : pool.val.revision scope.prepared.era with
        | none => throw (.unsupported job)
        | some revision =>
          let source : Occurrence := ⟨job, pool.val, revision, tx.val, component, auth⟩
          let checked ← checkOccurrence check full source
          let sigs := if enabled : full = true then some (PLift.up (checked.signed enabled)) else none
          pure ⟨⟨source, checked.plan, pool.property, scheduled, atView.trans (congrArg some tx.property.symm),
            region, tail, policy, checked.constructed, checked.ran, sigs⟩,
            rfl, fun enabled => by simp [Site.Full, sigs, enabled]⟩

private def collect (check : Input → Verdict) (full : Bool) (scope : MixedBlockValidation.Prepared) :
    (planned : List Job) → (∀ job ∈ planned, job ∈ scope.prepared.jobs) →
      Except Error {sites : List (Site check scope) // sites.map (·.source.job) = planned ∧
        (full = true → ∀ site ∈ sites, site.Full)}
  | [], _ => .ok ⟨[], rfl, by simp⟩
  | job :: rest, scheduled => do
    let first ← checkSite check full scope job (scheduled job (by simp))
    let later ← collect check full scope rest (fun job mem => scheduled job (List.mem_cons_of_mem _ mem))
    return ⟨first.val :: later.val, by simp only [List.map_cons, first.property.1, later.property.1], by
      intro enabled site member
      rcases List.mem_cons.mp member with rfl | inLater
      · exact first.property.2 enabled
      · exact later.property.2 enabled site inLater⟩

/-- Ordered and exhaustive for the selected coverage; no receipt or
serialized claim is an input. -/
structure Inventory (check : Input → Verdict) (scope : MixedBlockValidation.Prepared) where
  val : List (Site check scope)
  fullCoverage : Bool
  property : val.map (·.source.job) = jobs scope fullCoverage

def Inventory.Full {check scope} (inventory : Inventory check scope) : Prop :=
  ∀ site ∈ inventory.val, site.Full

/-- Collect the ordered original occurrence list, requesting signatures only
for full-local execution. The check and the returned evidence share one plan. -/
@[no_expose]
def runFor (full : Bool) (check : Input → Verdict) (scope : MixedBlockValidation.Prepared) :
    Except Error (Inventory check scope) :=
  (collect check full scope (jobs scope full) (fun _ mem => (List.mem_filter.mp mem).1)).map
    (fun checked => ⟨checked.val, full, checked.property.1⟩)

@[inline]
def run (check : Input → Verdict) (scope : MixedBlockValidation.Prepared) : Except Error (Inventory check scope) :=
  runFor false check scope

theorem runFor_proofOnly (check : Input → Verdict) (scope : MixedBlockValidation.Prepared) :
    runFor false check scope = run check scope := rfl

theorem runFor_policy {full check scope inventory} (done : runFor full check scope = .ok inventory) :
    inventory.fullCoverage = full ∧ (full = true → inventory.Full) := by
  unfold runFor at done
  cases h : collect check full scope (jobs scope full) (fun _ mem => (List.mem_filter.mp mem).1) with
  | error error => simp [h, Except.map] at done
  | ok checked =>
    simp [h, Except.map] at done
    subst inventory
    exact ⟨rfl, checked.property.2⟩

theorem runFor_full {check scope inventory} (done : runFor true check scope = .ok inventory) :
    inventory.Full := (runFor_policy done).2 rfl

def compareError : Error → Error
  | .invalid job => .disagreement job
  | error => error

theorem Inventory.siteJob {check scope} (inventory : Inventory check scope) {site : Site check scope}
    (atSite : site ∈ inventory.val) : site.source.job ∈ jobs scope inventory.fullCoverage :=
  inventory.property ▸ List.mem_map_of_mem atSite

theorem Inventory.atJob {check scope} (inventory : Inventory check scope) {i : Nat} {job : Job}
    (atJob : (jobs scope inventory.fullCoverage)[i]? = some job) :
    ∃ site, inventory.val[i]? = some site ∧ site.source.job = job := by
  rw [← inventory.property, List.getElem?_map] at atJob
  cases h : inventory.val[i]? with
  | none => simp [h] at atJob
  | some site => exact ⟨site, rfl, by simpa [h] using atJob⟩

end LocalAuthorization
end Zcash.Validation.Historical.Ironwood
